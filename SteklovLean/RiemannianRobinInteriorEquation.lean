module

public import SteklovLean.RiemannianCenteredRobinEquation
public import SteklovLean.RiemannianWeakFluxL2

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinInteriorEquation
open RobinEnergySeminorm
open RiemannianGlobalBoundaryMeasure FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Interior harmonicity of the SAME physical Robin covector. Both actual
boundary integrals vanish for interior-supported tests; no Dirichlet solution,
second derivative or independently chosen representative is introduced. -/
theorem of_physical_solution (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * fn I μ ν v p ∂ν) = ∫ p, ρ p * fn I μ ν v p ∂ν) →
      let T := affine (coordinateFrame e) (-coordinateFrame e z)
      ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane →
        (∫ x, ∑ i : Fin 2, RiemannianWeakFluxL2.flux I b c G i (T.symm x) *
          fderiv ℝ φ x (coordinateAxis i)) = 0 := by
  intro instMetric instContinuous μ ν G hphys T φ hφ hc hs
  let D := T '' (extChartAt I c).target
  have hsD : tsupport φ ⊆ D := fun _ hx ↦ (hs hx).1
  have hzero (t : ℝ) : φ (boundaryPoint t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := (hs ht).2
    change 0 < (boundaryPoint t) 0 at hh
    simp [boundaryPoint] at hh
  have hchart : ∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target := by
    intro y _ ht
    obtain ⟨w, hw, he⟩ := hsD ht
    exact T.injective he ▸ hw
  have he := (RiemannianCenteredRobinEquation.of_physical_solution e C g hb c z hz τ ρ G hphys
    φ (hφ.of_le (by norm_num)).contDiffOn hc hchart).2.2.2
  simp only [hzero, mul_zero, integral_zero, add_zero] at he
  have hD : MeasurableSet D := T.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_extChartAt_target c)
  have hd (x : CoordinatePlane) (hx : x ∈ D) (i : Fin 2) :
      withinPartial φ i x = fderiv ℝ φ x (coordinateAxis i) := by
    obtain ⟨y, hy, rfl⟩ := hx
    unfold withinPartial
    rw [fderivWithin_eq_fderiv
      (uniqueDiffOn_upper _ (HalfSpaceEnergyLift.center_mem_upper e z hz
        (extChartAt_target_subset_range c hy))) (hφ.differentiable (by norm_num)).differentiableAt]
  have he' : (∫ x in D, ∑ i : Fin 2, RiemannianWeakFluxL2.flux I b c G i (T.symm x) *
      fderiv ℝ φ x (coordinateAxis i)) = 0 := by
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [RiemannianWeakFluxL2.contraction]
    simp only [hd x hx]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    have hderiv (i : Fin 2) : fderiv ℝ φ x (coordinateAxis i) = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      exact fun ht ↦ hx (hsD ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht))
    simp only [hderiv, mul_zero, Finset.sum_const_zero])] at he'
  exact he'

end SteklovLean.RiemannianRobinInteriorEquation

/-- info: 'SteklovLean.RiemannianRobinInteriorEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinInteriorEquation.of_physical_solution
