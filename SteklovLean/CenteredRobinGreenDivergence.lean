module

public import SteklovLean.CenteredRobinGreenLocalization
public import SteklovLean.HalfSpaceLocalFluxDivergence
public import SteklovLean.CenteredRobinInteriorEquation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.CenteredRobinGreenDivergence
open BoundaryInteriorAtlas ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open ImmersionFluxDerivatives InvariantFieldChartLimits RiemannianGradient
open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryParameter
open FullChartBoundaryLength FullChartGlobalBoundaryMeasure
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

/-- The actual natural Robin equation cancels the full local divergence
of the SAME compact Green fields. The metric is the real area-weighted
inverse Gram matrix with the fixed outer cutoff. Only interior tests are
needed, so no boundary-flux identity is assumed. -/
theorem of_physical_solution (F : C2Immersion (M := M) I)
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C F hb
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : RobinEnergySeminorm.Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
            ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) →
      let T := affine (coordinateFrame e) (-coordinateFrame e z)
      ∀ {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
        (Q : UpperGreenW22Data v J H) →
        ∀ {W O : Set CoordinatePlane}, IsOpen W → IsOpen O → O ⊆ W →
        (∀ x ∈ W ∩ upperHalfPlane, T.symm x ∈ (extChartAt I c).target) →
        ∀ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W →
        (∀ x ∈ O, χ x = 1) →
        (∀ x ∈ O ∩ upperHalfPlane, ∀ i, J i x = gradientFieldChartReading I b c G i (T.symm x)) →
        let A := fun i j x ↦ χ x * fluxCoeff F b c i j ((extChartAt I c).symm (T.symm x))
        ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ O →
          HalfSpaceLocalFluxDivergence.divergence A J H x = 0 := by
  intro g instMetric instContinuous μ ν G hphys T v J H Q W O hW hO hOW hWT χ hχ hc hs hone hread A
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    CenteredRobinGreenLocalization.coefficient_regular e F c z hW hWT χ hχ hs i j
  apply HalfSpaceLocalFluxDivergence.of_interior_equation Q A hA (fun _ _ ↦ hc.mul_right) hO
  intro φ hφ hφc hφO
  have htarget : tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane := by
    intro x hx
    have hxO := hφO hx
    exact ⟨⟨T.symm x, hWT x ⟨hOW hxO.1, HalfSpaceWithinApprox.open_upper_subset hxO.2⟩,
      T.apply_symm_apply x⟩, hxO.2⟩
  have he := CenteredRobinInteriorEquation.of_physical_solution e C F hb c z hz τ ρ G hphys
    φ hφ hφc htarget
  let L := fun x ↦ ∑ i : Fin 2, OriginalWeakFluxL2.flux b F c G i (T.symm x) *
    fderiv ℝ φ x (coordinateAxis i)
  have hdz (x : CoordinatePlane) (hx : x ∉ tsupport φ) (i : Fin 2) :
      fderiv ℝ φ x (coordinateAxis i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      (fun ht ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht))
  have hL : (∫ x in upperHalfPlane, L x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hzφ := hdz x (fun ht ↦ hx (HalfSpaceWithinApprox.open_upper_subset (hφO ht).2))
      simp only [L, hzφ, mul_zero, Finset.sum_const_zero])]
    exact he
  rw [← hL]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isClosed_upper.measurableSet] with x hx
  have hd (i : Fin 2) : withinPartial φ i x = fderiv ℝ φ x (coordinateAxis i) := by
    unfold withinPartial
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_upper x hx) (hφ.differentiable (by norm_num)).differentiableAt]
  by_cases hxO : x ∈ O
  · have hJ := hread x ⟨hxO, hx⟩
    simp only [A, hone x hxO, one_mul, hJ, hd, L, OriginalWeakFluxL2.flux, Fin.sum_univ_two]
    ring
  · have hzφ := hdz x (fun ht ↦ hxO (hφO ht).1)
    simp only [hd, hzφ, L, mul_zero, Finset.sum_const_zero]

end SteklovLean.CenteredRobinGreenDivergence

/-- info: 'SteklovLean.CenteredRobinGreenDivergence.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CenteredRobinGreenDivergence.of_physical_solution
