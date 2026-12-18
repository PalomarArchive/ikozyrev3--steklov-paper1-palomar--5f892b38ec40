module

public import SteklovLean.RiemannianRobinChartEquation
public import SteklovLean.HalfSpaceLiftDerivative
public import SteklovLean.AffineRestrictedIntegration
public import SteklovLean.FullChartHaarNormalization

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianCenteredRobinEquation
open RiemannianChartArea RiemannianChartFlux RobinEnergySeminorm
open FullChartBoundaryParameter RiemannianBoundaryLength RiemannianGlobalBoundaryMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport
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

/-- The natural Robin equation in centered half-plane coordinates, for
compact C2 tests with unrestricted boundary values. The bulk Haar factor is
proved to be one for the canonical basis measure; the boundary density is
retained unchanged. No regularity of the solution trace is presumed. -/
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
      ∀ (φ : CoordinatePlane → ℝ), ContDiffOn ℝ 2 φ upperHalfPlane →
        HasCompactSupport φ →
        (∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target) →
        let D := T '' (extChartAt I c).target
        let q := fun x ↦ (extChartAt I c).symm (T.symm x)
        let A := fun x ↦ area I b c (q x) *
          ∑ i, ∑ j, (chartGram I b c (q x))⁻¹ i j *
            G (q x) (chartFrameFib I c (q x) (b j)) * withinPartial φ i x
        let B := fun t ↦ density e g z c t * τ (physicalPoint e z c t) * φ (boundaryPoint t)
        let R := fun t ↦ density e g z c t * ρ (physicalPoint e z c t) * φ (boundaryPoint t)
        Integrable A (volume.restrict D) ∧
        Integrable B (volume.restrict (parameterDomain e z c)) ∧
        Integrable R (volume.restrict (parameterDomain e z c)) ∧
        (∫ x in D, A x) + (∫ t in parameterDomain e z c, B t) =
          ∫ t in parameterDomain e z c, R t := by
  intro instMetric instContinuous μ ν G hphys T φ hφ hc hs D q A B R
  have hT : ContDiff ℝ 2 T := (coordinateFrame e).contDiff.add contDiff_const
  have hw : ContDiffOn ℝ 2 (φ ∘ T) (range I) :=
    hφ.comp hT.contDiffOn (fun y hy ↦ HalfSpaceEnergyLift.center_mem_upper e z hz hy)
  have hcompact : IsCompact (tsupport (φ ∘ T) ∩ range I) :=
    (hc.comp_homeomorph T).inter_right (I).isClosed_range
  have hsupport : tsupport (φ ∘ T) ∩ range I ⊆ (extChartAt I c).target := by
    intro y hy
    exact hs y hy.2 (tsupport_comp_subset_preimage φ T.continuous hy.1)
  have H := RiemannianRobinChartEquation.coordinate_equation e C g hb c z hz τ ρ G hphys
    (φ ∘ T) hw hcompact hsupport
  let A0 := fun y ↦ area I b c ((extChartAt I c).symm y) *
    ∑ i, ∑ j, (chartGram I b c ((extChartAt I c).symm y))⁻¹ i j *
      G ((extChartAt I c).symm y) (chartFrameFib I c ((extChartAt I c).symm y) (b j)) *
      fderivWithin ℝ (φ ∘ T) (range I) y (b i)
  have hline (t : ℝ) : (φ ∘ T) (linePoint e z t) = φ (boundaryPoint t) := by
    rw [linePoint_eq_inverse_affine]
    exact congrArg φ (T.apply_symm_apply _)
  simp only [hline] at H
  change Integrable A0 _ ∧ Integrable B _ ∧ Integrable R _ ∧ _ at H
  have htrans := AffineRestrictedIntegration.integrable_integral (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) (extChartAt I c).target A0
  have hD : MeasurableSet D := T.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_extChartAt_target c)
  have heA : A0 ∘ T.symm =ᵐ[volume.restrict D] A := by
    filter_upwards [ae_restrict_mem hD] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, A0, A, q]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact HalfSpaceLiftDerivative.within e z hz (hφ.of_le (by norm_num)) i
      (extChartAt_target_subset_range c hy)
  have he := htrans.2
  simp only [FullChartHaarNormalization.haarFactor_basisHaar,
    ENNReal.toReal_one, one_mul] at he
  have ha : (∫ y in (extChartAt I c).target, A0 y ∂(b).addHaar) =
      ∫ x in D, A x := he.trans (integral_congr_ae heA)
  refine ⟨(htrans.1.mp H.1).congr heA, H.2.1, H.2.2.1, ?_⟩
  exact (congrArg (fun s ↦ s + ∫ t in parameterDomain e z c, B t) ha.symm).trans H.2.2.2

end SteklovLean.RiemannianCenteredRobinEquation

/-- info: 'SteklovLean.RiemannianCenteredRobinEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredRobinEquation.of_physical_solution
