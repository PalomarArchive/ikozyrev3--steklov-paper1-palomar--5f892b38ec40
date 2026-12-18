module

public import SteklovLean.CenteredRobinWeakEquation
public import SteklovLean.HalfSpaceDifferenceSupport

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RobinBoundaryDifferenceEquation
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric RobinEnergySeminorm
open FullChartBoundaryParameter FullChartBoundaryLength FullChartGlobalBoundaryMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference HalfSpaceTangentialTranslation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Cutoff double differences are valid C2 Robin tests without any zero
boundary or compact support condition on the scalar being approximated. -/
theorem test_admissible {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (a : ℝ) :
    let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
    ContDiffOn ℝ 2 φ upperHalfPlane ∧ HasCompactSupport φ := by
  have hcompact (g : CoordinatePlane → ℝ) (hg : HasCompactSupport g) (s : ℝ) :
      HasCompactSupport (difference g s) := by
    have h := ((hg.comp_homeomorph (Homeomorph.addRight (boundaryPoint s))).sub hg).mul_right
      (f' := fun _ ↦ s⁻¹)
    change HasCompactSupport (fun x ↦ (g (tangentShift s x) - g x) / s)
    change HasCompactSupport (fun x ↦ (g (tangentShift s x) - g x) * s⁻¹) at h
    simpa only [div_eq_mul_inv] using h
  have hsq : HasCompactSupport (fun x ↦ (η x)^2) := by
    have h : HasCompactSupport (fun x ↦ η x * η x) := hc.mul_right (f' := η)
    simpa only [pow_two] using h
  exact ⟨EnergyBoundaryC2Tests.difference_c2
      ((hη.contDiffOn.pow 2).mul (EnergyBoundaryC2Tests.difference_c2 hf a)) (-a),
    hcompact _ hsq.mul_right (-a)⟩

/-- One positive allowance for the step works for every C2 scalar, so the
natural Robin equation can be tested along an entire approximation sequence.
The true mass and load integrals remain present, without zero boundary tests. -/
theorem of_physical_solution (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C F hb
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * fn I μ ν v p ∂ν) = ∫ p, ρ p * fn I μ ν v p ∂ν) →
      let T := affine (coordinateFrame e) (-coordinateFrame e z)
      ∀ (η : CoordinatePlane → ℝ), ContDiff ℝ 2 η → HasCompactSupport η →
        ∀ U : Set CoordinatePlane, IsOpen U → tsupport η ∩ upperHalfPlane ⊆ U →
        (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (f : CoordinatePlane → ℝ),
          ContDiffOn ℝ 2 f upperHalfPlane → ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
        let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
        let D := T '' (extChartAt I c).target
        let q := fun x ↦ (extChartAt I c).symm (T.symm x)
        let A := fun x ↦ area F b c (q x) *
          ∑ i, ∑ j, (gram F b c (q x))⁻¹ i j *
            G (q x) (chartFrameFib I c (q x) (b j)) * withinPartial φ i x
        let B := fun t ↦ density e z c F t * τ (physicalPoint e z c t) * φ (boundaryPoint t)
        let R := fun t ↦ density e z c F t * ρ (physicalPoint e z c t) * φ (boundaryPoint t)
        Integrable A (volume.restrict D) ∧
        Integrable B (volume.restrict (parameterDomain e z c)) ∧
        Integrable R (volume.restrict (parameterDomain e z c)) ∧
        (∫ x in D, A x) + (∫ t in parameterDomain e z c, B t) =
          ∫ t in parameterDomain e z c, R t := by
  intro g instMetric instContinuous μ ν G hphys T η hη hc U hU hs hchart
  obtain ⟨δ, hδ, hsupport⟩ := HalfSpaceDifferenceSupport.small_cutoff hc hU hs
  refine ⟨δ, hδ, ?_⟩
  intro f hf a ha
  have ht := test_admissible hf η hη hc a
  apply CenteredRobinWeakEquation.of_physical_solution e C F hb c z hz τ ρ G hphys _ ht.1 ht.2
  intro y hy ht
  exact hchart y hy (hsupport f a ha ⟨ht, HalfSpaceEnergyLift.center_mem_upper e z hz hy⟩)

end SteklovLean.RobinBoundaryDifferenceEquation

/-- info: 'SteklovLean.RobinBoundaryDifferenceEquation.test_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryDifferenceEquation.test_admissible

/-- info: 'SteklovLean.RobinBoundaryDifferenceEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryDifferenceEquation.of_physical_solution
