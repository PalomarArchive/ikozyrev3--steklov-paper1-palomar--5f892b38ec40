module

public import SteklovLean.RiemannianCenteredBoundaryWeakEquation
public import SteklovLean.HalfSpaceDifferenceSupport
public import SteklovLean.HalfSpaceLiftDerivative
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianBoundaryDifferenceWeakEquation
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceDirichletDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The SAME original physical Poisson equation holds for every sufficiently
small double-difference test, uniformly in the approximating scalar. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) (hz : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    MemLp ρ 2 (ν.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (η : CoordinatePlane → ℝ), ContDiff ℝ 2 η → HasCompactSupport η →
        ∀ U : Set CoordinatePlane, IsOpen U → tsupport η ∩ upperHalfPlane ⊆ U →
        (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (f : CoordinatePlane → ℝ),
          ContDiffOn ℝ 2 f upperHalfPlane → HasCompactSupport f →
          (∀ t, f (boundaryPoint t) = 0) → ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
        let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
        let D := T '' (extChartAt I c).target
        let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
        let A := fun x ↦ RiemannianChartArea.area I b c (q x) *
          ∑ i, ∑ j, (chartGram I b c (q x))⁻¹ i j *
            G (q x) (chartFrameFib I c (q x) (b j)) * withinPartial φ i x
        let B := fun x ↦ RiemannianChartArea.area I b c (q x) * (K.indicator ρ) (q x) * φ x
        Integrable A (volume.restrict D) ∧ Integrable B (volume.restrict D) ∧
          (∫ x in D, A x) = ∫ x in D, B x := by
  intro instMetric instContinuous ν hρ G hphys η hη hηc U hU hηU hchart
  obtain ⟨δ, hδ, hsupport⟩ := HalfSpaceDifferenceSupport.small_cutoff hηc hU hηU
  refine ⟨δ, hδ, ?_⟩
  intro f hf hfc hf0 a ha
  have ht := test_admissible (hf.of_le (by norm_num)) hfc hf0 η (hη.of_le (by norm_num)) a
  have hreg := EnergyBoundaryC2Tests.difference_c2
    ((hη.contDiffOn.pow 2).mul (EnergyBoundaryC2Tests.difference_c2 hf a)) (-a)
  apply RiemannianCenteredBoundaryWeakEquation.of_physical_solution e c z g K hK ρ hz hρ G hphys
    _ hreg ht.2.1 ht.2.2
  intro y hy hs
  exact hchart y hy (hsupport f a ha ⟨hs, HalfSpaceEnergyLift.center_mem_upper e z hz hy⟩)

end SteklovLean.RiemannianBoundaryDifferenceWeakEquation

/-- info: 'SteklovLean.RiemannianBoundaryDifferenceWeakEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryDifferenceWeakEquation.of_physical_solution
