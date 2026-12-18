module

public import SteklovLean.HalfSpaceEnergyLift

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.HalfSpaceLiftDerivative
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The actual within derivative of the lifted half-plane test has exactly its
half-plane coordinate partials in the geometric model basis, including boundary. -/
theorem within (hz : z ∈ frontier (range I)) {φ : CoordinatePlane → ℝ}
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (i : Fin 2) {y : E} (hy : y ∈ range I) :
    fderivWithin ℝ (φ ∘ T) (range I) y (halfSpaceBasis e i) =
      withinPartial φ i (T y) := by
  have hmap : MapsTo T (range I) upperHalfPlane :=
    fun v hv ↦ HalfSpaceEnergyLift.center_mem_upper e z hz hv
  have hT : HasFDerivAt T (coordinateFrame e).toContinuousLinearMap y :=
    (coordinateFrame e).hasFDerivAt.add_const (-coordinateFrame e z)
  have hd := ((hφ.differentiableOn one_ne_zero _ (hmap hy)).hasFDerivWithinAt.comp y
    hT.hasFDerivWithinAt hmap).fderivWithin ((I).uniqueDiffOn y hy)
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coordinateFrame_basis, withinPartial]

variable [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- The original lifted energy test now has literal half-plane partial readings,
without an unexpanded derivative of its affine composition. -/
theorem exists_test (μ : Measure M) (c : M) (hz : z ∈ frontier (range I))
    (φ : CoordinatePlane → ℝ) (hφ : ContDiffOn ℝ 2 φ upperHalfPlane)
    (hc : HasCompactSupport φ) (h0 : ∀ t, φ (boundaryPoint t) = 0)
    (hs : ∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target) :
    ∃ v : DirichletEnergySeminorm.Test I μ,
      DirichletEnergySeminorm.fn I μ v = ChartPush.chartPush I c (φ ∘ T) ∧
      ∀ y ∈ (extChartAt I c).target,
        DirichletEnergySeminorm.fn I μ v ((extChartAt I c).symm y) = φ (T y) ∧
        ∀ i : Fin 2, ChartDirectionalDerivative.D I (halfSpaceBasis e) c i
          (DirichletEnergySeminorm.fn I μ v) ((extChartAt I c).symm y) = withinPartial φ i (T y) := by
  obtain ⟨v, hv, hr⟩ := HalfSpaceEnergyLift.exists_test e z μ c hz φ hφ hc h0 hs
  refine ⟨v, hv, ?_⟩
  intro y hy
  exact ⟨(hr y hy).1, fun i ↦ ((hr y hy).2 i).trans
    (within e z hz (hφ.of_le (by norm_num)) i (extChartAt_target_subset_range c hy))⟩

end SteklovLean.HalfSpaceLiftDerivative

/-- info: 'SteklovLean.HalfSpaceLiftDerivative.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLiftDerivative.within

/-- info: 'SteklovLean.HalfSpaceLiftDerivative.exists_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLiftDerivative.exists_test
