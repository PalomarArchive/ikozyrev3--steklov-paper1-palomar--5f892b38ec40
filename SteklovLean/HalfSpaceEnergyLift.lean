module

public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.BoundaryChartEnergyTest

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.HalfSpaceEnergyLift
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
variable (z : E)
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Centering at a genuine model boundary point sends the model range into the half-plane. -/
theorem center_mem_upper (hz : z ∈ frontier (range I))
    {y : E} (hy : y ∈ range I) : T y ∈ upperHalfPlane := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  rw [ModelWithCorners.transContinuousLinearEquiv_range] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  rw [range_modelWithCornersEuclideanHalfSpace] at hv
  change 0 ≤ (e.symm (e v)) 0 + -(coordinateFrame e z 0)
  simpa only [ContinuousLinearEquiv.symm_apply_apply, hz0, neg_zero, add_zero] using (show 0 ≤ v 0 from hv)

/-- Every model frontier point has a literal boundary-line reading after centering. -/
theorem center_boundary (hz : z ∈ frontier (range I))
    {y : E} (hy : y ∈ frontier (range I)) : T y = boundaryPoint ((T y) 1) := by
  have hz0 : coordinateFrame e z 0 = 0 := coordinate_zero_of_model_boundary e z hz
  have hy0 : coordinateFrame e y 0 = 0 := coordinate_zero_of_model_boundary e y hy
  ext i
  fin_cases i <;> simp [affine_apply, boundaryPoint, hz0, hy0]

/-- A compact centered C2 half-plane Dirichlet test lifts to the original energy
carrier. The support condition concerns only points in the actual model range. -/
theorem exists_test [MeasurableSpace M] (μ : Measure M) (c : M)
    (hz : z ∈ frontier (range I))
    (φ : CoordinatePlane → ℝ) (hφ : ContDiffOn ℝ 2 φ upperHalfPlane)
    (hc : HasCompactSupport φ) (h0 : ∀ t, φ (boundaryPoint t) = 0)
    (hs : ∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target) :
    ∃ v : DirichletEnergySeminorm.Test I μ,
      DirichletEnergySeminorm.fn I μ v = ChartPush.chartPush I c (φ ∘ T) ∧
      ∀ y ∈ (extChartAt I c).target,
        DirichletEnergySeminorm.fn I μ v ((extChartAt I c).symm y) = φ (T y) ∧
        ∀ i : Fin 2, ChartDirectionalDerivative.D I (halfSpaceBasis e) c i
          (DirichletEnergySeminorm.fn I μ v) ((extChartAt I c).symm y) =
          fderivWithin ℝ (φ ∘ T) (range I) y (halfSpaceBasis e i) := by
  have hT : ContDiff ℝ 2 T := ((coordinateFrame e).contDiff.add contDiff_const)
  have hw : ContDiffOn ℝ 2 (φ ∘ T) (range I) :=
    hφ.comp hT.contDiffOn (fun y hy ↦ center_mem_upper e z hz hy)
  have hcompact : IsCompact (tsupport (φ ∘ T) ∩ range I) :=
    (hc.comp_homeomorph T).inter_right (I).isClosed_range
  have hsupport : tsupport (φ ∘ T) ∩ range I ⊆ (extChartAt I c).target := by
    intro y hy
    exact hs y hy.2 (tsupport_comp_subset_preimage φ (T).continuous hy.1)
  have hzero : ∀ y ∈ frontier (range I), (φ ∘ T) y = 0 := by
    intro y hy
    change φ (T y) = 0
    rw [center_boundary e z hz hy]
    exact h0 _
  let v := BoundaryChartEnergyTest.test I μ c (φ ∘ T) hw hcompact hsupport hzero
  refine ⟨v, rfl, ?_⟩
  intro y hy
  exact ⟨BoundaryChartEnergyTest.reading I μ c _ hw hcompact hsupport hzero hy,
    fun i ↦ BoundaryChartEnergyTest.derivative I μ c _ hw hcompact hsupport hzero
      (halfSpaceBasis e) i hy⟩

end SteklovLean.HalfSpaceEnergyLift

/-- info: 'SteklovLean.HalfSpaceEnergyLift.center_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyLift.center_mem_upper

/-- info: 'SteklovLean.HalfSpaceEnergyLift.center_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyLift.center_boundary

/-- info: 'SteklovLean.HalfSpaceEnergyLift.exists_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyLift.exists_test
