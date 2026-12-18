module

public import SteklovLean.EnergyTestBoundaryLocalization
public import SteklovLean.HalfSpaceDirichletDifference

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyBoundaryC2Tests
open FullChartAffineWeakJet WeakW12LocalTraceClassical AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The original order-two physical regularity survives boundary localization. -/
theorem scalar_c2 (c : M) {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    ContDiffOn ℝ 2 (scalar e c ψ z f) upperHalfPlane := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hT : ContDiff ℝ ∞ T.symm :=
    (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  intro q hq
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq
  by_cases hS : T.symm q ∈ tsupport ψ
  · have htarget := hKT (hsupport ⟨hS, hr⟩)
    have hi := hf.contMDiffAt.comp_contMDiffWithinAt (T.symm q)
      (contMDiffWithinAt_extChartAt_symm_range (n := 2) c htarget)
    have hc := hi.contDiffWithinAt.comp q (hT.of_le (by norm_num)).contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy)
    exact (((hψ.of_le (by norm_num)).comp (hT.of_le (by norm_num))).contDiffAt.contDiffWithinAt).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change ψ (T.symm y) = 0 at hy
    change ψ (T.symm y) * _ = 0
    rw [hy, zero_mul]

/-- C2 tangential differences require no extension across the boundary. -/
theorem difference_c2 {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) (a : ℝ) :
    ContDiffOn ℝ 2 (difference f a) upperHalfPlane := by
  have hs : ContDiffOn ℝ 2 (f ∘ tangentShift a) upperHalfPlane :=
    hf.comp ((contDiff_id.add contDiff_const).contDiffOn) (by
      intro x hx
      simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx)
  exact (hs.sub hf).div_const a

/-- The same original energy test yields a compact C2 zero-Dirichlet difference test.
This is coordinate admissibility; lifting it into the physical test carrier is separate. -/
theorem original_difference [MeasurableSpace M] (μ : Measure M)
    (c : M) {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)
    (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I))
    (hψc : HasCompactSupport ψ) (u : DirichletEnergySeminorm.Test I μ)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 2 η) (a : ℝ) :
    let f := scalar e c ψ z (DirichletEnergySeminorm.fn I μ u)
    let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
    ContDiffOn ℝ 2 φ upperHalfPlane ∧ HasCompactSupport φ ∧
      ∀ t, φ (boundaryPoint t) = 0 := by
  let : FiniteDimensional ℝ E := (halfSpaceBasis e).finiteDimensional_of_finite
  have hf := scalar_c2 e c hKT ψ hψ z hsupport hz
    (show ↥(DirichletEnergyTests.tests I) from u).property.1
  have hc : HasCompactSupport (scalar e c ψ z (DirichletEnergySeminorm.fn I μ u)) :=
    (hψc.comp_homeomorph (affine (coordinateFrame e) (-coordinateFrame e z)).symm).mul_right
  have h0 := EnergyTestBoundaryLocalization.test_boundary_zero e μ c ψ z hKT hsupport hz u
  have ht := test_admissible (hf.of_le (by norm_num)) hc h0 η (hη.of_le (by norm_num)) a
  exact ⟨difference_c2 ((hη.contDiffOn.pow 2).mul (difference_c2 hf a)) (-a), ht.2⟩

end SteklovLean.EnergyBoundaryC2Tests

/-- info: 'SteklovLean.EnergyBoundaryC2Tests.scalar_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryC2Tests.scalar_c2

/-- info: 'SteklovLean.EnergyBoundaryC2Tests.difference_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryC2Tests.difference_c2

/-- info: 'SteklovLean.EnergyBoundaryC2Tests.original_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyBoundaryC2Tests.original_difference
