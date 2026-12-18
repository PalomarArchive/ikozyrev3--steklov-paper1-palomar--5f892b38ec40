module

public import SteklovLean.FixedBoundaryScalarExtension
public import SteklovLean.LocalRectanglePoincare
public import SteklovLean.BoundaryCombinationZeroExtension

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryChartPoincare
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A true boundary chart contains a fixed positive rectangle on which every
C2 scalar vanishing on the original boundary satisfies Poincare with its
literal manifold differential. The rectangle is selected before the scalar. -/
theorem exists_rectangle (c : M) (hc : c ∈ (I).boundary M) :
    let p := (fromPair e).symm (extChartAt I c c)
    let q := fun z : Plane ↦ (extChartAt I c).symm (fromPair e z)
    ∃ s > 0,
      (∀ z ∈ (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
        fromPair e z ∈ (extChartAt I c).target) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f →
        (∀ x ∈ (I).boundary M, f x = 0) →
        (∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)), (f (q z))^2) ≤
          4*s^2 * ∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
            (mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)))^2 := by
  intro p q
  have hp : p.1 = 0 := by
    rw [normal_coordinate]
    exact coordinate_zero_of_model_boundary e (extChartAt I c c) hc
  obtain ⟨r, hr, ht, hext⟩ := FixedBoundaryScalarExtension.exists_extension_domain e c hc
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ positive ∩ Metric.ball p r := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hp]
    constructor
    · rw [sub_zero, abs_of_nonneg hz.1.1]
      exact lt_of_le_of_lt hz.1.2 (by dsimp [s]; linarith)
    · rw [abs_lt]
      have hlo : p.2-s ≤ z.2 := hz.2.1
      have hhi : z.2 ≤ p.2+s := hz.2.2
      have hsr : s < r := by dsimp [s]; linarith
      constructor <;> linarith
  have htarget : ∀ z ∈ K, fromPair e z ∈ (extChartAt I c).target :=
    fun z hz ↦ ht z (hsub hz)
  refine ⟨s, hs, htarget, ?_⟩
  intro f hf hzero
  obtain ⟨g, hg, heq⟩ := hext f hf
  have hgzero : ∀ t ∈ Icc (p.2-s) (p.2+s), g (0,t) = 0 := by
    intro t ht'
    have hz : (0,t) ∈ K := ⟨⟨le_rfl, hs.le⟩, ht'⟩
    exact (heq (hsub hz)).trans (hzero _
      (BoundaryCombinationZeroExtension.boundary_point e c rfl (htarget _ hz)))
  have H := LocalRectanglePoincare.integral_sq_le s (p.2-s) (p.2+s) hs.le
    (by linarith : p.2-s ≤ p.2+s) Metric.isOpen_ball
    (fun z hz ↦ (hsub hz).2) g (hg.of_le (by norm_num)) hgzero
  have hd (z : Plane) (hz : z ∈ K) :
      fderiv ℝ g z (1,0) =
        mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)) := by
    have h := HalfSpaceChartJet.derivative_axis e c Metric.isOpen_ball (hsub hz)
      (htarget z hz) (hf.mdifferentiableAt (by norm_num))
      ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hz).2)).differentiableAt (by norm_num)) heq 0
    simpa only [Basis.finTwoProd_zero] using h
  have hv : (∫ z in K, (g z)^2) = ∫ z in K, (f (q z))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (fun t : ℝ ↦ t^2) (heq (hsub hz))
  have hdint : (∫ z in K, (fderiv ℝ g z (1,0))^2) =
      ∫ z in K, (mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (fun t : ℝ ↦ t^2) (hd z hz)
  change (∫ z in K, (g z)^2) ≤ 4*s^2 * ∫ z in K, (fderiv ℝ g z (1,0))^2 at H
  rw [hv, hdint] at H
  exact H

end SteklovLean.BoundaryChartPoincare

/-- info: 'SteklovLean.BoundaryChartPoincare.exists_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartPoincare.exists_rectangle
