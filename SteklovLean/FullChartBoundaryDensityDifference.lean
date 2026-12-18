module

public import SteklovLean.FullChartBoundaryLength
public import SteklovLean.BoundaryLineDifference
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open Manifold Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.FullChartBoundaryDensityDifference
open FullChartBoundaryParameter FullChartBoundaryLength
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The true boundary length density has a bounded classical derivative
on every compact parameter set inside the genuine chart domain. -/
theorem derivative_bound
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ S, ‖deriv (density e z c F) t‖ ≤ L := by
  have hreg : ContDiffOn ℝ 1 (density e z c F) (parameterDomain e z c) :=
    fun t ht ↦ (contDiffAt_density e z c F hz ht).contDiffWithinAt
  have hd := hreg.continuousOn_deriv_of_isOpen (isOpen_parameterDomain e z c hz) le_rfl
  obtain ⟨L, hL⟩ := hS.exists_bound_of_continuousOn (hd.mono hSD)
  exact ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ht ↦ (hL t ht).trans (le_max_left _ _)⟩

/-- Positive lower, finite upper, and difference bounds come from the
same original metric on a compact convex parameter piece. All constants
precede the function and the nonzero difference step. -/
theorem exists_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hSD : S ⊆ parameterDomain e z c) :
    ∃ κ U L : ℝ, 0 < κ ∧ κ ≤ U ∧ 0 < L ∧
      (∀ t ∈ S, κ ≤ density e z c F t ∧ density e z c F t ≤ U) ∧
      ∀ t ∈ S, ∀ a : ℝ, a ≠ 0 → t + a ∈ S →
        |BoundaryLineDifference.difference (density e z c F) a t| ≤ L := by
  obtain ⟨κ, U, hκ, hκU, hb⟩ := exists_density_bounds e z c F hz hS hSD
  obtain ⟨L, hL, hd⟩ := derivative_bound e z c F hz hS hSD
  refine ⟨κ, U, L, hκ, hκU, hL, hb, ?_⟩
  intro t ht a ha hta
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ (density e z c F) x :=
    fun x hx ↦ (contDiffAt_density e z c F hz (hSD hx)).differentiableAt (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd hconv ht hta
  change |(density e z c F (t + a) - density e z c F t) / a| ≤ L
  rw [← Real.norm_eq_abs, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr
  simpa only [add_sub_cancel_left] using h

end SteklovLean.FullChartBoundaryDensityDifference

/-- info: 'SteklovLean.FullChartBoundaryDensityDifference.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDensityDifference.derivative_bound

/-- info: 'SteklovLean.FullChartBoundaryDensityDifference.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDensityDifference.exists_bounds
