module

public import SteklovLean.RiemannianBoundaryLength
public import SteklovLean.FullChartConvexBoundaryBuffer
public import SteklovLean.BoundaryLineDifference
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianBoundaryDensityDifference
open FullChartBoundaryParameter RiemannianBoundaryLength FullChartBoundaryBuffer
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))

/-- The true boundary length density has a bounded classical derivative
on every compact parameter set inside the genuine chart domain. -/
theorem derivative_bound
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ S, ‖deriv (density e g z c) t‖ ≤ L := by
  have hreg : ContDiffOn ℝ 1 (density e g z c) (parameterDomain e z c) :=
    fun t ht ↦ (contDiffAt_density e g z c hz ht).contDiffWithinAt
  have hd := hreg.continuousOn_deriv_of_isOpen (isOpen_parameterDomain e z c hz) le_rfl
  obtain ⟨L, hL⟩ := hS.exists_bound_of_continuousOn (hd.mono hSD)
  exact ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ht ↦ (hL t ht).trans (le_max_left _ _)⟩

/-- Positive lower, finite upper, and difference bounds come from the
same intrinsic metric on a compact convex parameter piece. All constants
precede the function and the nonzero difference step. -/
theorem exists_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hSD : S ⊆ parameterDomain e z c) :
    ∃ κ U L : ℝ, 0 < κ ∧ κ ≤ U ∧ 0 < L ∧
      (∀ t ∈ S, κ ≤ density e g z c t ∧ density e g z c t ≤ U) ∧
      ∀ t ∈ S, ∀ a : ℝ, a ≠ 0 → t + a ∈ S →
        |BoundaryLineDifference.difference (density e g z c) a t| ≤ L := by
  obtain ⟨κ, U, hκ, hκU, hb⟩ := exists_density_bounds e g z c hz hS hSD
  obtain ⟨L, hL, hd⟩ := derivative_bound e z c g hz hS hSD
  refine ⟨κ, U, L, hκ, hκU, hL, hb, ?_⟩
  intro t ht a ha hta
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ (density e g z c) x :=
    fun x hx ↦ (contDiffAt_density e g z c hz (hSD hx)).differentiableAt (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd hconv ht hta
  change |(density e g z c (t + a) - density e g z c t) / a| ≤ L
  rw [← Real.norm_eq_abs, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr
  simpa only [add_sub_cancel_left] using h

/-- The intrinsic boundary density has positive mass and bounded differences
on the boundary portion of the same compact convex bulk coefficient buffer.
The estimate also includes the zero step, whose difference is zero. -/
theorem density_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    ∃ β L : ℝ, 0 < β ∧ 0 < L ∧
      (∀ t ∈ boundaryParameters e z K, β ≤ density e g z c t) ∧
      ∀ t ∈ boundaryParameters e z K, ∀ a : ℝ,
        t + a ∈ boundaryParameters e z K →
        |BoundaryLineDifference.difference (density e g z c) a t| ≤ L := by
  obtain ⟨β, U, L, hβ, _hU, hL, hb, hd⟩ :=
    exists_bounds e z c g hz
      (isCompact_boundaryParameters e z hK) (FullChartConvexBoundaryBuffer.convex_parameters e z hconv)
      (boundaryParameters_subset_domain e z c hKT)
  refine ⟨β, L, hβ, hL, fun t ht ↦ (hb t ht).1, ?_⟩
  intro t ht a hta
  by_cases ha : a = 0
  · subst a
    simpa only [BoundaryLineDifference.difference, add_zero, sub_self, zero_div, abs_zero]
      using hL.le
  · exact hd t ht a ha hta

end SteklovLean.RiemannianBoundaryDensityDifference

/-- info: 'SteklovLean.RiemannianBoundaryDensityDifference.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryDensityDifference.derivative_bound

/-- info: 'SteklovLean.RiemannianBoundaryDensityDifference.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryDensityDifference.exists_bounds

/-- info: 'SteklovLean.RiemannianBoundaryDensityDifference.density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryDensityDifference.density_bounds
