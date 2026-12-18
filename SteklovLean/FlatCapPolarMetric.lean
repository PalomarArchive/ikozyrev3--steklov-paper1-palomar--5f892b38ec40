module

public import SteklovLean.SmoothFlatCapCoefficient
public import SteklovLean.PolarCoverGeometry

@[expose] public section

/-! The flat centre profile compared with the actual Euclidean polar map. -/

noncomputable section
set_option autoImplicit false
open RealInnerProductSpace
open scoped RealInnerProductSpace

namespace SteklovLean.FlatCapPolarMetric

open RegularEndGraph PolarCoverGeometry SmoothFlatCapCoefficient

theorem polarMap_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt polarMap
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
        (fderivPolarCoordSymm p)) p := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp p
    (hasFDerivAt_polarCoord_symm p)
  simpa only [polarMap, polarBase, Function.comp_def] using! h

theorem fderiv_polarMap_apply (r θ a b : ℝ) :
    fderiv ℝ polarMap (r, θ) (a, b) =
      a • polarRadial θ + b • polarAngular r θ := by
  rw [(polarMap_hasFDerivAt (r, θ)).fderiv]
  have hv : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp [RegularEndGraph.fderivPolarCoordSymm_apply_fst,
    RegularEndGraph.fderivPolarCoordSymm_apply_snd, polarRadial, polarAngular]

/-- The actual derivative of the full polar map pulls the Euclidean metric
back to `dr² + r² dθ²` for arbitrary tangent-coordinate components. -/
theorem polarMap_pullback_metric (r θ a b : ℝ) :
    ‖fderiv ℝ polarMap (r, θ) (a, b)‖ ^ 2 = a ^ 2 + (r * b) ^ 2 := by
  have hcross : inner ℝ (polarAngular r θ) (polarRadial θ) = 0 := by
    rw [real_inner_comm, inner_polarRadial_polarAngular]
  rw [fderiv_polarMap_apply, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    inner_polarRadial_self, inner_polarAngular_self,
    inner_polarRadial_polarAngular, hcross]
  ring

/-- On the terminal cap disk, the constructed diagonal metric is the actual
pullback of Euclidean metric by the already formalized full polar map. -/
theorem flatCap_metric_eq_polarMap_pullback
    (φ : ℝ × ℝ → ℝ) (c θ ρ a b : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ c) :
    a ^ 2 + (coefficient φ c (3 + c - ρ, θ) * b) ^ 2 =
      ‖fderiv ℝ polarMap (ρ, θ) (a, b)‖ ^ 2 := by
  rw [polar_exact φ c θ ρ hρ, polarMap_pullback_metric]

end SteklovLean.FlatCapPolarMetric

/-- info: 'SteklovLean.FlatCapPolarMetric.polarMap_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapPolarMetric.polarMap_hasFDerivAt

/-- info: 'SteklovLean.FlatCapPolarMetric.polarMap_pullback_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapPolarMetric.polarMap_pullback_metric

/-- info: 'SteklovLean.FlatCapPolarMetric.flatCap_metric_eq_polarMap_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapPolarMetric.flatCap_metric_eq_polarMap_pullback
