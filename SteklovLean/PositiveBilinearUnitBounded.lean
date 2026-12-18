module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Bornology
namespace SteklovLean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem positive_bilinear_unit_isVonNBounded (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    IsVonNBounded ℝ {v : E | B v v < 1} := by
  have hcont : Continuous (fun v : E ↦ B v v) := B.continuous.clm_apply continuous_id
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hcont.continuousOn
  have hznorm : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hznorm
  have hc : 0 < B z z := hpos z hz0
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨1 + (B z z)⁻¹, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · simp only [hv0, norm_zero]
    positivity
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hr.ne']
  have hminv := hmin hu
  change B z z ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hminv
  have hform : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = B v v / ‖v‖^2 := by
    simp [map_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hform] at hminv
  have hcross : B z z * ‖v‖^2 ≤ B v v := (le_div_iff₀ (sq_pos_of_pos hr)).mp hminv
  by_contra hbound
  have hlarge : 1 + (B z z)⁻¹ < ‖v‖ := lt_of_not_ge hbound
  have hr1 : 1 < ‖v‖ := by linarith [inv_pos.mpr hc]
  have hlow : (B z z)⁻¹ < ‖v‖ := by linarith
  have hcr : 1 < B z z * ‖v‖ := by
    calc
      1 = B z z * (B z z)⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < B z z * ‖v‖ := mul_lt_mul_of_pos_left hlow hc
  have hrr : ‖v‖ ≤ ‖v‖^2 := by nlinarith
  have hcrr := mul_le_mul_of_nonneg_left hrr hc.le
  exact (not_lt_of_ge (le_trans hcrr hcross)) (lt_trans (show B v v < 1 from hv) hcr)
end SteklovLean
