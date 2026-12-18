module

public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.NearIdentityRadius

@[expose] public section

/-! # The literal horizontal inverse remainder at the puncture

The reciprocal variable is applied to the actual inverse exterior chart.
The first derivative bound is computed by the chain rule, including the
inverse-square factor from reciprocal differentiation.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace SteklovLean.PuncturedInverseRemainder
open ExteriorPunctureChart

/-- The original horizontal inverse, with its prescribed simple pole removed. -/
def remainder (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (z : ℂ) : ℂ :=
  baseComplex (e.symm (baseComplex.symm z⁻¹) - baseComplex.symm z⁻¹)

/-- The remainder belongs to the literal horizontal inverse coordinate. -/
theorem horizontal_eq (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (z : ℂ) : baseComplex (e.symm (baseComplex.symm z⁻¹)) = z⁻¹ + remainder e z := by
  simp [remainder, map_sub]

/-- The chain rule bounds the actual real differential of the remainder,
retaining the full inverse-square contribution of the reciprocal variable. -/
theorem norm_fderiv_le (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    {z : ℂ} (hz : z ≠ 0)
    (hi : DifferentiableAt ℝ e.symm (baseComplex.symm z⁻¹)) :
    DifferentiableAt ℝ (remainder e) z ∧
    ‖fderiv ℝ (remainder e) z‖ ≤
      ‖fderiv ℝ e.symm (baseComplex.symm z⁻¹) - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ /
        ‖z‖ ^ 2 := by
  have hinv := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hbase := baseComplex.symm.toContinuousLinearEquiv.hasFDerivAt.comp z hinv
  have herr := (hi.hasFDerivAt.sub (hasFDerivAt_id _)).comp z hbase
  have h := baseComplex.toContinuousLinearEquiv.hasFDerivAt.comp z herr
  change HasFDerivAt (remainder e) _ z at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, baseComplex.norm_map]
  change ‖(fderiv ℝ e.symm (baseComplex.symm z⁻¹) - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)))
    (baseComplex.symm (a * -((z ^ 2)⁻¹)))‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ e.symm (baseComplex.symm z⁻¹) - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ *
        ‖baseComplex.symm (a * -((z ^ 2)⁻¹))‖ :=
      (fderiv ℝ e.symm (baseComplex.symm z⁻¹) - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))).le_opNorm _
    _ = _ := by simp only [baseComplex.symm.norm_map, norm_mul, norm_neg, norm_inv, norm_pow]; ring

/-- Derived exterior errors and radius comparison give a vanishing value
and a uniformly bounded real differential on the entire punctured disk. -/
theorem bounds (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) {z : ℂ} (hz : z ≠ 0)
    (hy : baseComplex.symm z⁻¹ ∈ e.target)
    (hi : DifferentiableAt ℝ e.symm (baseComplex.symm z⁻¹))
    (hfar : 2 * K ≤ ‖e.symm (baseComplex.symm z⁻¹)‖ ^ 2)
    (herr : ‖e (e.symm (baseComplex.symm z⁻¹)) - e.symm (baseComplex.symm z⁻¹)‖ ≤
      K / ‖e.symm (baseComplex.symm z⁻¹)‖)
    (hder : ‖fderiv ℝ e.symm (baseComplex.symm z⁻¹) - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
      2 * C / ‖e.symm (baseComplex.symm z⁻¹)‖ ^ 2)
    (hx : 0 < ‖e.symm (baseComplex.symm z⁻¹)‖) :
    ‖remainder e z‖ ≤ 2 * K * ‖z‖ ∧
      DifferentiableAt ℝ (remainder e) z ∧ ‖fderiv ℝ (remainder e) z‖ ≤ 8 * C := by
  have hzpos := norm_pos_iff.mpr hz
  have hrad : ‖baseComplex.symm z⁻¹‖ = ‖z‖⁻¹ := by rw [baseComplex.symm.norm_map, norm_inv]
  have he := e.right_inv hy
  have hcmp := (NearIdentityRadius.radius_comparison hx hfar herr).2
  rw [he, hrad] at hcmp
  have hproduct : 1 ≤ 2 * ‖e.symm (baseComplex.symm z⁻¹)‖ * ‖z‖ := by
    have hh : ‖z‖⁻¹ ≤ 2 * ‖e.symm (baseComplex.symm z⁻¹)‖ := by linarith [norm_nonneg (e.symm (baseComplex.symm z⁻¹))]
    have hh' := mul_le_mul_of_nonneg_right hh hzpos.le
    rwa [inv_mul_cancel₀ hzpos.ne'] at hh'
  obtain ⟨hd, hb⟩ := norm_fderiv_le e hz hi
  refine ⟨?_, hd, hb.trans ?_⟩
  · rw [remainder, baseComplex.norm_map, norm_sub_rev]
    rw [he] at herr
    refine herr.trans ((div_le_iff₀ hx).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hproduct hK]
  · calc
      _ ≤ (2 * C / ‖e.symm (baseComplex.symm z⁻¹)‖ ^ 2) / ‖z‖ ^ 2 :=
        div_le_div_of_nonneg_right hder (sq_nonneg _)
      _ ≤ 8 * C := by
        rw [div_div, div_le_iff₀ (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hzpos))]
        have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hproduct 2
        nlinarith [mul_le_mul_of_nonneg_left hs hC]

end SteklovLean.PuncturedInverseRemainder

/-- info: 'SteklovLean.PuncturedInverseRemainder.remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseRemainder.remainder

/-- info: 'SteklovLean.PuncturedInverseRemainder.horizontal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseRemainder.horizontal_eq

/-- info: 'SteklovLean.PuncturedInverseRemainder.norm_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseRemainder.norm_fderiv_le

/-- info: 'SteklovLean.PuncturedInverseRemainder.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedInverseRemainder.bounds
