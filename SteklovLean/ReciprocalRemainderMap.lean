module

public import SteklovLean.AnalyticRemainderExtension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-! # The actual reciprocal physical coordinate near the puncture

Inverting the proved horizontal pole form gives a literal real-analytic
coordinate change with identity differential at zero. No local inverse or
formal series is supplied as a premise.
-/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.ReciprocalRemainderMap

/-- Reciprocal of the horizontal pole plus its original remainder. -/
def coord (r : ℂ → ℂ) (z : ℂ) : ℂ := z / (1 + z * r z)

/-- The actual coordinate change fixes the puncture. -/
theorem coord_zero (r : ℂ → ℂ) : coord r 0 = 0 := by simp [coord]

/-- This coordinate is literally the reciprocal of the horizontal pole form. -/
theorem reciprocal_eq (r : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (z⁻¹ + r z)⁻¹ = coord r z := by
  have he : z⁻¹ + r z = z⁻¹ * (1 + z * r z) := by field_simp
  rw [he, mul_inv_rev, inv_inv, coord, div_eq_mul_inv, mul_comm]

/-- Real analyticity of the actual remainder gives real analyticity of the
reciprocal physical coordinate at zero. -/
theorem analyticAt_zero {r : ℂ → ℂ} (hr : AnalyticAt ℝ r 0) :
    AnalyticAt ℝ (coord r) 0 := by
  exact analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul hr)) (by simp)

/-- The genuine first differential of the reciprocal coordinate is the identity. -/
theorem hasFDerivAt_zero {r : ℂ → ℂ} (hr : DifferentiableAt ℝ r 0) :
    HasFDerivAt (coord r) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hd := ((hasFDerivAt_id (0 : ℂ)).mul hr.hasFDerivAt).const_add (1 : ℂ)
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) (by simp : (1 : ℂ) + (0 : ℂ) * r 0 ≠ 0)).comp 0 hd
  have h := (hasFDerivAt_id (0 : ℂ)).mul hi
  convert! h using 1
  simp

/-- A genuine local homeomorphism with the literal reciprocal formula and
an analytic inverse on a whole neighborhood of the puncture. -/
theorem exists_analytic_inverse {r : ℂ → ℂ} (hr : AnalyticAt ℝ r 0) :
    ∃ a : OpenPartialHomeomorph ℂ ℂ, ∃ ε δ : ℝ,
      (∀ z, a z = coord r z) ∧ a 0 = 0 ∧ a.symm 0 = 0 ∧
      0 < ε ∧ 0 < δ ∧ ball 0 ε ⊆ a.source ∧ ball 0 δ ⊆ a.target ∧
      AnalyticOnNhd ℝ a (ball 0 ε) ∧ AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧
      AnalyticOnNhd ℝ r (ball 0 ε) ∧ MapsTo a.symm (ball 0 δ) (ball 0 ε) ∧
      HasFDerivAt a (ContinuousLinearMap.id ℝ ℂ) 0 ∧
      HasFDerivAt a.symm (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hf := analyticAt_zero hr
  have hd := hasFDerivAt_zero hr.differentiableAt
  let i : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.refl ℝ ℂ
  have hsd : HasStrictFDerivAt (coord r) (i : ℂ →L[ℝ] ℂ) 0 := by
    convert! hf.hasStrictFDerivAt using 1
    exact hd.fderiv.symm
  let a := hsd.toOpenPartialHomeomorph (coord r)
  have ha : (a : ℂ → ℂ) = coord r := rfl
  have h0 : (0 : ℂ) ∈ a.source := hsd.mem_toOpenPartialHomeomorph_source
  have ha0 : a 0 = 0 := coord_zero r
  have hat0 : (0 : ℂ) ∈ a.target := ha0 ▸ a.map_source h0
  have hai0 : a.symm 0 = 0 := by simpa only [ha0] using a.left_inv h0
  have hfa : AnalyticAt ℝ a 0 := hf
  have hia : AnalyticAt ℝ a.symm 0 := by
    simpa only [ha0] using a.analyticAt_symm' (i := i) h0 hfa hd.fderiv
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (a.open_source.mem_nhds h0)
      (inter_mem hfa.eventually_analyticAt hr.eventually_analyticAt))
  have hbε : ∀ᶠ ξ in 𝓝 (0 : ℂ), a.symm ξ ∈ ball 0 ε :=
    hia.continuousAt.preimage_mem_nhds (by simpa only [hai0] using ball_mem_nhds (0 : ℂ) hε)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (a.open_target.mem_nhds hat0) (inter_mem hia.eventually_analyticAt hbε))
  refine ⟨a, ε, δ, fun z ↦ congrFun ha z, ha0, hai0, hε, hδ,
    fun z hz ↦ (he hz).1, fun z hz ↦ (hδs hz).1,
    fun z hz ↦ (he hz).2.1, fun z hz ↦ (hδs hz).2.1,
    fun z hz ↦ (he hz).2.2, fun z hz ↦ (hδs hz).2.2, hd, ?_⟩
  convert! hsd.to_localInverse.hasFDerivAt using 1
  exact (coord_zero r).symm

/-- A bound on the actual pole remainder forces the puncture coordinate into
any prescribed smaller disk once the physical horizontal radius is large. -/
theorem norm_lt_of_pole_radius {z w v : ℂ} {R K ε : ℝ}
    (hzR : ‖z‖ < R) (hK : 0 ≤ K) (hε : 0 < ε)
    (hv : ‖v‖ ≤ K * ‖z‖) (hw : w = z⁻¹ + v)
    (hfar : ε⁻¹ + K * R < ‖w‖) : ‖z‖ < ε := by
  by_contra hn
  have hεz : ε ≤ ‖z‖ := le_of_not_gt hn
  have hb : ‖w‖ ≤ ε⁻¹ + K * R := calc
    ‖w‖ = ‖z⁻¹ + v‖ := congrArg norm hw
    _ ≤ ‖z‖⁻¹ + ‖v‖ := by simpa only [norm_inv] using norm_add_le z⁻¹ v
    _ ≤ ε⁻¹ + K * R := add_le_add (inv_anti₀ hε hεz)
      (hv.trans (mul_le_mul_of_nonneg_left hzR.le hK))
  exact (not_lt_of_ge hb) hfar

/-- The actual inverse has a multiplicative correction expressed in terms of
that very inverse and the original remainder. This identity includes zero. -/
theorem inverse_factorization {r : ℂ → ℂ} (a : OpenPartialHomeomorph ℂ ℂ)
    (ha : ∀ z, a z = coord r z) (ha0 : a.symm 0 = 0) {ξ : ℂ} (hξ : ξ ∈ a.target) :
    a.symm ξ = ξ * (1 + a.symm ξ * r (a.symm ξ)) := by
  have he : a.symm ξ / (1 + a.symm ξ * r (a.symm ξ)) = ξ := by
    rw [← coord, ← ha, a.right_inv hξ]
  have hn : 1 + a.symm ξ * r (a.symm ξ) ≠ 0 := by
    intro hn
    have hξ0 : ξ = 0 := by simpa only [hn, div_zero, eq_comm] using he
    simp only [hξ0, ha0, zero_mul, add_zero, one_ne_zero] at hn
  exact (div_eq_iff hn).mp he

/-- When the original remainder vanishes at the puncture, the actual relative
inverse correction is real analytic and its value and first differential vanish. -/
theorem relative_correction_zero_jet {r b : ℂ → ℂ}
    (hr : AnalyticAt ℝ r 0) (hb : AnalyticAt ℝ b 0) (hr0 : r 0 = 0) (hb0 : b 0 = 0) :
    AnalyticAt ℝ (fun ξ ↦ b ξ * r (b ξ)) 0 ∧ b 0 * r (b 0) = 0 ∧
      HasFDerivAt (fun ξ ↦ b ξ * r (b ξ)) (0 : ℂ →L[ℝ] ℂ) 0 := by
  have hrc : AnalyticAt ℝ (r ∘ b) 0 := (hb0 ▸ hr).comp hb
  refine ⟨hb.mul hrc, by simp [hb0], ?_⟩
  have h := hb.differentiableAt.hasFDerivAt.mul hrc.differentiableAt.hasFDerivAt
  convert! h using 1
  simp [hb0, hr0, Function.comp_def]

end SteklovLean.ReciprocalRemainderMap

/-- info: 'SteklovLean.ReciprocalRemainderMap.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.coord

/-- info: 'SteklovLean.ReciprocalRemainderMap.coord_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.coord_zero

/-- info: 'SteklovLean.ReciprocalRemainderMap.reciprocal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.reciprocal_eq

/-- info: 'SteklovLean.ReciprocalRemainderMap.analyticAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.analyticAt_zero

/-- info: 'SteklovLean.ReciprocalRemainderMap.hasFDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.hasFDerivAt_zero

/-- info: 'SteklovLean.ReciprocalRemainderMap.exists_analytic_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.exists_analytic_inverse

/-- info: 'SteklovLean.ReciprocalRemainderMap.norm_lt_of_pole_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.norm_lt_of_pole_radius

/-- info: 'SteklovLean.ReciprocalRemainderMap.inverse_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.inverse_factorization

/-- info: 'SteklovLean.ReciprocalRemainderMap.relative_correction_zero_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ReciprocalRemainderMap.relative_correction_zero_jet
