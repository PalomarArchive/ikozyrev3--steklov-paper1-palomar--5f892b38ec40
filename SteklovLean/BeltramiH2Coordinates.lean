module

public import SteklovLean.BeltramiH2PointwiseControl

@[expose] public section

/-! Actual H2 Fourier coordinates with complete ambient L2 and exact inverse weight. -/
noncomputable section
open MeasureTheory Filter FourierTransform
namespace SteklovLean.BeltramiH2Coordinates
open BeltramiL2Resolvent BeltramiH2PointwiseControl BeurlingWeightedL2

def inverseWeight (ξ : ℂ) : ℂ := (((1 + ‖ξ‖^2 : ℝ)⁻¹) : ℂ)

theorem inverseWeight_bound (ξ : ℂ) : ‖inverseWeight ξ‖ ≤ 1 := by
  have hpos : (0:ℝ) < 1 + ‖ξ‖^2 := by positivity
  change ‖((1 + ‖ξ‖^2 : ℝ) : ℂ)⁻¹‖ ≤ 1
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact (inv_le_one₀ hpos).mpr (by nlinarith [sq_nonneg ‖ξ‖])

theorem inverseWeight_memLp_top : MemLp inverseWeight ⊤ (volume : Measure ℂ) :=
  memLp_top_of_bound (by unfold inverseWeight; fun_prop) 1
    (Eventually.of_forall inverseWeight_bound)

/-- Genuine bounded decoding into spatial L2: inverse weight, then inverse
Plancherel transform. Every input is already a complete L2 coordinate slot. -/
def decode : PlaneL2 →L[ℂ] PlaneL2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (multiplier inverseWeight inverseWeight_memLp_top)

theorem fourier_decode (g : PlaneL2) :
    𝓕 (decode g) = multiplier inverseWeight inverseWeight_memLp_top g :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _

/-- The actual weighted Fourier slot of decode(g) is exactly the original
L2 coordinate g, almost everywhere, rather than merely a regularity witness. -/
theorem weighted_decode_ae (g : PlaneL2) : frequency weight (decode g) =ᵐ[volume] (g : ℂ → ℂ) := by
  have he := multiplier_ae inverseWeight inverseWeight_memLp_top g
  rw [← fourier_decode] at he
  filter_upwards [he] with ξ hξ
  change weight ξ * (𝓕 (decode g)) ξ = g ξ
  rw [hξ]
  have hpos : (1 + ‖ξ‖^2 : ℝ) ≠ 0 := by positivity
  have hinv : weight ξ * inverseWeight ξ = 1 := by
    unfold weight inverseWeight
    norm_cast
    exact mul_inv_cancel₀ hpos
  rw [← mul_assoc,hinv,one_mul]

theorem weighted_decode_memLp (g : PlaneL2) : MemLp (frequency weight (decode g)) 2 volume :=
  (Lp.memLp g).ae_eq (weighted_decode_ae g).symm

theorem encode_decode (g : PlaneL2) :
    (weighted_decode_memLp g).toLp (frequency weight (decode g)) = g := by
  apply Lp.ext
  exact (weighted_decode_memLp g).coeFn_toLp.trans (weighted_decode_ae g)

theorem weighted_decode_norm (g : PlaneL2) :
    ‖(weighted_decode_memLp g).toLp (frequency weight (decode g))‖ = ‖g‖ := by
  rw [encode_decode]

/-- Every actual weighted H2 L2 function is recovered by decoding its OWN
weighted Fourier slot. No different scalar or completion representative is selected. -/
theorem decode_encode (h : PlaneL2) (hh : MemLp (frequency weight h) 2 volume) :
    decode (hh.toLp (frequency weight h)) = h := by
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 (decode (hh.toLp (frequency weight h))) = 𝓕 h
  rw [fourier_decode]
  apply Lp.ext
  have hm := multiplier_ae inverseWeight inverseWeight_memLp_top (hh.toLp (frequency weight h))
  filter_upwards [hm,hh.coeFn_toLp] with ξ hm hh
  rw [hm,hh]
  change inverseWeight ξ * (weight ξ * (𝓕 h) ξ) = (𝓕 h) ξ
  have hpos : (1 + ‖ξ‖^2 : ℝ) ≠ 0 := by positivity
  have hinv : inverseWeight ξ * weight ξ = 1 := by
    unfold weight inverseWeight
    norm_cast
    exact inv_mul_cancel₀ hpos
  rw [← mul_assoc,hinv,one_mul]

/-- Actual Beurling acts as its unit Fourier symbol on the complete coordinate
space. This is the exact intertwining used by an H2 resolvent construction. -/
theorem beurling_decode (g : PlaneL2) :
    beurling (decode g) = decode (multiplier symbol symbol_memLp g) := by
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 (beurling (decode g)) = 𝓕 (decode (multiplier symbol symbol_memLp g))
  rw [fourier_beurling, fourier_decode, fourier_decode]
  apply Lp.ext
  filter_upwards [multiplier_ae symbol symbol_memLp
      (multiplier inverseWeight inverseWeight_memLp_top g),
    multiplier_ae inverseWeight inverseWeight_memLp_top (multiplier symbol symbol_memLp g),
    multiplier_ae inverseWeight inverseWeight_memLp_top g,
    multiplier_ae symbol symbol_memLp g] with ξ h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring
/-- Decoding is bounded even in ordinary spatial L2. -/
theorem decode_bound (g : PlaneL2) : ‖decode g‖ ≤ ‖g‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm
    (multiplier inverseWeight inverseWeight_memLp_top g)‖ ≤ _
  rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm.norm_map]
  have hb := ((multiplier inverseWeight inverseWeight_memLp_top).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right
      (multiplier_bound _ _ zero_le_one inverseWeight_bound) (norm_nonneg g))
  simpa only [one_mul] using hb

/-- The coordinate construction lands in Mathlib's genuine distributional H2
space, not merely a separately named weighted class. -/
theorem decode_memSobolev (g : PlaneL2) : TemperedDistribution.MemSobolev 2 2
    (Lp.toTemperedDistribution (decode g)) := by
  apply TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr
  refine ⟨g,?_⟩
  rw [Lp.fourier_toTemperedDistribution_eq]
  simp only [show (2:ℝ)/2=1 by norm_num, Real.rpow_one]
  change TemperedDistribution.smulLeftCLM ℂ weight
    (Lp.toTemperedDistribution (𝓕 (decode g))) = Lp.toTemperedDistribution g
  have hw : weight.HasTemperateGrowth := by unfold weight; fun_prop
  ext φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [weighted_decode_ae g] with ξ he
  simp only [SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]
  change (weight ξ * φ ξ) * (𝓕 (decode g)) ξ = φ ξ * g ξ
  change weight ξ * (𝓕 (decode g)) ξ = g ξ at he
  calc
    _ = φ ξ * (weight ξ * (𝓕 (decode g)) ξ) := by ring
    _ = _ := by rw [he]

end SteklovLean.BeltramiH2Coordinates
/-- info: 'SteklovLean.BeltramiH2Coordinates.inverseWeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.inverseWeight_bound
/-- info: 'SteklovLean.BeltramiH2Coordinates.weighted_decode_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.weighted_decode_ae
/-- info: 'SteklovLean.BeltramiH2Coordinates.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.encode_decode
/-- info: 'SteklovLean.BeltramiH2Coordinates.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.decode_encode
/-- info: 'SteklovLean.BeltramiH2Coordinates.beurling_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.beurling_decode

/-- info: 'SteklovLean.BeltramiH2Coordinates.decode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.decode_bound
/-- info: 'SteklovLean.BeltramiH2Coordinates.decode_memSobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Coordinates.decode_memSobolev
