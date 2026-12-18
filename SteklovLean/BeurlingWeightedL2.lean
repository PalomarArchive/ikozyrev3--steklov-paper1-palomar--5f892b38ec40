module

public import SteklovLean.BeltramiDistributionCompatibility

@[expose] public section

/-! Quantitative weighted Fourier L2 control for the actual Beurling operator. -/
noncomputable section
open MeasureTheory Filter FourierTransform
namespace SteklovLean.BeurlingWeightedL2
open BeltramiL2Resolvent BeltramiDistributionCompatibility

/-- Actual weighted Fourier function, without choosing a Sobolev representative. -/
def frequency (w : ℂ → ℂ) (h : PlaneL2) (ξ : ℂ) : ℂ := w ξ * (𝓕 h) ξ

/-- The genuine unit-modulus multiplier preserves every weighted Fourier
seminorm, even before a finiteness hypothesis is supplied. -/
theorem eLpNorm_beurling (w : ℂ → ℂ) (h : PlaneL2) :
    eLpNorm (frequency w (beurling h)) 2 volume = eLpNorm (frequency w h) 2 volume := by
  have he := multiplier_ae symbol symbol_memLp (𝓕 h)
  rw [← fourier_beurling] at he
  have heq : frequency w (beurling h) =ᵐ[volume]
      fun ξ => symbol ξ * frequency w h ξ := by
    filter_upwards [he] with ξ hξ
    simp only [frequency, hξ]
    ring
  have hne (ξ : ℂ) : symbol ξ ≠ 0 := by
    intro hz
    have hn := norm_symbol ξ
    simp [hz] at hn
  have hm : AEStronglyMeasurable (frequency w (beurling h)) volume ↔
      AEStronglyMeasurable (frequency w h) volume := by
    constructor
    · intro hf
      apply (symbol_measurable.inv.aestronglyMeasurable.mul hf).congr
      filter_upwards [heq] with ξ hξ
      simp [hξ, ← mul_assoc, hne ξ]
    · intro hf
      exact (symbol_measurable.aestronglyMeasurable.mul hf).congr heq.symm
  by_cases hf : AEStronglyMeasurable (frequency w h) volume
  · apply eLpNorm_congr_norm_ae (hm.mpr hf) hf
    filter_upwards [heq] with ξ hξ
    simp only [hξ, norm_mul, norm_symbol, one_mul]
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun ht => hf (hm.mp ht)),
      eLpNorm_of_not_aestronglyMeasurable hf]

/-- Weighted L2 regularity is preserved with exactly the SAME norm. -/
theorem memLp_beurling (w : ℂ → ℂ) (hw : AEStronglyMeasurable w volume)
    (h : PlaneL2) (hh : MemLp (frequency w h) 2 volume) :
    MemLp (frequency w (beurling h)) 2 volume := by
  exact (eLpNorm_beurling w h).trans_lt hh

theorem norm_beurling (w : ℂ → ℂ) (hw : AEStronglyMeasurable w volume)
    (h : PlaneL2) (hh : MemLp (frequency w h) 2 volume) :
    ‖(memLp_beurling w hw h hh).toLp (frequency w (beurling h))‖ =
      ‖hh.toLp (frequency w h)‖ := by
  simp only [Lp.norm_toLp, eLpNorm_beurling]

/-- Every finite weighted Fourier norm has the ordinary triangle estimate. -/
theorem add_bound (w : ℂ → ℂ) (h k : PlaneL2)
    (hh : MemLp (frequency w h) 2 volume) (hk : MemLp (frequency w k) 2 volume) :
    ∃ hsum : MemLp (frequency w (h+k)) 2 volume,
      ‖hsum.toLp (frequency w (h+k))‖ ≤
        ‖hh.toLp (frequency w h)‖ + ‖hk.toLp (frequency w k)‖ := by
  have he : frequency w (h+k) =ᵐ[volume] (fun ξ ↦ frequency w h ξ + frequency w k ξ) := by
    have hF : 𝓕 (h+k) = 𝓕 h + 𝓕 k := map_add (Lp.fourierTransformₗᵢ ℂ ℂ) h k
    filter_upwards [Lp.coeFn_add (𝓕 h) (𝓕 k)] with ξ hξ
    change w ξ * (𝓕 (h+k)) ξ = w ξ * (𝓕 h) ξ + w ξ * (𝓕 k) ξ
    rw [hF, hξ]
    change w ξ * ((𝓕 h) ξ + (𝓕 k) ξ) = _
    ring
  have hsum := (hh.add hk).ae_eq he.symm
  refine ⟨hsum,?_⟩
  have hLp : hsum.toLp (frequency w (h+k)) = hh.toLp (frequency w h) + hk.toLp (frequency w k) := by
    apply Lp.ext
    filter_upwards [hsum.coeFn_toLp, Lp.coeFn_add (hh.toLp _) (hk.toLp _),
      hh.coeFn_toLp, hk.coeFn_toLp, he] with ξ hs ha hhe hke he
    rw [hs,ha]
    change frequency w (h+k) ξ =
      (hh.toLp (frequency w h)) ξ + (hk.toLp (frequency w k)) ξ
    rw [hhe,hke,he]
  rw [hLp]
  exact norm_add_le _ _

/-- The x correction in the actual affine Beltrami derivative field costs at
most twice the weighted Fourier norm of the normalized solver h. -/
theorem xField_bound (w : ℂ → ℂ) (hw : AEStronglyMeasurable w volume)
    (h : PlaneL2) (hh : MemLp (frequency w h) 2 volume) :
    ∃ hx : MemLp (frequency w (xField h)) 2 volume,
      ‖hx.toLp (frequency w (xField h))‖ ≤ 2 * ‖hh.toLp (frequency w h)‖ := by
  obtain ⟨hs,he⟩ := add_bound w h (beurling h) hh (memLp_beurling w hw h hh)
  refine ⟨hs,?_⟩
  change ‖hs.toLp (frequency w (h+beurling h))‖ ≤ _
  rw [norm_beurling w hw h hh] at he
  linarith
end SteklovLean.BeurlingWeightedL2
/-- info: 'SteklovLean.BeurlingWeightedL2.eLpNorm_beurling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeurlingWeightedL2.eLpNorm_beurling
/-- info: 'SteklovLean.BeurlingWeightedL2.memLp_beurling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeurlingWeightedL2.memLp_beurling
/-- info: 'SteklovLean.BeurlingWeightedL2.norm_beurling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeurlingWeightedL2.norm_beurling
/-- info: 'SteklovLean.BeurlingWeightedL2.add_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeurlingWeightedL2.add_bound
/-- info: 'SteklovLean.BeurlingWeightedL2.xField_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeurlingWeightedL2.xField_bound
