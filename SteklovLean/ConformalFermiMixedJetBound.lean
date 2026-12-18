module

public import SteklovLean.ConformalFermiDiagonalNormalSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Full mixed-jet bounds for Fermi collar corrections

The cutoff depends only on the normal coordinate. Its full Fréchet jets
are bounded by the corresponding one-dimensional normal derivatives,
because the first-coordinate projection has operator norm one. Combining
this with Mathlib's quantitative multilinear Leibniz rule and the existing
full-jet stage estimate gives summable bounds for all mixed jets.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiMixedJetBound

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales
open ConformalFermiAnnulusCutoff
open ConformalFermiAnnulusDerivative
open ConformalFermiStageNormalJet
open ConformalFermiStageCorrection
open ConformalFermiCorrectionSummability
open ConformalFermiIteratedChain
open SmoothHalfLineReflectionMoments

private def normalProjection : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ

theorem cutoff_fullJet_le_normalJet
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s i : ℕ) (p : Plane) :
    ‖iteratedFDeriv ℝ i (fun q : Plane => innerCutoff hφ hK s q.1) p‖ ≤
      ‖iteratedDeriv i (innerCutoff hφ hK s) p.1‖ := by
  have hEq : (fun q : Plane => innerCutoff hφ hK s q.1) =
      (innerCutoff hφ hK s) ∘ normalProjection := rfl
  have hχ : ContDiff ℝ i (innerCutoff hφ hK s) :=
    (innerCutoff_contDiff hφ hK s).of_le (by simp)
  rw [hEq, normalProjection.iteratedFDeriv_comp_right hχ p le_rfl]
  have hbound := (iteratedFDeriv ℝ i (innerCutoff hφ hK s)
    (normalProjection p)).norm_compContinuousLinearMap_le
      (fun _ : Fin i => normalProjection)
  simpa [normalProjection, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound

theorem correction_contDiff_order
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    ContDiff ℝ s (correction hφ hK s) := by
  have hcut : ContDiff ℝ s
      (fun p : Plane => innerCutoff hφ hK s p.1) :=
    ((innerCutoff_contDiff hφ hK s).comp contDiff_fst).of_le (by simp)
  unfold correction
  exact hcut.mul (stageDifference_contDiff hφ s)

theorem stageDifference_fullJet_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedFDeriv ℝ j (stageDifference s φ) (u, θ)‖ ≤
      (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
  have h₁ : ContDiff ℝ j (joinedProduct (reflectionOrder s) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder s) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast (show j ≤ reflectionOrder s by
        unfold reflectionOrder; omega))
  have h₂ : ContDiff ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder (s + 1)) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast (show j ≤ reflectionOrder (s + 1) by
        unfold reflectionOrder; omega))
  rw [show stageDifference s φ = joinedProduct (reflectionOrder (s + 1)) φ -
    joinedProduct (reflectionOrder s) φ from rfl]
  rw [iteratedFDeriv_sub h₂ h₁]
  change ‖iteratedFDeriv ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) (u, θ) -
    iteratedFDeriv ℝ j (joinedProduct (reflectionOrder s) φ) (u, θ)‖ ≤ _
  rw [norm_sub_rev]
  exact radius_stage_bound hφ hK s u hu j hj θ hθ

/-- The actual correction's full mixed jet satisfies the same finite
Leibniz majorant as its normal jet. -/
theorem correction_fullJet_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) *
          (cutoffDerivativeConstant hφ hK i *
            (2 * (radius hφ hK s)⁻¹) ^ i) *
          ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) := by
  have hcut : ContDiff ℝ s
      (fun p : Plane => innerCutoff hφ hK s p.1) :=
    ((innerCutoff_contDiff hφ hK s).comp contDiff_fst).of_le (by simp)
  have hdiff := stageDifference_contDiff hφ s
  have hprod := norm_iteratedFDeriv_mul_le hcut hdiff (u, θ)
    (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤ _ at hprod
  calc
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i
              (fun p : Plane => innerCutoff hφ hK s p.1) (u, θ)‖ *
            ‖iteratedFDeriv ℝ (j - i) (stageDifference s φ) (u, θ)‖ := hprod
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hjs : j - i ≤ s := (Nat.sub_le j i).trans hj
      have hA : ‖iteratedFDeriv ℝ i
          (fun p : Plane => innerCutoff hφ hK s p.1) (u, θ)‖ ≤
          cutoffDerivativeConstant hφ hK i *
            (2 * (radius hφ hK s)⁻¹) ^ i :=
        (cutoff_fullJet_le_normalJet hφ hK s i (u, θ)).trans
          (cutoffDerivativeConstant_bound hφ hK i s u)
      have hB := stageDifference_fullJet_bound hφ hK s (j - i) hjs hu hθ
      gcongr
      · have hr : 0 ≤ (radius hφ hK s)⁻¹ :=
          inv_nonneg.mpr (radius_pos hφ hK s).le
        have hCpos := cutoffDerivativeConstant_pos hφ hK i
        positivity

/-- A fixed-order coefficient collecting all full Leibniz terms. -/
def mixedJetConstant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * cutoffDerivativeConstant hφ hK i * 2 ^ i

theorem mixedJetConstant_nonneg
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (j : ℕ) :
    0 ≤ mixedJetConstant hφ hK j := by
  unfold mixedJetConstant
  apply Finset.sum_nonneg
  intro i hi
  positivity [cutoffDerivativeConstant_pos hφ hK i]

/-- Every full mixed jet of the stage correction has a stage-uniform
geometric bound on the collar. -/
theorem correction_fullJet_geometric_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
      mixedJetConstant hφ hK j *
        ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
  have hr : 0 < radius hφ hK s := radius_pos hφ hK s
  have hr1 : radius hφ hK s ≤ 1 :=
    (radius_geometric hφ hK s).trans
      (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  calc
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) *
            (cutoffDerivativeConstant hφ hK i *
              (2 * (radius hφ hK s)⁻¹) ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) :=
      correction_fullJet_bound hφ hK s j hj hu hθ
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          ((j.choose i : ℝ) * cutoffDerivativeConstant hφ hK i * 2 ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ s := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
      have hs := scaled_power_le_radius hr hr1 hu.1 hu.2 hij
      calc
        (j.choose i : ℝ) *
            (cutoffDerivativeConstant hφ hK i *
              (2 * (radius hφ hK s)⁻¹) ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1)) =
          ((j.choose i : ℝ) * cutoffDerivativeConstant hφ hK i *
            (1 / 2 : ℝ) ^ (s + 1)) *
            ((2 * (radius hφ hK s)⁻¹) ^ i * u ^ (s + 1)) := by ring
        _ ≤ ((j.choose i : ℝ) * cutoffDerivativeConstant hφ hK i *
            (1 / 2 : ℝ) ^ (s + 1)) * (2 ^ i * radius hφ hK s) :=
          mul_le_mul_of_nonneg_left hs (by positivity [cutoffDerivativeConstant_pos hφ hK i])
        _ = ((j.choose i : ℝ) * cutoffDerivativeConstant hφ hK i * 2 ^ i) *
            ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by ring
    _ = mixedJetConstant hφ hK j *
          ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := by
      rw [mixedJetConstant, Finset.sum_mul]

theorem correction_fullJet_zero_outside
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ)
    {p : Plane} (hp : radius hφ hK s < p.1) :
    iteratedFDeriv ℝ j (correction hφ hK s) p = 0 := by
  have hlocal : (correction hφ hK s) =ᶠ[𝓝 p] fun _ : Plane => 0 := by
    have hopen : IsOpen {q : Plane | radius hφ hK s < q.1} := by
      change IsOpen (Prod.fst ⁻¹' Ioi (radius hφ hK s))
      exact isOpen_Ioi.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hp] with q hq
    simp [correction, innerCutoff_zero hφ hK s hq.le]
  rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

theorem correction_fullJet_uniform_nonneg_side
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    {u θ : ℝ} (hu : 0 ≤ u) (hθ : θ ∈ K) :
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
      mixedJetConstant hφ hK j * (1 / 2 : ℝ) ^ (s + 1) := by
  by_cases hle : u ≤ radius hφ hK s
  · have h := correction_fullJet_geometric_bound hφ hK s j hj ⟨hu, hle⟩ hθ
    calc
      _ ≤ mixedJetConstant hφ hK j *
          ((1 / 2 : ℝ) ^ (s + 1) * radius hφ hK s) := h
      _ ≤ mixedJetConstant hφ hK j * (1 / 2 : ℝ) ^ (s + 1) := by
        have hr1 : radius hφ hK s ≤ 1 :=
          (radius_geometric hφ hK s).trans
            (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
        have hqpos : 0 ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr1 hqpos)
          (mixedJetConstant_nonneg hφ hK j)
        simpa only [mul_one] using hmul
  · have hstrict : radius hφ hK s < u := lt_of_not_ge hle
    rw [correction_fullJet_zero_outside hφ hK s j hstrict, norm_zero]
    exact mul_nonneg (mixedJetConstant_nonneg hφ hK j) (by positivity)

theorem correction_fullJet_zero_negative
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ)
    {p : Plane} (hp : p.1 < 0) :
    iteratedFDeriv ℝ j (correction hφ hK s) p = 0 := by
  have hlocal : (correction hφ hK s) =ᶠ[𝓝 p] fun _ : Plane => 0 := by
    have hopen : IsOpen {q : Plane | q.1 < 0} := by
      change IsOpen (Prod.fst ⁻¹' Iio (0 : ℝ))
      exact isOpen_Iio.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact correction_old hφ hK s hq.le
  rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

theorem correction_fullJet_uniform_real
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    (u : ℝ) {θ : ℝ} (hθ : θ ∈ K) :
    ‖iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)‖ ≤
      mixedJetConstant hφ hK j * (1 / 2 : ℝ) ^ (s + 1) := by
  by_cases hu : 0 ≤ u
  · exact correction_fullJet_uniform_nonneg_side hφ hK s j hj hu hθ
  · have hneg : u < 0 := lt_of_not_ge hu
    rw [correction_fullJet_zero_negative hφ hK s j hneg, norm_zero]
    exact mul_nonneg (mixedJetConstant_nonneg hφ hK j) (by positivity)

theorem summable_mixedJet_majorant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (j : ℕ) :
    Summable (fun s : ℕ =>
      mixedJetConstant hφ hK j * (1 / 2 : ℝ) ^ (s + 1)) := by
  have hgeom : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hgeom.mul_left (mixedJetConstant hφ hK j * (1 / 2 : ℝ))
  apply h.congr
  intro s
  simp only [pow_succ]
  ring

/-- Every full mixed-jet series converges absolutely pointwise on the
angular compactum, with the same majorant uniformly in both coordinates. -/
theorem summable_correction_fullJet
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (j : ℕ)
    (u : ℝ) {θ : ℝ} (hθ : θ ∈ K) :
    Summable (fun s : ℕ => iteratedFDeriv ℝ j (correction hφ hK s) (u, θ)) := by
  apply Summable.of_norm_bounded_eventually_nat (summable_mixedJet_majorant hφ hK j)
  filter_upwards [eventually_ge_atTop j] with s hs
  exact correction_fullJet_uniform_real hφ hK s j hs u hθ

end SteklovLean.ConformalFermiMixedJetBound

/-- info: 'SteklovLean.ConformalFermiMixedJetBound.cutoff_fullJet_le_normalJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedJetBound.cutoff_fullJet_le_normalJet

/-- info: 'SteklovLean.ConformalFermiMixedJetBound.stageDifference_fullJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedJetBound.stageDifference_fullJet_bound

/-- info: 'SteklovLean.ConformalFermiMixedJetBound.correction_fullJet_geometric_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedJetBound.correction_fullJet_geometric_bound

/-- info: 'SteklovLean.ConformalFermiMixedJetBound.summable_correction_fullJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMixedJetBound.summable_correction_fullJet
