module

public import SteklovLean.ConformalFermiDiagonalSeamContinuous
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Smooth normal fibers of the diagonal Fermi continuation

For each fixed order k, the tail starting at stage k consists entirely of
Ck terms. Every derivative through k has a summable uniform bound on the
whole normal line. Mathlib's smooth-series theorem then makes this tail Ck.
The finite earlier terms telescope near the seam to the kth-stage reflected
function.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiDiagonalNormalSmooth

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales
open ConformalFermiDiagonalPositiveSmooth
open ConformalFermiAnnulusCutoff
open ConformalFermiStageCorrection
open ConformalFermiCorrectionSummability
open ConformalFermiStageNormalJet
open ConformalFermiIteratedChain
open SmoothHalfLineReflectionMoments

theorem correction_normalJet_zero_negative
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (θ : ℝ)
    {u : ℝ} (hu : u < 0) :
    iteratedDeriv j (fun v : ℝ => correction hφ hK s (v, θ)) u = 0 := by
  have hlocal : (fun v : ℝ => correction hφ hK s (v, θ)) =ᶠ[𝓝 u]
      fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
    exact correction_old hφ hK s hv.le
  rw [hlocal.iteratedDeriv_eq j]
  simp

/-- The same geometric estimate holds on the entire normal line: on the
strictly old side every correction derivative is locally zero. -/
theorem correction_normalJet_uniform_real
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    (u : ℝ) {θ : ℝ} (hθ : θ ∈ K) :
    ‖iteratedDeriv j (fun v : ℝ => correction hφ hK s (v, θ)) u‖ ≤
      correctionJetConstant hφ hK j * (1 / 2 : ℝ) ^ (s + 1) := by
  rcases le_total 0 u with hu | hu
  · exact correction_normalJet_uniform_nonneg_side hφ hK s j hj hu hθ
  · by_cases hzero : u = 0
    · subst u
      exact correction_normalJet_uniform_nonneg_side hφ hK s j hj (le_refl 0) hθ
    · have hneg : u < 0 := lt_of_le_of_ne hu hzero
      rw [correction_normalJet_zero_negative hφ hK s j θ hneg, norm_zero]
      exact mul_nonneg (correctionJetConstant_nonneg hφ hK j) (by positivity)

theorem summable_shifted_majorant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k j : ℕ) :
    Summable (fun t : ℕ =>
      correctionJetConstant hφ hK j * (1 / 2 : ℝ) ^ (k + t + 1)) := by
  have hgeom : Summable (fun t : ℕ => (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hgeom.mul_left
    (correctionJetConstant hφ hK j * (1 / 2 : ℝ) ^ (k + 1))
  apply h.congr
  intro t
  have hexp : k + t + 1 = (k + 1) + t := by omega
  rw [hexp, pow_add]
  ring

/-- The correction tail starting at stage k is globally Ck on each fixed
normal fiber at an angle in the chosen compactum. -/
theorem shifted_correction_tsum_contDiff
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ)
    {θ : ℝ} (hθ : θ ∈ K) :
    ContDiff ℝ k (fun u : ℝ =>
      ∑' t : ℕ, correction hφ hK (k + t) (u, θ)) := by
  apply contDiff_tsum
    (v := fun j t : ℕ =>
      correctionJetConstant hφ hK j * (1 / 2 : ℝ) ^ (k + t + 1))
  · intro t
    exact (correction_normalFiber_contDiff hφ hK (k + t) θ).of_le
      (by exact_mod_cast (Nat.le_add_right k t))
  · intro j hj
    exact summable_shifted_majorant hφ hK k j
  · intro j t u hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hjk : j ≤ k := by exact_mod_cast hj
    exact correction_normalJet_uniform_real hφ hK (k + t) j
      (hjk.trans (Nat.le_add_right k t)) u hθ

theorem stageDifference_finite_telescope (φ : Plane → ℝ) (k : ℕ) (p : Plane) :
    joinedProduct (reflectionOrder 0) φ p +
      ∑ s ∈ Finset.range k, stageDifference s φ p =
        joinedProduct (reflectionOrder k) φ p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      rw [← add_assoc, ih]
      simp [stageDifference]

theorem correction_eq_stageDifference_on_inner_collar
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) {s k : ℕ} (hsk : s < k)
    {p : Plane} (hp : p.1 ≤ radius hφ hK k) :
    correction hφ hK s p = stageDifference s φ p := by
  have hr : radius hφ hK k ≤ radius hφ hK (s + 1) :=
    radius_antitone hφ hK (Nat.succ_le_iff.mpr hsk)
  unfold correction
  rw [innerCutoff_one hφ hK s (hp.trans hr), one_mul]

theorem correction_summable_all_normal
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {u θ : ℝ} (hθ : θ ∈ K) :
    Summable (fun s : ℕ => correction hφ hK s (u, θ)) := by
  rcases le_total 0 u with hu | hu
  · exact correction_summable_new hφ hK hu hθ
  · have hzero : (fun s : ℕ => correction hφ hK s (u, θ)) = fun _ => 0 := by
      funext s
      exact correction_old hφ hK s hu
    rw [hzero]
    exact summable_zero

/-- In the kth inner collar, all earlier cutoffs equal one and their
corrections telescope exactly to the kth finite reflection. -/
theorem diagonalExtension_inner_collar_eq
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ)
    {u θ : ℝ} (hu : u ≤ radius hφ hK k) (hθ : θ ∈ K) :
    diagonalExtension hφ hK (u, θ) =
      joinedProduct (reflectionOrder k) φ (u, θ) +
        ∑' t : ℕ, correction hφ hK (k + t) (u, θ) := by
  have hsum := (correction_summable_all_normal hφ hK (u := u) hθ).sum_add_tsum_nat_add k
  unfold diagonalExtension
  rw [← hsum]
  have hprefix : (∑ s ∈ Finset.range k, correction hφ hK s (u, θ)) =
      ∑ s ∈ Finset.range k, stageDifference s φ (u, θ) := by
    apply Finset.sum_congr rfl
    intro s hs
    exact correction_eq_stageDifference_on_inner_collar hφ hK
      (Finset.mem_range.mp hs) hu
  rw [hprefix]
  have hbase := stageDifference_finite_telescope φ k (u, θ)
  convert congrArg (fun x : ℝ => x +
    ∑' t : ℕ, correction hφ hK (k + t) (u, θ)) hbase using 1 <;>
    simp [add_comm, add_left_comm]

/-- At every angle in the compactum, the one coherent extension is Ck
across the normal seam, for every separately specified finite k. -/
theorem diagonalExtension_normalFiber_contDiffAt_seam_nat
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ)
    {θ : ℝ} (hθ : θ ∈ K) :
    ContDiffAt ℝ k (fun u : ℝ => diagonalExtension hφ hK (u, θ)) 0 := by
  have hk : k ≤ reflectionOrder k := by unfold reflectionOrder; omega
  have hline : ContDiff ℝ k (fun u : ℝ => ((u, θ) : Plane)) := by fun_prop
  have hbase : ContDiff ℝ k
      (fun u : ℝ => joinedProduct (reflectionOrder k) φ (u, θ)) :=
    ((joinedProduct_contDiff_order (reflectionOrder k)
      (hφ.of_le (by simp))).of_le (by exact_mod_cast hk)).comp hline
  have htail := shifted_correction_tsum_contDiff hφ hK k hθ
  have hsum : ContDiff ℝ k (fun u : ℝ =>
      joinedProduct (reflectionOrder k) φ (u, θ) +
        ∑' t : ℕ, correction hφ hK (k + t) (u, θ)) := hbase.add htail
  have heq : (fun u : ℝ => diagonalExtension hφ hK (u, θ)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u : ℝ => joinedProduct (reflectionOrder k) φ (u, θ) +
        ∑' t : ℕ, correction hφ hK (k + t) (u, θ)) := by
    filter_upwards [isOpen_Iio.mem_nhds (radius_pos hφ hK k)] with u hu
    exact diagonalExtension_inner_collar_eq hφ hK k hu.le hθ
  exact hsum.contDiffAt.congr_of_eventuallyEq heq

/-- All normal derivatives of the diagonal candidate exist and are
continuous through the seam on every angular fiber inside `K`. This is a
fiberwise statement; full mixed-coordinate smoothness remains separate. -/
theorem diagonalExtension_normalFiber_contDiffAt_seam_infty
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {θ : ℝ} (hθ : θ ∈ K) :
    ContDiffAt ℝ ∞ (fun u : ℝ => diagonalExtension hφ hK (u, θ)) 0 := by
  exact contDiffAt_infty.mpr fun k =>
    diagonalExtension_normalFiber_contDiffAt_seam_nat hφ hK k hθ

end SteklovLean.ConformalFermiDiagonalNormalSmooth

/-- info: 'SteklovLean.ConformalFermiDiagonalNormalSmooth.stageDifference_finite_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalNormalSmooth.stageDifference_finite_telescope

/-- info: 'SteklovLean.ConformalFermiDiagonalNormalSmooth.shifted_correction_tsum_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalNormalSmooth.shifted_correction_tsum_contDiff

/-- info: 'SteklovLean.ConformalFermiDiagonalNormalSmooth.diagonalExtension_inner_collar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalNormalSmooth.diagonalExtension_inner_collar_eq

/-- info: 'SteklovLean.ConformalFermiDiagonalNormalSmooth.diagonalExtension_normalFiber_contDiffAt_seam_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalNormalSmooth.diagonalExtension_normalFiber_contDiffAt_seam_infty
