module

public import SteklovLean.ConformalFermiAngularCutoff

@[expose] public section

/-!
# Globally summable mixed jets after angular localization

Multiplying each stage correction by one fixed smooth angular plateau
turns the compact-angular estimates into global bounds on the product
plane. The plateau equals one near the desired seam angle, so this does
not change the local extension there.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiLocalizedCorrection

open ProductHalfPlaneC1Splice
open ConformalFermiAngularCutoff
open ConformalFermiMixedJetBound
open ConformalFermiStageCorrection
open ConformalFermiDiagonalNormalSmooth
open ConformalFermiCorrectionSummability
open SmoothHalfLineReflectionMoments
open ConformalFermiShrinkingScales
open ConformalFermiIteratedChain

def localizedCorrection
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    (a b c d : ℝ) (s : ℕ) (p : Plane) : ℝ :=
  angularCutoff a b c d p.2 * correction hφ hK s p

theorem localizedCorrection_contDiff_order
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    (a b c d : ℝ) (s : ℕ) :
    ContDiff ℝ s (localizedCorrection hφ hK a b c d s) := by
  have hangular : ContDiff ℝ s
      (fun p : Plane => angularCutoff a b c d p.2) :=
    ((angularCutoff_contDiff a b c d).comp contDiff_snd).of_le (by simp)
  unfold localizedCorrection
  exact hangular.mul (correction_contDiff_order hφ hK s)

def angularJetConstant {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (had : a ≤ d) (j : ℕ) : ℝ :=
  Classical.choose (angularCutoff_fullJet_bounded hab hcd had j)

theorem angularJetConstant_nonneg {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (had : a ≤ d) (j : ℕ) :
    0 ≤ angularJetConstant hab hcd had j :=
  (Classical.choose_spec (angularCutoff_fullJet_bounded hab hcd had j)).1

theorem angularJetConstant_bound {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (had : a ≤ d) (j : ℕ) (p : Plane) :
    ‖iteratedFDeriv ℝ j (fun q : Plane => angularCutoff a b c d q.2) p‖ ≤
      angularJetConstant hab hcd had j :=
  (Classical.choose_spec (angularCutoff_fullJet_bounded hab hcd had j)).2 p

def localizedJetConstant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * angularJetConstant hab hcd had i *
      mixedJetConstant hφ hK (j - i)

theorem localizedJetConstant_nonneg
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (j : ℕ) :
    0 ≤ localizedJetConstant hφ hK hab hcd had j := by
  unfold localizedJetConstant
  apply Finset.sum_nonneg
  intro i hi
  positivity [angularJetConstant_nonneg hab hcd had i,
    mixedJetConstant_nonneg hφ hK (j - i)]

/-- A global geometric bound for each fixed full jet of the localized
correction, with no restriction on either coordinate of `p`. -/
theorem localizedCorrection_fullJet_uniform
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (hsub : Icc a d ⊆ K) (s j : ℕ) (hj : j ≤ s) (p : Plane) :
    ‖iteratedFDeriv ℝ j (localizedCorrection hφ hK a b c d s) p‖ ≤
      localizedJetConstant hφ hK hab hcd had j *
        (1 / 2 : ℝ) ^ (s + 1) := by
  have hangular : ContDiff ℝ s
      (fun q : Plane => angularCutoff a b c d q.2) :=
    ((angularCutoff_contDiff a b c d).comp contDiff_snd).of_le (by simp)
  have hprod := norm_iteratedFDeriv_mul_le hangular
    (correction_contDiff_order hφ hK s) p (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (localizedCorrection hφ hK a b c d s) p‖ ≤
    ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q : Plane => angularCutoff a b c d q.2) p‖ *
        ‖iteratedFDeriv ℝ (j - i) (correction hφ hK s) p‖ at hprod
  by_cases hp : p.2 ∈ K
  · calc
      ‖iteratedFDeriv ℝ j (localizedCorrection hφ hK a b c d s) p‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i
                (fun q : Plane => angularCutoff a b c d q.2) p‖ *
              ‖iteratedFDeriv ℝ (j - i) (correction hφ hK s) p‖ := hprod
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) * angularJetConstant hab hcd had i *
              mixedJetConstant hφ hK (j - i)) *
              (1 / 2 : ℝ) ^ (s + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hjs : j - i ≤ s := (Nat.sub_le j i).trans hj
        have hA := angularJetConstant_bound hab hcd had i p
        have hB := correction_fullJet_uniform_real hφ hK s (j - i) hjs p.1 hp
        calc
          (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i
                (fun q : Plane => angularCutoff a b c d q.2) p‖ *
              ‖iteratedFDeriv ℝ (j - i) (correction hφ hK s) p‖ ≤
            (j.choose i : ℝ) * angularJetConstant hab hcd had i *
              (mixedJetConstant hφ hK (j - i) *
                (1 / 2 : ℝ) ^ (s + 1)) := by
              gcongr
              positivity [angularJetConstant_nonneg hab hcd had i]
          _ = _ := by ring
      _ = localizedJetConstant hφ hK hab hcd had j *
            (1 / 2 : ℝ) ^ (s + 1) := by
        rw [localizedJetConstant, Finset.sum_mul]
  · calc
      ‖iteratedFDeriv ℝ j (localizedCorrection hφ hK a b c d s) p‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i
                (fun q : Plane => angularCutoff a b c d q.2) p‖ *
              ‖iteratedFDeriv ℝ (j - i) (correction hφ hK s) p‖ := hprod
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [angularCutoff_fullJet_zero_of_not_mem hab hcd hsub i hp, norm_zero]
        ring
      _ ≤ localizedJetConstant hφ hK hab hcd had j *
            (1 / 2 : ℝ) ^ (s + 1) := by
        positivity [localizedJetConstant_nonneg hφ hK hab hcd had j]

theorem summable_localizedJet_majorant
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (k j : ℕ) :
    Summable (fun t : ℕ => localizedJetConstant hφ hK hab hcd had j *
      (1 / 2 : ℝ) ^ (k + t + 1)) := by
  have hgeom : Summable (fun t : ℕ => (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h := hgeom.mul_left
    (localizedJetConstant hφ hK hab hcd had j * (1 / 2 : ℝ) ^ (k + 1))
  apply h.congr
  intro t
  have hexp : k + t + 1 = (k + 1) + t := by omega
  rw [hexp, pow_add]
  ring

/-- For every finite order, the angularly localized shifted tail is jointly
smooth on the entire product plane. -/
theorem localized_shifted_tsum_contDiff
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (hsub : Icc a d ⊆ K) (k : ℕ) :
    ContDiff ℝ k (fun p : Plane =>
      ∑' t : ℕ, localizedCorrection hφ hK a b c d (k + t) p) := by
  apply contDiff_tsum
    (v := fun j t : ℕ => localizedJetConstant hφ hK hab hcd had j *
      (1 / 2 : ℝ) ^ (k + t + 1))
  · intro t
    exact (localizedCorrection_contDiff_order hφ hK a b c d (k + t)).of_le
      (by exact_mod_cast (Nat.le_add_right k t))
  · intro j hj
    exact summable_localizedJet_majorant hφ hK hab hcd had k j
  · intro j t p hj
    have hjk : j ≤ k := by exact_mod_cast hj
    exact localizedCorrection_fullJet_uniform hφ hK hab hcd had hsub
      (k + t) j (hjk.trans (Nat.le_add_right k t)) p

/-- The single diagonal extension is jointly Ck at each seam angle in the
plateau. Its finite prefix is the kth reflection and its infinite tail is
the globally Ck localized series. -/
theorem diagonalExtension_contDiffAt_seam_nat
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (hsub : Icc a d ⊆ K) (k : ℕ)
    {θ : ℝ} (hb : b < θ) (hc : θ < c) :
    ContDiffAt ℝ k (diagonalExtension hφ hK) ((0 : ℝ), θ) := by
  have hk : k ≤ reflectionOrder k := by unfold reflectionOrder; omega
  have hbase : ContDiff ℝ k (joinedProduct (reflectionOrder k) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder k)
      (hφ.of_le (by simp))).of_le (by exact_mod_cast hk)
  have htail := localized_shifted_tsum_contDiff hφ hK hab hcd had hsub k
  have hsum : ContDiff ℝ k (fun p : Plane =>
      joinedProduct (reflectionOrder k) φ p +
        ∑' t : ℕ, localizedCorrection hφ hK a b c d (k + t) p) :=
    hbase.add htail
  have hOpen : IsOpen {q : Plane |
      q.1 < radius hφ hK k ∧ b < q.2 ∧ q.2 < c} := by
    have h1 : IsOpen {q : Plane | q.1 < radius hφ hK k} := by
      change IsOpen (Prod.fst ⁻¹' Iio (radius hφ hK k))
      exact isOpen_Iio.preimage continuous_fst
    have h2 : IsOpen {q : Plane | b < q.2} := by
      change IsOpen (Prod.snd ⁻¹' Ioi b)
      exact isOpen_Ioi.preimage continuous_snd
    have h3 : IsOpen {q : Plane | q.2 < c} := by
      change IsOpen (Prod.snd ⁻¹' Iio c)
      exact isOpen_Iio.preimage continuous_snd
    simpa only [Set.ofPred_and] using h1.inter (h2.inter h3)
  have hmem : ((0 : ℝ), θ) ∈ {q : Plane |
      q.1 < radius hφ hK k ∧ b < q.2 ∧ q.2 < c} := by
    exact ⟨radius_pos hφ hK k, hb, hc⟩
  have heq : diagonalExtension hφ hK =ᶠ[𝓝 ((0 : ℝ), θ)]
      (fun p : Plane => joinedProduct (reflectionOrder k) φ p +
        ∑' t : ℕ, localizedCorrection hφ hK a b c d (k + t) p) := by
    filter_upwards [hOpen.mem_nhds hmem] with q hq
    have hqθ : q.2 ∈ K := hsub ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    rw [diagonalExtension_inner_collar_eq hφ hK k hq.1.le hqθ]
    congr 1
    apply tsum_congr
    intro t
    simp [localizedCorrection,
      angularCutoff_one hab hcd hq.2.1.le hq.2.2.le]
  exact hsum.contDiffAt.congr_of_eventuallyEq heq

/-- Joint C∞ regularity of the actual diagonal extension at a seam angle
strictly inside an angular plateau supported in `K`. -/
theorem diagonalExtension_contDiffAt_seam_infty
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (had : a ≤ d)
    (hsub : Icc a d ⊆ K)
    {θ : ℝ} (hb : b < θ) (hc : θ < c) :
    ContDiffAt ℝ ∞ (diagonalExtension hφ hK) ((0 : ℝ), θ) := by
  exact contDiffAt_infty.mpr fun k =>
    diagonalExtension_contDiffAt_seam_nat hφ hK hab hcd had hsub k hb hc

/-- The single diagonal extension is jointly smooth across the seam at
every angular point in the interior of the compact set controlling its
stage estimates. No angular periodicity is assumed here. -/
theorem diagonalExtension_contDiffAt_seam_infty_of_interior
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {θ : ℝ} (hθ : θ ∈ interior K) :
    ContDiffAt ℝ ∞ (diagonalExtension hφ hK) ((0 : ℝ), θ) := by
  obtain ⟨a, d, _hθI, hI, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hθ)
  have hθoo := Icc_mem_nhds_iff.mp hI
  let b : ℝ := (a + θ) / 2
  let c : ℝ := (θ + d) / 2
  have hab : a < b := by dsimp [b]; linarith [hθoo.1]
  have hb : b < θ := by dsimp [b]; linarith [hθoo.1]
  have hc : θ < c := by dsimp [c]; linarith [hθoo.2]
  have hcd : c < d := by dsimp [c]; linarith [hθoo.2]
  have had : a ≤ d := le_of_lt (hθoo.1.trans hθoo.2)
  exact diagonalExtension_contDiffAt_seam_infty hφ hK hab hcd had hsub hb hc

end SteklovLean.ConformalFermiLocalizedCorrection

/-- info: 'SteklovLean.ConformalFermiLocalizedCorrection.localizedCorrection_fullJet_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiLocalizedCorrection.localizedCorrection_fullJet_uniform

/-- info: 'SteklovLean.ConformalFermiLocalizedCorrection.localized_shifted_tsum_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiLocalizedCorrection.localized_shifted_tsum_contDiff

/-- info: 'SteklovLean.ConformalFermiLocalizedCorrection.diagonalExtension_contDiffAt_seam_infty_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiLocalizedCorrection.diagonalExtension_contDiffAt_seam_infty_of_interior
