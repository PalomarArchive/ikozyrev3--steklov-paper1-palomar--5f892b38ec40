module

public import SteklovLean.ConformalFermiCorrectionSummability

@[expose] public section

/-!
# Smoothness of the diagonal extension on the open new side

On every positive normal neighborhood, all sufficiently late annular
corrections vanish. The diagonal extension is therefore locally a finite
sum of smooth reflected functions. This module does not prove smoothness
at the seam.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiDiagonalPositiveSmooth

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiShrinkingScales
open ConformalFermiAnnulusCutoff
open ConformalFermiStageNormalJet
open ConformalFermiStageCorrection
open ConformalFermiCorrectionSummability

def positiveSide : Set Plane := {p | 0 < p.1}

theorem isOpen_positiveSide : IsOpen positiveSide := by
  change IsOpen (Prod.fst ⁻¹' Ioi (0 : ℝ))
  exact isOpen_Ioi.preimage continuous_fst

theorem joinedProduct_contDiffOn_positiveSide
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left) (n : ℕ) :
    ContDiffOn ℝ ∞ (joinedProduct n φ) positiveSide := by
  have hR : ContDiffOn ℝ ∞ (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n ∞ hφ
  apply hR.congr_mono
  · intro p hp
    change 0 < p.1 at hp
    exact joinedProduct_new n φ hp.le
  · intro p hp
    change 0 < p.1 at hp
    change p.1 ∈ Ici (0 : ℝ) ∧ p.2 ∈ univ
    exact ⟨hp.le, trivial⟩

theorem correction_contDiffOn_positiveSide
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    ContDiffOn ℝ ∞ (correction hφ hK s) positiveSide := by
  have hcut : ContDiff ℝ ∞
      (fun p : Plane => innerCutoff hφ hK s p.1) :=
    (innerCutoff_contDiff hφ hK s).comp contDiff_fst
  have hdiff : ContDiffOn ℝ ∞ (stageDifference s φ) positiveSide := by
    unfold stageDifference
    exact (joinedProduct_contDiffOn_positiveSide hφ (reflectionOrder (s + 1))).sub
      (joinedProduct_contDiffOn_positiveSide hφ (reflectionOrder s))
  unfold correction
  exact hcut.contDiffOn.mul hdiff

theorem radius_antitone
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    Antitone (radius hφ hK) :=
  antitone_nat_of_succ_le (fun s => (radius_succ_lt hφ hK s).le)

/-- All late corrections vanish simultaneously on one open neighborhood
of any point with positive normal coordinate. -/
theorem correction_locally_eventually_zero
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {p : Plane} (hp : p ∈ positiveSide) :
    ∃ N : ℕ, ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, ∀ s ≥ N, correction hφ hK s q = 0 := by
  change 0 < p.1 at hp
  obtain ⟨N, hN⟩ :=
    ((radius_tendsto_zero hφ hK).eventually_lt_const
      (show (0 : ℝ) < p.1 / 2 by linarith)).exists
  let V : Set Plane := {q | p.1 / 2 < q.1}
  refine ⟨N, V, ?_, ?_, ?_⟩
  · change IsOpen (Prod.fst ⁻¹' Ioi (p.1 / 2))
    exact isOpen_Ioi.preimage continuous_fst
  · change p.1 / 2 < p.1
    linarith
  · intro q hq s hs
    change p.1 / 2 < q.1 at hq
    have hrad : radius hφ hK s ≤ radius hφ hK N :=
      radius_antitone hφ hK hs
    have hqrad : radius hφ hK s ≤ q.1 := by linarith
    simp [correction, innerCutoff_zero hφ hK s hqrad]

theorem diagonalExtension_locally_finite
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    {p : Plane} (hp : p ∈ positiveSide) :
    ∃ N : ℕ, ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ positiveSide ∧
      ∀ q ∈ V, diagonalExtension hφ hK q =
        joinedProduct (reflectionOrder 0) φ q +
          ∑ s ∈ Finset.range N, correction hφ hK s q := by
  obtain ⟨N, V, hVopen, hpV, htail⟩ :=
    correction_locally_eventually_zero hφ hK hp
  refine ⟨N, V ∩ positiveSide, hVopen.inter isOpen_positiveSide,
    ⟨hpV, hp⟩, inter_subset_right, ?_⟩
  intro q hq
  have hzero (s : ℕ) (hs : s ∉ Finset.range N) :
      correction hφ hK s q = 0 := by
    have hsN : N ≤ s := by simpa only [Finset.mem_range, not_lt] using hs
    exact htail q hq.1 s hsN
  unfold diagonalExtension
  rw [tsum_eq_sum hzero]

/-- The single diagonal sum is jointly smooth in both normal and angular
coordinates at every point strictly on the new side. -/
theorem diagonalExtension_contDiffOn_positiveSide
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContDiffOn ℝ ∞ (diagonalExtension hφ hK) positiveSide := by
  intro p hp
  obtain ⟨N, V, hVopen, hpV, hVsubset, hEq⟩ :=
    diagonalExtension_locally_finite hφ hK hp
  have hbase : ContDiffOn ℝ ∞
      (joinedProduct (reflectionOrder 0) φ) V :=
    (joinedProduct_contDiffOn_positiveSide hφ _).mono hVsubset
  have hsum : ContDiffOn ℝ ∞
      (fun q : Plane => ∑ s ∈ Finset.range N, correction hφ hK s q) V := by
    apply ContDiffOn.sum
    intro s hs
    exact (correction_contDiffOn_positiveSide hφ hK s).mono hVsubset
  have hlocal : ContDiffOn ℝ ∞ (diagonalExtension hφ hK) V :=
    (hbase.add hsum).congr hEq
  exact (hlocal p hpV).contDiffAt (hVopen.mem_nhds hpV) |>.contDiffWithinAt

end SteklovLean.ConformalFermiDiagonalPositiveSmooth

/-- info: 'SteklovLean.ConformalFermiDiagonalPositiveSmooth.correction_locally_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalPositiveSmooth.correction_locally_eventually_zero

/-- info: 'SteklovLean.ConformalFermiDiagonalPositiveSmooth.diagonalExtension_locally_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalPositiveSmooth.diagonalExtension_locally_finite

/-- info: 'SteklovLean.ConformalFermiDiagonalPositiveSmooth.diagonalExtension_contDiffOn_positiveSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalPositiveSmooth.diagonalExtension_contDiffOn_positiveSide
