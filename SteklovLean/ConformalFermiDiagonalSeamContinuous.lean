module

public import SteklovLean.ConformalFermiDiagonalPositiveSmooth
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Continuity of the diagonal extension through the Fermi seam

The zero-order correction series has a geometric majorant uniform over a
compact angular set and the whole new closed half-plane. Mathlib's uniform
series theorem therefore makes the sum continuous there. Closed-set gluing
with the unchanged old half-plane gives continuity across the seam on the
angular strip.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiDiagonalSeamContinuous

open ProductHalfPlaneC1Splice
open ConformalFermiAnnulusCutoff
open ConformalFermiAnnulusDerivative
open ConformalFermiStageNormalJet
open ConformalFermiStageCorrection
open ConformalFermiCorrectionSummability
open SmoothHalfLineReflectionMoments

def angularStrip (K : Set ℝ) : Set Plane := univ ×ˢ K
def oldStrip (K : Set ℝ) : Set Plane := left ∩ angularStrip K
def newStrip (K : Set ℝ) : Set Plane := right ∩ angularStrip K

theorem correction_continuous
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) :
    Continuous (correction hφ hK s) := by
  have hcut : ContDiff ℝ 0
      (fun p : Plane => innerCutoff hφ hK s p.1) :=
    ((innerCutoff_contDiff hφ hK s).comp contDiff_fst).of_le (by simp)
  have hdiff : ContDiff ℝ 0 (stageDifference s φ) :=
    (stageDifference_contDiff hφ s).of_le (by simp)
  have h : ContDiff ℝ 0 (correction hφ hK s) := by
    unfold correction
    exact hcut.mul hdiff
  exact h.continuous

theorem correction_tsum_continuousOn_newStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (fun p : Plane => ∑' s : ℕ, correction hφ hK s p)
      (newStrip K) := by
  apply continuousOn_tsum
    (u := fun s : ℕ =>
      correctionJetConstant hφ hK 0 * (1 / 2 : ℝ) ^ (s + 1))
  · intro s
    exact (correction_continuous hφ hK s).continuousOn
  · exact summable_correction_normalJet_majorant hφ hK 0
  · intro s p hp
    have hpnew : 0 ≤ p.1 := hp.1.1
    have hpK : p.2 ∈ K := hp.2.2
    simpa only [iteratedDeriv_zero] using
      (correction_normalJet_uniform_nonneg_side hφ hK s 0 (Nat.zero_le _)
        hpnew hpK)

theorem diagonalExtension_continuousOn_oldStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (diagonalExtension hφ hK) (oldStrip K) := by
  apply (hφ.continuousOn.mono (show oldStrip K ⊆ left from inter_subset_left)).congr
  intro p hp
  exact diagonalExtension_old hφ hK hp.1.1

theorem diagonalExtension_continuousOn_newStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (diagonalExtension hφ hK) (newStrip K) := by
  unfold diagonalExtension
  exact (joinedProduct_continuous _ hφ.continuousOn).continuousOn.add
    (correction_tsum_continuousOn_newStrip hφ hK)

theorem isClosed_oldStrip {K : Set ℝ} (hK : IsCompact K) :
    IsClosed (oldStrip K) := by
  unfold oldStrip angularStrip left
  exact (isClosed_Iic.prod isClosed_univ).inter (isClosed_univ.prod hK.isClosed)

theorem isClosed_newStrip {K : Set ℝ} (hK : IsCompact K) :
    IsClosed (newStrip K) := by
  unfold newStrip angularStrip right
  exact (isClosed_Ici.prod isClosed_univ).inter (isClosed_univ.prod hK.isClosed)

theorem oldStrip_union_newStrip (K : Set ℝ) :
    oldStrip K ∪ newStrip K = angularStrip K := by
  ext p
  simp only [oldStrip, newStrip, angularStrip, left, right, mem_union,
    mem_inter_iff, mem_prod, mem_univ, and_true]
  constructor
  · rintro (⟨_, hpK⟩ | ⟨_, hpK⟩) <;> exact hpK
  · intro hpK
    rcases le_total p.1 0 with hleft | hright
    · exact Or.inl ⟨hleft, hpK⟩
    · exact Or.inr ⟨hright, hpK⟩

/-- The diagonal candidate is continuous through the seam on every
compact angular strip used to choose its radii. -/
theorem diagonalExtension_continuousOn_angularStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (diagonalExtension hφ hK) (angularStrip K) := by
  rw [← oldStrip_union_newStrip]
  exact (diagonalExtension_continuousOn_oldStrip hφ hK).union_of_isClosed
    (diagonalExtension_continuousOn_newStrip hφ hK)
    (isClosed_oldStrip hK) (isClosed_newStrip hK)

theorem diagonalExtension_continuousAt_seam
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) {θ : ℝ}
    (hθ : θ ∈ interior K) :
    ContinuousAt (diagonalExtension hφ hK) (0, θ) := by
  have hmem : (0, θ) ∈ angularStrip K := by
    exact ⟨trivial, interior_subset hθ⟩
  have hnhds : angularStrip K ∈ 𝓝 ((0, θ) : Plane) := by
    change (univ ×ˢ K) ∈ 𝓝 ((0, θ) : Plane)
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod univ_mem (mem_interior_iff_mem_nhds.mp hθ)
  exact (diagonalExtension_continuousOn_angularStrip hφ hK (0, θ) hmem).continuousAt hnhds

/-- A positive source seam value stays positive on some genuine product
neighborhood after diagonal continuation. -/
theorem diagonalExtension_eventually_pos_at_seam
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) {θ : ℝ}
    (hθ : θ ∈ interior K) (hpos : 0 < φ (0, θ)) :
    ∀ᶠ p : Plane in 𝓝 ((0, θ) : Plane),
      0 < diagonalExtension hφ hK p := by
  have hvalue : 0 < diagonalExtension hφ hK (0, θ) := by
    rw [diagonalExtension_old hφ hK (by norm_num)]
    exact hpos
  exact (diagonalExtension_continuousAt_seam hφ hK hθ).eventually
    (eventually_gt_nhds hvalue)

end SteklovLean.ConformalFermiDiagonalSeamContinuous

/-- info: 'SteklovLean.ConformalFermiDiagonalSeamContinuous.correction_tsum_continuousOn_newStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalSeamContinuous.correction_tsum_continuousOn_newStrip

/-- info: 'SteklovLean.ConformalFermiDiagonalSeamContinuous.diagonalExtension_continuousAt_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalSeamContinuous.diagonalExtension_continuousAt_seam

/-- info: 'SteklovLean.ConformalFermiDiagonalSeamContinuous.diagonalExtension_eventually_pos_at_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalSeamContinuous.diagonalExtension_eventually_pos_at_seam
