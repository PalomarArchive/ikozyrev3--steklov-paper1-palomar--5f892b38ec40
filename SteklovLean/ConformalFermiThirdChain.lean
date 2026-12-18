module

public import SteklovLean.ConformalFermiThirdMoment

@[expose] public section

/-!
# One-sided third chain for the finite product reflection

The full second differential field is a weighted sum of source second
differentials. Its fixed two-slot sample precomposition is continuous linear,
which gives a typed interface for the third one-sided chain rule.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 1024
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.ConformalFermiThirdChain

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ConformalFermiSecondMoment
open ConformalFermiSecondChain
open ConformalFermiThirdMoment
open ProductHalfPlaneC1Splice

abbrev FirstJet := Plane →L[ℝ] ℝ
abbrev SecondJet := Plane →L[ℝ] FirstJet
abbrev ThirdJet := Plane →L[ℝ] SecondJet

/-- Precompose both arguments of a second differential with one fixed
normal sample map. -/
def precomposeSecondSample (n : ℕ) (i : Fin (n + 1)) :
    SecondJet →L[ℝ] SecondJet :=
  (ContinuousLinearMap.compL ℝ Plane FirstJet FirstJet (precomposeSample n i)).comp
    ((ContinuousLinearMap.compL ℝ Plane Plane FirstJet).flip (sampleMap n i))

@[simp] theorem precomposeSecondSample_apply (n : ℕ) (i : Fin (n + 1))
    (B : SecondJet) :
    precomposeSecondSample n i B =
      (precomposeSample n i).comp (B.comp (sampleMap n i)) := rfl

def reflectedSecondField (n : ℕ) (φ : Plane → ℝ) (p : Plane) : SecondJet :=
  ∑ i : Fin (n + 1), (weight n i) •
    precomposeSecondSample n i
      (fderivWithin ℝ (fderivWithin ℝ φ left) left (sampleMap n i p))

theorem reflectedSecondField_eq_fderivWithin (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left)
    (p : Plane) (hp : p ∈ right) :
    reflectedSecondField n φ p =
      fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right)
        right p := by
  rw [reflectedProduct_second_fderivWithin n hφ p hp]
  rfl

/-- The typed third-order chain-rule candidate has exactly the original
third Fréchet differential at the seam. -/
theorem reflectedThirdField_seam (n : ℕ) (hn : 3 ≤ n)
    (C : ThirdJet) :
    (∑ i : Fin (n + 1), (weight n i) •
      (precomposeSecondSample n i).comp (C.comp (sampleMap n i))) = C := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simpa [precomposeSecondSample_apply, precomposeSample_apply,
    sum_apply, smul_apply, smul_eq_mul] using
    reflected_full_third_moment n hn C u v w

theorem reflectedSecondField_hasFDerivWithinAt (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 3 φ left)
    (p : Plane) (hp : p ∈ right) :
    HasFDerivWithinAt (reflectedSecondField n φ)
      (∑ i : Fin (n + 1), (weight n i) •
        (precomposeSecondSample n i).comp
          ((fderivWithin ℝ
            (fderivWithin ℝ (fderivWithin ℝ φ left) left) left
            (sampleMap n i p)).comp (sampleMap n i))) right p := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ 2 (fderivWithin ℝ φ left) left :=
    hφ.fderivWithin hUL (by norm_num)
  have hB : ContDiffOn ℝ 1
      (fderivWithin ℝ (fderivWithin ℝ φ left) left) left :=
    hD.fderivWithin hUL (by norm_num)
  have hterm (i : Fin (n + 1)) :
      HasFDerivWithinAt
        (fun q : Plane => (weight n i) •
          precomposeSecondSample n i
            (fderivWithin ℝ (fderivWithin ℝ φ left) left (sampleMap n i q)))
        ((weight n i) •
          (precomposeSecondSample n i).comp
            ((fderivWithin ℝ
              (fderivWithin ℝ (fderivWithin ℝ φ left) left) left
              (sampleMap n i p)).comp (sampleMap n i))) right p := by
    have hsample : sampleMap n i p ∈ left := sampleMap_mapsTo n i hp
    have hBi : HasFDerivWithinAt
        (fderivWithin ℝ (fderivWithin ℝ φ left) left)
        (fderivWithin ℝ
          (fderivWithin ℝ (fderivWithin ℝ φ left) left) left
          (sampleMap n i p)) left (sampleMap n i p) :=
      (hB.differentiableOn_one _ hsample).hasFDerivWithinAt
    have hc := hBi.comp p (sampleMap n i).hasFDerivAt.hasFDerivWithinAt
      (sampleMap_mapsTo n i)
    have hp' := (precomposeSecondSample n i).hasFDerivAt.comp_hasFDerivWithinAt p hc
    simpa [Pi.smul_def] using hp'.const_smul (weight n i)
  exact HasFDerivWithinAt.fun_sum
    (s := right) (x := p) (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun i _ => hterm i)

theorem reflectedProduct_third_hasFDerivWithinAt_seam (n : ℕ) (hn : 3 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 3 φ left) (θ : ℝ) :
    HasFDerivWithinAt
      (fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right) right)
      (fderivWithin ℝ
        (fderivWithin ℝ (fderivWithin ℝ φ left) left) left (0, θ))
      right (0, θ) := by
  have hp : (0, θ) ∈ right := by simp [right]
  have h := reflectedSecondField_hasFDerivWithinAt n hφ (0, θ) hp
  simp only [sampleMap_seam] at h
  rw [reflectedThirdField_seam n hn] at h
  exact h.congr' (by
    intro p hp
    exact (reflectedSecondField_eq_fderivWithin n
      (hφ.of_le (by norm_num)) p hp).symm) hp

theorem reflectedProduct_third_fderivWithin_seam (n : ℕ) (hn : 3 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 3 φ left) (θ : ℝ) :
    fderivWithin ℝ
      (fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right) right)
      right (0, θ) =
      fderivWithin ℝ
        (fderivWithin ℝ (fderivWithin ℝ φ left) left) left (0, θ) := by
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact (reflectedProduct_third_hasFDerivWithinAt_seam n hn hφ θ).fderivWithin
    (hUR (0, θ) (by simp [right]))

/-- Every finite Lagrange reflection of order at least three is a genuine
joint C3 extension in the normal and tangential variables. -/
theorem joinedProduct_contDiff_three (n : ℕ) (hn : 3 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 3 φ left) :
    ContDiff ℝ 3 (joinedProduct n φ) := by
  have hright : ContDiffOn ℝ 3 (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n 3 hφ
  have h0 (θ : ℝ) : φ (0, θ) = reflectedProduct n φ (0, θ) :=
    (reflectedProduct_zero n φ θ).symm
  have h1 (θ : ℝ) : fderivWithin ℝ φ left (0, θ) =
      fderivWithin ℝ (reflectedProduct n φ) right (0, θ) :=
    (reflectedProduct_fderivWithin_seam n (by omega)
      (hφ.of_le (by norm_num)) θ).symm
  have h2 (θ : ℝ) :
      fderivWithin ℝ (fderivWithin ℝ φ left) left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right)
          right (0, θ) :=
    (reflectedProduct_second_fderivWithin_seam n (by omega)
      (hφ.of_le (by norm_num)) θ).symm
  have h3 (θ : ℝ) :
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ φ left) left)
        left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ
          (fderivWithin ℝ (reflectedProduct n φ) right) right)
          right (0, θ) :=
    (reflectedProduct_third_fderivWithin_seam n hn hφ θ).symm
  have h := splice_contDiff_three hφ hright h0 h1 h2 h3
  change ContDiff ℝ 3 (splice φ (reflectedProduct n φ))
  exact h

end SteklovLean.ConformalFermiThirdChain

/-- info: 'SteklovLean.ConformalFermiThirdChain.joinedProduct_contDiff_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiThirdChain.joinedProduct_contDiff_three
