module

public import SteklovLean.ConformalFermiSecondMoment

@[expose] public section

/-!
# One-sided second chain for the finite product reflection

The first reflected derivative is a weighted sum of the source derivative
field composed with each linear normal sample map. The fixed precomposition
of a continuous linear differential is itself continuous linear, so this
formula can be differentiated once more on the new closed half-plane.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.ConformalFermiSecondChain

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ConformalFermiSecondMoment
open ProductHalfPlaneC1Splice

/-- Precomposing a full first differential with a fixed normal sample is
continuous linear on the Banach space of first differentials. -/
def precomposeSample (n : ℕ) (i : Fin (n + 1)) :
    (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip (sampleMap n i)

@[simp] theorem precomposeSample_apply (n : ℕ) (i : Fin (n + 1))
    (D : Plane →L[ℝ] ℝ) :
    precomposeSample n i D = D.comp (sampleMap n i) := rfl

def reflectedFirstField (n : ℕ) (φ : Plane → ℝ) (p : Plane) :
    Plane →L[ℝ] ℝ :=
  ∑ i : Fin (n + 1), (weight n i) •
    precomposeSample n i (fderivWithin ℝ φ left (sampleMap n i p))

theorem reflectedFirstField_eq_fderivWithin (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left)
    (p : Plane) (hp : p ∈ right) :
    reflectedFirstField n φ p =
      fderivWithin ℝ (reflectedProduct n φ) right p := by
  rw [reflectedProduct_fderivWithin n hφ p hp]
  rfl

/-- Differentiate the actual first-derivative field through every normal
sample map and fixed precomposition map. -/
theorem reflectedFirstField_hasFDerivWithinAt (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left)
    (p : Plane) (hp : p ∈ right) :
    HasFDerivWithinAt (reflectedFirstField n φ)
      (∑ i : Fin (n + 1), (weight n i) •
        (precomposeSample n i).comp
          ((fderivWithin ℝ (fderivWithin ℝ φ left) left
            (sampleMap n i p)).comp (sampleMap n i))) right p := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ φ left) left :=
    hφ.fderivWithin hUL (by norm_num)
  have hterm (i : Fin (n + 1)) :
      HasFDerivWithinAt
        (fun q : Plane => (weight n i) •
          precomposeSample n i (fderivWithin ℝ φ left (sampleMap n i q)))
        ((weight n i) •
          (precomposeSample n i).comp
            ((fderivWithin ℝ (fderivWithin ℝ φ left) left
              (sampleMap n i p)).comp (sampleMap n i))) right p := by
    have hsample : sampleMap n i p ∈ left := sampleMap_mapsTo n i hp
    have hDi : HasFDerivWithinAt (fderivWithin ℝ φ left)
        (fderivWithin ℝ (fderivWithin ℝ φ left) left
          (sampleMap n i p)) left (sampleMap n i p) :=
      (hD.differentiableOn_one _ hsample).hasFDerivWithinAt
    have hc := hDi.comp p (sampleMap n i).hasFDerivAt.hasFDerivWithinAt
      (sampleMap_mapsTo n i)
    have hp' := (precomposeSample n i).hasFDerivAt.comp_hasFDerivWithinAt p hc
    simpa [Pi.smul_def] using
      hp'.const_smul (weight n i)
  have hsum := HasFDerivWithinAt.fun_sum
    (s := right) (x := p) (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun i _ => hterm i)
  exact hsum

/-- At the seam, the second chain-rule candidate is exactly the original
full second differential, including the two mixed normal/tangential slots. -/
theorem reflectedSecondField_seam (n : ℕ) (hn : 2 ≤ n)
    (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    (∑ i : Fin (n + 1), (weight n i) •
      (precomposeSample n i).comp (B.comp (sampleMap n i))) = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simpa [precomposeSample_apply, sum_apply,
    smul_apply, smul_eq_mul] using
    reflected_full_second_moment n hn B v w

/-- The actual reflected first-derivative field has the source second
Fréchet differential at every seam point. -/
theorem reflectedProduct_second_hasFDerivWithinAt_seam (n : ℕ) (hn : 2 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left) (θ : ℝ) :
    HasFDerivWithinAt (fderivWithin ℝ (reflectedProduct n φ) right)
      (fderivWithin ℝ (fderivWithin ℝ φ left) left (0, θ))
      right (0, θ) := by
  have hp : (0, θ) ∈ right := by simp [right]
  have h := reflectedFirstField_hasFDerivWithinAt n hφ (0, θ) hp
  simp only [sampleMap_seam] at h
  rw [reflectedSecondField_seam n hn] at h
  exact h.congr' (by
    intro p hp
    exact (reflectedFirstField_eq_fderivWithin n
      (hφ.of_le (by norm_num)) p hp).symm) hp

/-- Exact full second-derivative field on every point of the reflected
closed half-plane, before specializing to the seam. -/
theorem reflectedProduct_second_fderivWithin (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left)
    (p : Plane) (hp : p ∈ right) :
    fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right)
      right p =
      ∑ i : Fin (n + 1), (weight n i) •
        (precomposeSample n i).comp
          ((fderivWithin ℝ (fderivWithin ℝ φ left) left
            (sampleMap n i p)).comp (sampleMap n i)) := by
  have h := reflectedFirstField_hasFDerivWithinAt n hφ p hp
  have h' : HasFDerivWithinAt
      (fderivWithin ℝ (reflectedProduct n φ) right)
      (∑ i : Fin (n + 1), (weight n i) •
        (precomposeSample n i).comp
          ((fderivWithin ℝ (fderivWithin ℝ φ left) left
            (sampleMap n i p)).comp (sampleMap n i))) right p :=
    h.congr' (by
      intro q hq
      exact (reflectedFirstField_eq_fderivWithin n
        (hφ.of_le (by norm_num)) q hq).symm) hp
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact h'.fderivWithin (hUR p hp)

theorem reflectedProduct_second_fderivWithin_seam (n : ℕ) (hn : 2 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left) (θ : ℝ) :
    fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right)
      right (0, θ) =
      fderivWithin ℝ (fderivWithin ℝ φ left) left (0, θ) := by
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact (reflectedProduct_second_hasFDerivWithinAt_seam n hn hφ θ).fderivWithin
    (hUR (0, θ) (by simp [right]))

/-- Every finite Lagrange reflection of order at least two is a genuine
joint C2 extension in the normal and tangential variables. -/
theorem joinedProduct_contDiff_two (n : ℕ) (hn : 2 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 2 φ left) :
    ContDiff ℝ 2 (joinedProduct n φ) := by
  have hright : ContDiffOn ℝ 2 (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n 2 hφ
  have h0 (θ : ℝ) : φ (0, θ) = reflectedProduct n φ (0, θ) :=
    (reflectedProduct_zero n φ θ).symm
  have h1 (θ : ℝ) : fderivWithin ℝ φ left (0, θ) =
      fderivWithin ℝ (reflectedProduct n φ) right (0, θ) :=
    (reflectedProduct_fderivWithin_seam n (by omega) (hφ.of_le (by norm_num)) θ).symm
  have h2 (θ : ℝ) :
      fderivWithin ℝ (fderivWithin ℝ φ left) left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ (reflectedProduct n φ) right)
          right (0, θ) :=
    (reflectedProduct_second_fderivWithin_seam n hn hφ θ).symm
  have h := splice_contDiff_two hφ hright h0 h1 h2
  change ContDiff ℝ 2 (splice φ (reflectedProduct n φ))
  exact h

end SteklovLean.ConformalFermiSecondChain

/-- info: 'SteklovLean.ConformalFermiSecondChain.joinedProduct_contDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiSecondChain.joinedProduct_contDiff_two

/-- info: 'SteklovLean.ConformalFermiSecondChain.reflectedProduct_second_fderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiSecondChain.reflectedProduct_second_fderivWithin
