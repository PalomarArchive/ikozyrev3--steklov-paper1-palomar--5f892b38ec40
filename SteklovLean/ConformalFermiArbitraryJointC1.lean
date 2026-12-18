module

public import SteklovLean.ProductHalfPlaneC1Splice
public import SteklovLean.SmoothHalfLineReflectionMoments

@[expose] public section

/-!
# Full first jet of an arbitrary finite product reflection

The zeroth and first Lagrange moments reproduce both components of the
full Fréchet derivative at the normal-tangential seam. This makes the
generic product C1 splice applicable to every reflection order at least one.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.ConformalFermiArbitraryJointC1

open SmoothHalfLineReflectionMoments ProductHalfPlaneC1Splice

def sampleMap (n : ℕ) (i : Fin (n + 1)) : Plane →L[ℝ] Plane :=
  ((node n i) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem sampleMap_apply (n : ℕ) (i : Fin (n + 1)) (p : Plane) :
    sampleMap n i p = (node n i * p.1, p.2) := by
  ext <;> simp [sampleMap, smul_eq_mul]

theorem sampleMap_mapsTo (n : ℕ) (i : Fin (n + 1)) :
    MapsTo (sampleMap n i) right left := by
  intro p hp
  exact ⟨by simpa [sampleMap_apply] using sample_nonpos n i hp.1,
    mem_univ _⟩

theorem sampleMap_seam (n : ℕ) (i : Fin (n + 1)) (θ : ℝ) :
    sampleMap n i (0, θ) = (0, θ) := by
  simp [sampleMap_apply]

/-- The two scalar moment identities are exactly equality of the entire
normal-tangential linear differential, not just its normal component. -/
theorem reflected_full_first_moment (n : ℕ) (hn : 1 ≤ n)
    (D : Plane →L[ℝ] ℝ) :
    (∑ i : Fin (n + 1), (weight n i) • D.comp (sampleMap n i)) = D := by
  apply ContinuousLinearMap.ext
  intro v
  have hdecomp (i : Fin (n + 1)) :
      D (sampleMap n i v) =
        node n i * D (v.1, 0) + D (0, v.2) := by
    rw [sampleMap_apply]
    have hpair : (node n i * v.1, v.2) =
        node n i • (v.1, 0) + (0, v.2) := by
      ext <;> simp [smul_eq_mul]
    rw [hpair, map_add, map_smul]
    rfl
  calc
    (∑ i : Fin (n + 1), (weight n i) • D.comp (sampleMap n i)) v =
        ∑ i : Fin (n + 1), weight n i * D (sampleMap n i v) := by
          simp [smul_eq_mul]
    _ = (∑ i : Fin (n + 1), weight n i * node n i) * D (v.1, 0) +
        (∑ i : Fin (n + 1), weight n i) * D (0, v.2) := by
          simp_rw [hdecomp, mul_add, ← mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = D v := by
      rw [show (∑ i : Fin (n + 1), weight n i * node n i) = 1 by
        simpa using moment n 1 hn, sum_weight]
      simp only [one_mul]
      rw [← map_add]
      congr 1
      ext <;> simp

/-- The complete one-sided first derivative of the reflected product at
every new-side point is the weighted sum of actual old-side derivatives at
the reflected sample points. -/
theorem reflectedProduct_fderivWithin (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left)
    (p : Plane) (hp : p ∈ right) :
    fderivWithin ℝ (reflectedProduct n φ) right p =
      ∑ i : Fin (n + 1), (weight n i) •
        (fderivWithin ℝ φ left (sampleMap n i p)).comp (sampleMap n i) := by
  have hterm (i : Fin (n + 1)) :
      HasFDerivWithinAt
        (fun q : Plane => weight n i * φ (sampleMap n i q))
        ((weight n i) •
          (fderivWithin ℝ φ left (sampleMap n i p)).comp (sampleMap n i))
        right p := by
    have hsample : sampleMap n i p ∈ left := sampleMap_mapsTo n i hp
    have hDi : HasFDerivWithinAt φ
        (fderivWithin ℝ φ left (sampleMap n i p)) left
        (sampleMap n i p) :=
      (hφ.differentiableOn_one _ hsample).hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun q : Plane => φ (sampleMap n i q))
        ((fderivWithin ℝ φ left (sampleMap n i p)).comp (sampleMap n i))
        right p :=
      hDi.comp p (sampleMap n i).hasFDerivAt.hasFDerivWithinAt
        (sampleMap_mapsTo n i)
    simpa [Pi.smul_def, smul_eq_mul] using hc.const_smul (weight n i)
  have hsum : HasFDerivWithinAt (reflectedProduct n φ)
      (∑ i : Fin (n + 1), (weight n i) •
        (fderivWithin ℝ φ left (sampleMap n i p)).comp (sampleMap n i))
      right p := by
    have h := HasFDerivWithinAt.fun_sum
      (s := right) (x := p) (u := (Finset.univ : Finset (Fin (n + 1))))
      (fun i _ => hterm i)
    have heq : (fun q : Plane => ∑ i : Fin (n + 1),
        weight n i * φ (sampleMap n i q)) = reflectedProduct n φ := by
      funext q
      simp [reflectedProduct, sampleMap_apply]
    rw [← heq]
    exact h
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact hsum.fderivWithin (hUR p hp)

/-- At every seam point, the reflected product has the complete original
one-sided Fréchet differential. -/
theorem reflectedProduct_hasFDerivWithinAt_seam (n : ℕ) (hn : 1 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left) (θ : ℝ) :
    HasFDerivWithinAt (reflectedProduct n φ)
      (fderivWithin ℝ φ left (0, θ)) right (0, θ) := by
  let z : Plane := (0, θ)
  let D := fderivWithin ℝ φ left z
  have hz : z ∈ left := by simp [z, left]
  have hD : HasFDerivWithinAt φ D left z :=
    (hφ.differentiableOn_one z hz).hasFDerivWithinAt
  have hterm (i : Fin (n + 1)) :
      HasFDerivWithinAt
        (fun p : Plane => weight n i * φ (sampleMap n i p))
        ((weight n i) • D.comp (sampleMap n i)) right z := by
    have hDi : HasFDerivWithinAt φ D left (sampleMap n i z) := by
      simpa [z, sampleMap_seam] using hD
    have hc : HasFDerivWithinAt (fun p : Plane => φ (sampleMap n i p))
        (D.comp (sampleMap n i)) right z :=
      hDi.comp z (sampleMap n i).hasFDerivAt.hasFDerivWithinAt
        (sampleMap_mapsTo n i)
    simpa [Pi.smul_def, smul_eq_mul] using hc.const_smul (weight n i)
  have hsum : HasFDerivWithinAt (reflectedProduct n φ)
      (∑ i : Fin (n + 1), (weight n i) • D.comp (sampleMap n i))
      right z := by
    have h := HasFDerivWithinAt.fun_sum
      (s := right) (x := z) (u := (Finset.univ : Finset (Fin (n + 1))))
      (fun i _ => hterm i)
    have heq : (fun p : Plane => ∑ i : Fin (n + 1),
        weight n i * φ (sampleMap n i p)) = reflectedProduct n φ := by
      funext p
      simp [reflectedProduct, sampleMap_apply]
    rw [← heq]
    exact h
  rw [reflected_full_first_moment n hn D] at hsum
  exact hsum

theorem reflectedProduct_fderivWithin_seam (n : ℕ) (hn : 1 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left) (θ : ℝ) :
    fderivWithin ℝ (reflectedProduct n φ) right (0, θ) =
      fderivWithin ℝ φ left (0, θ) := by
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact (reflectedProduct_hasFDerivWithinAt_seam n hn hφ θ).fderivWithin
    (hUR (0, θ) (by simp [right]))

/-- Every finite reflection order at least one produces a genuinely jointly
C1 normal-tangential extension of old-side jointly C1 data. -/
theorem joinedProduct_contDiff_one (n : ℕ) (hn : 1 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left) :
    ContDiff ℝ 1 (joinedProduct n φ) := by
  have hright : ContDiffOn ℝ 1 (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n 1 hφ
  have h0 (θ : ℝ) : φ (0, θ) = reflectedProduct n φ (0, θ) :=
    (reflectedProduct_zero n φ θ).symm
  have hD (θ : ℝ) : fderivWithin ℝ φ left (0, θ) =
      fderivWithin ℝ (reflectedProduct n φ) right (0, θ) :=
    (reflectedProduct_fderivWithin_seam n hn hφ θ).symm
  have h := splice_contDiff hφ hright h0 hD
  change ContDiff ℝ 1 (splice φ (reflectedProduct n φ))
  exact h

/-- The actual finite reflection has the exact piecewise full-derivative
field needed to iterate joint regularity across the seam. -/
theorem fderiv_joinedProduct (n : ℕ) (hn : 1 ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ 1 φ left) :
    fderiv ℝ (joinedProduct n φ) =
      fun p => if p.1 ≤ 0 then fderivWithin ℝ φ left p
        else fderivWithin ℝ (reflectedProduct n φ) right p := by
  have hright : ContDiffOn ℝ 1 (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n 1 hφ
  have h0 (θ : ℝ) : φ (0, θ) = reflectedProduct n φ (0, θ) :=
    (reflectedProduct_zero n φ θ).symm
  have hD (θ : ℝ) : fderivWithin ℝ φ left (0, θ) =
      fderivWithin ℝ (reflectedProduct n φ) right (0, θ) :=
    (reflectedProduct_fderivWithin_seam n hn hφ θ).symm
  change fderiv ℝ (splice φ (reflectedProduct n φ)) = _
  exact fderiv_splice hφ hright h0 hD

end SteklovLean.ConformalFermiArbitraryJointC1

/-- info: 'SteklovLean.ConformalFermiArbitraryJointC1.reflected_full_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiArbitraryJointC1.reflected_full_first_moment

/-- info: 'SteklovLean.ConformalFermiArbitraryJointC1.reflectedProduct_fderivWithin_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiArbitraryJointC1.reflectedProduct_fderivWithin_seam

/-- info: 'SteklovLean.ConformalFermiArbitraryJointC1.joinedProduct_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiArbitraryJointC1.joinedProduct_contDiff_one

/-- info: 'SteklovLean.ConformalFermiArbitraryJointC1.fderiv_joinedProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiArbitraryJointC1.fderiv_joinedProduct
