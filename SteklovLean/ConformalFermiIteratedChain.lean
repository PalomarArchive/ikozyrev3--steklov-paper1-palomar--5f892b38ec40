module

public import SteklovLean.ConformalFermiMultilinearMoment
public import SteklovLean.ProductHalfPlaneHigherSplice
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Arbitrary finite-order full derivative of a normal sample

Each normal sample is a continuous linear map whose preimage of the old
closed half-plane is exactly the new one. Mathlib's iterated chain rule then
identifies every full within-derivative of a sampled source function.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.ConformalFermiIteratedChain

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ConformalFermiMultilinearMoment
open ProductHalfPlaneC1Splice
open ProductHalfPlaneHigherSplice

theorem iterated_sampleMap (n : ℕ) (i : Fin (n + 1)) (k : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ k φ left)
    (p : Plane) (hp : p ∈ right) :
    iteratedFDerivWithin ℝ k (φ ∘ sampleMap n i) right p =
      (iteratedFDerivWithin ℝ k φ left (sampleMap n i p)).compContinuousLinearMap
        (fun _ => sampleMap n i) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ (sampleMap n i ⁻¹' left) := by
    rw [sampleMap_preimage_left]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hsample : sampleMap n i p ∈ left := sampleMap_mapsTo n i hp
  have h := (sampleMap n i).iteratedFDerivWithin_comp_right
    (i := k) hφ hUL hUR hsample (by norm_num)
  rwa [sampleMap_preimage_left] at h

/-- Every finite-order full one-sided derivative of the actual reflected
product is the weighted sum of the sampled source derivatives. -/
theorem iterated_reflectedProduct (n k : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ k φ left)
    (p : Plane) (hp : p ∈ right) :
    iteratedFDerivWithin ℝ k (reflectedProduct n φ) right p =
      ∑ i : Fin (n + 1), (weight n i) •
        (iteratedFDerivWithin ℝ k φ left (sampleMap n i p)).compContinuousLinearMap
          (fun _ => sampleMap n i) := by
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hterm (i : Fin (n + 1)) :
      ContDiffWithinAt ℝ k
        (fun q : Plane => weight n i * φ (sampleMap n i q)) right p := by
    have hc : ContDiffOn ℝ k (φ ∘ sampleMap n i) right := by
      rw [← sampleMap_preimage_left n i]
      exact hφ.comp_continuousLinearMap (sampleMap n i)
    simpa [Function.comp_def, Pi.smul_def, smul_eq_mul] using
      (hc.const_smul (weight n i) p hp)
  have hsum := iteratedFDerivWithin_fun_sum_apply
    (s := right) (x := p) (u := (Finset.univ : Finset (Fin (n + 1))))
    hUR hp (fun i _ => hterm i)
  have heq : (fun q : Plane => ∑ i : Fin (n + 1),
      weight n i * φ (sampleMap n i q)) = reflectedProduct n φ := by
    funext q
    simp [reflectedProduct, sampleMap_apply]
  rw [heq] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : ContDiffWithinAt ℝ k (φ ∘ sampleMap n i) right p := by
    have hOn : ContDiffOn ℝ k (φ ∘ sampleMap n i) right := by
      rw [← sampleMap_preimage_left n i]
      exact hφ.comp_continuousLinearMap (sampleMap n i)
    exact hOn p hp
  have hscale := iteratedFDerivWithin_const_smul_apply
    (a := weight n i) hc hUR hp
  rw [iterated_sampleMap n i k hφ p hp] at hscale
  simpa only [Pi.smul_def, smul_eq_mul, Function.comp_def] using hscale

/-- Every finite full one-sided Fréchet jet of the reflected product agrees
with the original source jet along the complete normal/tangential seam. -/
theorem iterated_reflectedProduct_seam (n k : ℕ) (hk : k ≤ n)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ k φ left) (θ : ℝ) :
    iteratedFDerivWithin ℝ k (reflectedProduct n φ) right (0, θ) =
      iteratedFDerivWithin ℝ k φ left (0, θ) := by
  have hp : (0, θ) ∈ right := by simp [right]
  rw [iterated_reflectedProduct n k hφ (0, θ) hp]
  simp only [sampleMap_seam]
  exact reflected_full_multilinear_moment_map n k hk _

/-- Every finite Lagrange reflection order n yields an actual jointly Cn
extension of arbitrary old-side jointly Cn product-coordinate data. -/
theorem joinedProduct_contDiff_order (n : ℕ)
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ n φ left) :
    ContDiff ℝ n (joinedProduct n φ) := by
  have hR : ContDiffOn ℝ n (reflectedProduct n φ) right :=
    reflectedProduct_contDiffOn n n hφ
  have hmatch (j : ℕ) (hj : j ≤ n) (θ : ℝ) :
      iteratedFDerivWithin ℝ j φ left (0, θ) =
        iteratedFDerivWithin ℝ j (reflectedProduct n φ) right (0, θ) :=
    (iterated_reflectedProduct_seam n j hj
      (hφ.of_le (by exact_mod_cast hj)) θ).symm
  have h := splice_contDiff_nat n hφ hR hmatch
  change ContDiff ℝ n (splice φ (reflectedProduct n φ))
  exact h

end SteklovLean.ConformalFermiIteratedChain

/-- info: 'SteklovLean.ConformalFermiIteratedChain.iterated_reflectedProduct_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiIteratedChain.iterated_reflectedProduct_seam

/-- info: 'SteklovLean.ConformalFermiIteratedChain.joinedProduct_contDiff_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiIteratedChain.joinedProduct_contDiff_order
