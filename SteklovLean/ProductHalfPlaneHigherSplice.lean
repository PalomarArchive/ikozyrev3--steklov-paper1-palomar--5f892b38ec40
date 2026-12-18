module

public import SteklovLean.ProductHalfPlaneC1Splice

@[expose] public section

/-!
# Continuous full-jet fields across a product half-plane seam

For a closed-half-plane splice, matching an arbitrary finite full Fréchet
jet makes the corresponding piecewise one-sided jet field globally
continuous. This is the continuity half of the generic joint Cn gluing
argument.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 1024
open Set
open scoped ContDiff

namespace SteklovLean.ProductHalfPlaneHigherSplice

open ProductHalfPlaneC1Splice

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def jetSplice (m : ℕ) (f g : Plane → F) (p : Plane) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Plane) F :=
  if p.1 ≤ 0 then iteratedFDerivWithin ℝ m f left p
    else iteratedFDerivWithin ℝ m g right p

/-- Every nonterminal full within-jet of a Cn function is C1 on its own
closed half-plane; its derivative is the currying of the next jet. -/
theorem iteratedJet_contDiffOn_one (n m : ℕ) (hm : m + 1 ≤ n)
    {f : Plane → F} {s : Set Plane}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ m f s) s := by
  have hdiff : DifferentiableOn ℝ
      (iteratedFDerivWithin ℝ m f s) s :=
    hf.differentiableOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_of_succ_le hm) hs
  have hnext : ContinuousOn (iteratedFDerivWithin ℝ (m + 1) f s) s :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hs
  have hCurry : ContinuousOn
      (fun p => (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => Plane) F)
        (iteratedFDerivWithin ℝ (m + 1) f s p)) s :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => Plane) F).continuous.comp_continuousOn hnext
  have hD : ContDiffOn ℝ 0
      (fderivWithin ℝ (iteratedFDerivWithin ℝ m f s) s) s := by
    rw [fderivWithin_iteratedFDerivWithin]
    exact contDiffOn_zero.mpr hCurry
  have h := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) hs).mpr
    ⟨hdiff, (by norm_num), hD⟩
  convert h using 1
  norm_num

theorem jetSplice_continuous (n m : ℕ) (hm : m ≤ n)
    {f g : Plane → F}
    (hf : ContDiffOn ℝ n f left)
    (hg : ContDiffOn ℝ n g right)
    (hmatch : ∀ θ, iteratedFDerivWithin ℝ m f left (0, θ) =
      iteratedFDerivWithin ℝ m g right (0, θ)) :
    Continuous (jetSplice m f g) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hJL : ContinuousOn (jetSplice m f g) left :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hUL).congr (by
      intro p hp
      change (if p.1 ≤ 0 then iteratedFDerivWithin ℝ m f left p else
        iteratedFDerivWithin ℝ m g right p) =
        iteratedFDerivWithin ℝ m f left p
      have hle : p.1 ≤ 0 := hp.1
      simp [hle])
  have hJR : ContinuousOn (jetSplice m f g) right :=
    (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hUR).congr (by
      intro p hp
      by_cases hz : p.1 = 0
      · rcases p with ⟨u, θ⟩
        dsimp at hz
        subst u
        simp [jetSplice, hmatch θ]
      · have hpos : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm hz)
        simp [jetSplice, not_le.mpr hpos])
  have h := hJL.union_of_isClosed hJR
    (isClosed_Iic.prod isClosed_univ) (isClosed_Ici.prod isClosed_univ)
  have hunion : left ∪ right = (univ : Set Plane) := by
    ext p
    simp only [left, right, mem_union, mem_prod, mem_univ, and_true, iff_true]
    exact le_total p.1 0
  rw [hunion] at h
  exact continuousOn_univ.mp h

/-- Matching adjacent full jets make the lower piecewise jet field
jointly C1. This is the derivative step used by the all-order splice. -/
theorem jetSplice_contDiff_one (n m : ℕ) (hm : m + 1 ≤ n)
    {f g : Plane → F}
    (hf : ContDiffOn ℝ n f left)
    (hg : ContDiffOn ℝ n g right)
    (hmatch : ∀ θ, iteratedFDerivWithin ℝ m f left (0, θ) =
      iteratedFDerivWithin ℝ m g right (0, θ))
    (hmatchNext : ∀ θ,
      iteratedFDerivWithin ℝ (m + 1) f left (0, θ) =
        iteratedFDerivWithin ℝ (m + 1) g right (0, θ)) :
    ContDiff ℝ 1 (jetSplice m f g) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hf1 := iteratedJet_contDiffOn_one n m hm hUL hf
  have hg1 := iteratedJet_contDiffOn_one n m hm hUR hg
  have hD (θ : ℝ) :
      fderivWithin ℝ (iteratedFDerivWithin ℝ m f left) left (0, θ) =
        fderivWithin ℝ (iteratedFDerivWithin ℝ m g right) right (0, θ) := by
    simp only [fderivWithin_iteratedFDerivWithin, Function.comp_apply]
    exact congrArg _ (hmatchNext θ)
  have h := splice_contDiff hf1 hg1 hmatch hD
  change ContDiff ℝ 1
    (splice (iteratedFDerivWithin ℝ m f left)
      (iteratedFDerivWithin ℝ m g right))
  exact h

/-- The ordinary derivative of the globally glued m-th full jet is the
currying of the globally glued (m+1)-st full jet. -/
theorem fderiv_jetSplice (n m : ℕ) (hm : m + 1 ≤ n)
    {f g : Plane → F}
    (hf : ContDiffOn ℝ n f left)
    (hg : ContDiffOn ℝ n g right)
    (hmatch : ∀ θ, iteratedFDerivWithin ℝ m f left (0, θ) =
      iteratedFDerivWithin ℝ m g right (0, θ))
    (hmatchNext : ∀ θ,
      iteratedFDerivWithin ℝ (m + 1) f left (0, θ) =
        iteratedFDerivWithin ℝ (m + 1) g right (0, θ)) :
    fderiv ℝ (jetSplice m f g) =
      fun p => (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => Plane) F) (jetSplice (m + 1) f g p) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hf1 := iteratedJet_contDiffOn_one n m hm hUL hf
  have hg1 := iteratedJet_contDiffOn_one n m hm hUR hg
  have hD (θ : ℝ) :
      fderivWithin ℝ (iteratedFDerivWithin ℝ m f left) left (0, θ) =
        fderivWithin ℝ (iteratedFDerivWithin ℝ m g right) right (0, θ) := by
    simp only [fderivWithin_iteratedFDerivWithin, Function.comp_apply]
    exact congrArg _ (hmatchNext θ)
  have h := fderiv_splice hf1 hg1 hmatch hD
  change fderiv ℝ (jetSplice m f g) = _ at h
  rw [h]
  funext p
  by_cases hle : p.1 ≤ 0
  · simp [jetSplice, hle, fderivWithin_iteratedFDerivWithin]
  · simp [jetSplice, hle, fderivWithin_iteratedFDerivWithin]

/-- All matched full one-sided jets through order n give the corresponding
piecewise m-th jet its expected joint finite differentiability order. -/
theorem jetSplice_contDiff_order (n d : ℕ)
    {f g : Plane → F}
    (hf : ContDiffOn ℝ n f left)
    (hg : ContDiffOn ℝ n g right)
    (hmatch : ∀ j ≤ n, ∀ θ,
      iteratedFDerivWithin ℝ j f left (0, θ) =
        iteratedFDerivWithin ℝ j g right (0, θ))
    (m : ℕ) (hmd : m + d ≤ n) :
    ContDiff ℝ d (jetSplice m f g) := by
  induction d generalizing m with
  | zero =>
      have hm : m ≤ n := by omega
      exact contDiff_zero.mpr
        (jetSplice_continuous n m hm hf hg (hmatch m hm))
  | succ d ih =>
      have hm : m + 1 ≤ n := by omega
      have hnext : ContDiff ℝ d (jetSplice (m + 1) f g) :=
        ih (m + 1) (by omega)
      have hC1 : ContDiff ℝ 1 (jetSplice m f g) :=
        jetSplice_contDiff_one n m hm hf hg
          (hmatch m (by omega)) (hmatch (m + 1) hm)
      have hD : ContDiff ℝ d (fderiv ℝ (jetSplice m f g)) := by
        rw [fderiv_jetSplice n m hm hf hg
          (hmatch m (by omega)) (hmatch (m + 1) hm)]
        exact (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (m + 1) => Plane) F).contDiff.comp hnext
      have h := (contDiff_succ_iff_fderiv (n := (d : ℕ∞ω))).mpr
        ⟨hC1.differentiable_one, (by simp), hD⟩
      convert h using 1
      norm_num

/-- Full agreement of all one-sided Fréchet jets through order n glues
closed-half-plane Cn functions into a genuinely joint Cn function. -/
theorem splice_contDiff_nat (n : ℕ)
    {f g : Plane → F}
    (hf : ContDiffOn ℝ n f left)
    (hg : ContDiffOn ℝ n g right)
    (hmatch : ∀ j ≤ n, ∀ θ,
      iteratedFDerivWithin ℝ j f left (0, θ) =
        iteratedFDerivWithin ℝ j g right (0, θ)) :
    ContDiff ℝ n (splice f g) := by
  have hJ : ContDiff ℝ n (jetSplice 0 f g) :=
    jetSplice_contDiff_order n n hf hg hmatch 0 (by simp)
  have hC : ContDiff ℝ n
      (fun p => (jetSplice 0 f g p).curry0) :=
    (continuousMultilinearCurryFin0 ℝ Plane F).contDiff.comp hJ
  have heq : (fun p => (jetSplice 0 f g p).curry0) = splice f g := by
    funext p
    by_cases hle : p.1 ≤ 0
    · simp [jetSplice, splice, hle, iteratedFDerivWithin_zero_eq_comp]
    · simp [jetSplice, splice, hle, iteratedFDerivWithin_zero_eq_comp]
  rw [heq] at hC
  exact hC

/-- A single pair of smooth functions with all full one-sided jets matched
has a smooth global splice. The hypothesis refers to one fixed new-side
function, not to a family depending on the derivative order. -/
theorem splice_contDiff_infty
    {f g : Plane → F}
    (hf : ContDiffOn ℝ ∞ f left)
    (hg : ContDiffOn ℝ ∞ g right)
    (hmatch : ∀ j : ℕ, ∀ θ,
      iteratedFDerivWithin ℝ j f left (0, θ) =
        iteratedFDerivWithin ℝ j g right (0, θ)) :
    ContDiff ℝ ∞ (splice f g) := by
  rw [contDiff_infty]
  intro n
  exact splice_contDiff_nat n (hf.of_le (by simp)) (hg.of_le (by simp))
    (fun j _ θ => hmatch j θ)

end SteklovLean.ProductHalfPlaneHigherSplice

/-- info: 'SteklovLean.ProductHalfPlaneHigherSplice.splice_contDiff_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneHigherSplice.splice_contDiff_nat

/-- info: 'SteklovLean.ProductHalfPlaneHigherSplice.splice_contDiff_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneHigherSplice.splice_contDiff_infty
