module

public import SteklovLean.PlanarFluxOneSided
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# Joint C1 gluing along a planar product seam

Two one-sided normed-space-valued functions with matching values and full
one-sided Fréchet derivatives at the seam form a jointly C1 function.
This is the generic differential gluing step for finite normal reflections.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ProductHalfPlaneC1Splice

abbrev Plane := ℝ × ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def left : Set Plane := Iic (0 : ℝ) ×ˢ univ
def right : Set Plane := Ici (0 : ℝ) ×ˢ univ

def splice (f g : Plane → F) (p : Plane) : F :=
  if p.1 ≤ 0 then f p else g p

private theorem left_union_right : left ∪ right = (univ : Set Plane) := by
  ext p
  simp only [left, right, mem_union, mem_prod, mem_univ, and_true, iff_true]
  exact le_total p.1 0

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem splice_left (f g : Plane → F) {p : Plane} (hp : p ∈ left) :
    splice f g p = f p := by
  have hp' : p.1 ≤ 0 := hp.1
  simp [splice, hp']

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem splice_right (f g : Plane → F)
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    {p : Plane} (hp : p ∈ right) : splice f g p = g p := by
  rcases p with ⟨u, θ⟩
  have hp' : 0 ≤ u := hp.1
  rcases eq_or_lt_of_le hp' with rfl | hpos
  · simp [splice, h0]
  · simp [splice, not_le.mpr hpos]

/-- Matching full one-sided differentials give an ordinary differential at
every seam point. -/
private theorem hasFDerivAt_seam {f g : Plane → F}
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    {p : Plane} (hp : p.1 = 0)
    {D : Plane →L[ℝ] F}
    (hf : HasFDerivWithinAt f D left p)
    (hg : HasFDerivWithinAt g D right p) :
    HasFDerivAt (splice f g) D p := by
  have hleft : HasFDerivWithinAt (splice f g) D left p :=
    hf.congr' (by intro q hq; exact splice_left f g hq)
      (by simp [left, hp])
  have hright : HasFDerivWithinAt (splice f g) D right p :=
    hg.congr' (by intro q hq; exact splice_right f g h0 hq)
      (by simp [right, hp])
  have h := hleft.union hright
  rw [left_union_right] at h
  exact h.hasFDerivAt Filter.univ_mem

/-- Generic joint C1 gluing from closed half-plane C1 data and matching
full one-sided Fréchet differentials on the entire seam. -/
theorem splice_contDiff {f g : Plane → F}
    (hf : ContDiffOn ℝ 1 f left)
    (hg : ContDiffOn ℝ 1 g right)
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    (hD : ∀ θ, fderivWithin ℝ f left (0, θ) =
      fderivWithin ℝ g right (0, θ)) :
    ContDiff ℝ 1 (splice f g) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  let J : Plane → Plane →L[ℝ] F := fun p =>
    if p.1 ≤ 0 then fderivWithin ℝ f left p else fderivWithin ℝ g right p
  have hJleft : ContinuousOn J left :=
    (hf.continuousOn_fderivWithin hUL (by norm_num)).congr (by
      intro p hp
      change (if p.1 ≤ 0 then fderivWithin ℝ f left p else
        fderivWithin ℝ g right p) = fderivWithin ℝ f left p
      split_ifs with h
      · rfl
      · exact (h hp.1).elim)
  have hJright : ContinuousOn J right :=
    (hg.continuousOn_fderivWithin hUR (by norm_num)).congr (by
      intro p hp
      by_cases hz : p.1 = 0
      · rcases p with ⟨u, θ⟩
        dsimp at hz
        subst u
        simp [J, hD θ]
      · have hpos : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm hz)
        simp [J, not_le.mpr hpos])
  have hJcont : Continuous J := by
    have h := hJleft.union_of_isClosed hJright
      (isClosed_Iic.prod isClosed_univ) (isClosed_Ici.prod isClosed_univ)
    rw [left_union_right] at h
    exact continuousOn_univ.mp h
  have hJder (p : Plane) : HasFDerivAt (splice f g) (J p) p := by
    rcases lt_trichotomy p.1 0 with hneg | hzero | hpos
    · have hpL : p ∈ left := ⟨hneg.le, mem_univ _⟩
      have hnear : left ∈ 𝓝 p :=
        prod_mem_nhds (Iic_mem_nhds hneg) univ_mem
      have hloc : splice f g =ᶠ[𝓝 p] f := by
        filter_upwards [hnear] with q hq
        exact splice_left f g hq
      have hd := ((hf.differentiableOn_one p hpL).hasFDerivWithinAt).hasFDerivAt hnear
      simpa [J, hneg.le] using hd.congr_of_eventuallyEq hloc
    · rcases p with ⟨u, θ⟩
      dsimp at hzero
      subst u
      have hpL : (0, θ) ∈ left := by simp [left]
      have hpR : (0, θ) ∈ right := by simp [right]
      have hf' := (hf.differentiableOn_one (0, θ) hpL).hasFDerivWithinAt
      have hg' := (hg.differentiableOn_one (0, θ) hpR).hasFDerivWithinAt
      have hg'' : HasFDerivWithinAt g (fderivWithin ℝ f left (0, θ))
          right (0, θ) := by
        rw [hD θ]
        exact hg'
      simpa [J] using hasFDerivAt_seam h0 rfl hf' hg''
    · have hpR : p ∈ right := ⟨hpos.le, mem_univ _⟩
      have hnear : right ∈ 𝓝 p :=
        prod_mem_nhds (Ici_mem_nhds hpos) univ_mem
      have hloc : splice f g =ᶠ[𝓝 p] g := by
        filter_upwards [hnear] with q hq
        exact splice_right f g h0 hq
      have hd := ((hg.differentiableOn_one p hpR).hasFDerivWithinAt).hasFDerivAt hnear
      simpa [J, not_le.mpr hpos] using hd.congr_of_eventuallyEq hloc
  apply contDiff_iff_contDiffAt.mpr
  intro p
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  exact ⟨J, ⟨univ, Filter.univ_mem, fun q _ => hJder q⟩,
    (contDiff_zero.mpr hJcont).contDiffAt⟩

/-- The full global differential of a matched C1 splice is the splice of
the two one-sided full differentials. This exact identity is the induction
interface for joint higher-order regularity. -/
theorem fderiv_splice {f g : Plane → F}
    (hf : ContDiffOn ℝ 1 f left)
    (hg : ContDiffOn ℝ 1 g right)
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    (hD : ∀ θ, fderivWithin ℝ f left (0, θ) =
      fderivWithin ℝ g right (0, θ)) :
    fderiv ℝ (splice f g) =
      fun p => if p.1 ≤ 0 then fderivWithin ℝ f left p
        else fderivWithin ℝ g right p := by
  funext p
  rcases lt_trichotomy p.1 0 with hneg | hzero | hpos
  · have hnear : left ∈ 𝓝 p :=
      prod_mem_nhds (Iic_mem_nhds hneg) univ_mem
    have hloc : splice f g =ᶠ[𝓝 p] f := by
      filter_upwards [hnear] with q hq
      exact splice_left f g hq
    rw [hloc.fderiv_eq, fderivWithin_of_mem_nhds hnear]
    simp [hneg.le]
  · rcases p with ⟨u, θ⟩
    dsimp at hzero
    subst u
    have hpL : (0, θ) ∈ left := by simp [left]
    have hpR : (0, θ) ∈ right := by simp [right]
    have hf' := (hf.differentiableOn_one (0, θ) hpL).hasFDerivWithinAt
    have hg' := (hg.differentiableOn_one (0, θ) hpR).hasFDerivWithinAt
    have hg'' : HasFDerivWithinAt g (fderivWithin ℝ f left (0, θ))
        right (0, θ) := by
      rw [hD θ]
      exact hg'
    simpa using (hasFDerivAt_seam h0 rfl hf' hg'').fderiv
  · have hnear : right ∈ 𝓝 p :=
      prod_mem_nhds (Ici_mem_nhds hpos) univ_mem
    have hloc : splice f g =ᶠ[𝓝 p] g := by
      filter_upwards [hnear] with q hq
      exact splice_right f g h0 hq
    rw [hloc.fderiv_eq, fderivWithin_of_mem_nhds hnear]
    simp [not_le.mpr hpos]

/-- Matching full first and second one-sided Fréchet jets glue C2
functions across the entire planar seam. The first derivative is itself
glued using the normed-space-valued C1 theorem. -/
theorem splice_contDiff_two {f g : Plane → F}
    (hf : ContDiffOn ℝ 2 f left)
    (hg : ContDiffOn ℝ 2 g right)
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    (h1 : ∀ θ, fderivWithin ℝ f left (0, θ) =
      fderivWithin ℝ g right (0, θ))
    (h2 : ∀ θ,
      fderivWithin ℝ (fderivWithin ℝ f left) left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ g right) right (0, θ)) :
    ContDiff ℝ 2 (splice f g) := by
  have hf1 : ContDiffOn ℝ 1 f left := hf.of_le (by norm_num)
  have hg1 : ContDiffOn ℝ 1 g right := hg.of_le (by norm_num)
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ 1 (fderivWithin ℝ f left) left :=
    hf.fderivWithin hUL (by norm_num)
  have hdg : ContDiffOn ℝ 1 (fderivWithin ℝ g right) right :=
    hg.fderivWithin hUR (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ (splice f g)) := by
    rw [fderiv_splice hf1 hg1 h0 h1]
    change ContDiff ℝ 1
      (splice (fderivWithin ℝ f left) (fderivWithin ℝ g right))
    exact splice_contDiff hdf hdg h1 h2
  have hC1 : ContDiff ℝ 1 (splice f g) :=
    splice_contDiff hf1 hg1 h0 h1
  have hC2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (splice f g) :=
    (contDiff_succ_iff_fderiv (n := (1 : ℕ∞ω))).mpr
      ⟨hC1.differentiable (by norm_num), (by simp), hD⟩
  convert hC2 using 1
  norm_num

/-- Full matching of the first three one-sided Fréchet derivative fields
glues two closed-half-plane C3 functions into a jointly C3 function. -/
theorem splice_contDiff_three {f g : Plane → F}
    (hf : ContDiffOn ℝ 3 f left)
    (hg : ContDiffOn ℝ 3 g right)
    (h0 : ∀ θ, f (0, θ) = g (0, θ))
    (h1 : ∀ θ, fderivWithin ℝ f left (0, θ) =
      fderivWithin ℝ g right (0, θ))
    (h2 : ∀ θ,
      fderivWithin ℝ (fderivWithin ℝ f left) left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ g right) right (0, θ))
    (h3 : ∀ θ,
      fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f left) left)
        left (0, θ) =
        fderivWithin ℝ (fderivWithin ℝ
          (fderivWithin ℝ g right) right) right (0, θ)) :
    ContDiff ℝ 3 (splice f g) := by
  have hUL : UniqueDiffOn ℝ left := (uniqueDiffOn_Iic 0).prod uniqueDiffOn_univ
  have hUR : UniqueDiffOn ℝ right := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hf2 : ContDiffOn ℝ 2 f left := hf.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g right := hg.of_le (by norm_num)
  have hdf : ContDiffOn ℝ 2 (fderivWithin ℝ f left) left :=
    hf.fderivWithin hUL (by norm_num)
  have hdg : ContDiffOn ℝ 2 (fderivWithin ℝ g right) right :=
    hg.fderivWithin hUR (by norm_num)
  have hD : ContDiff ℝ 2 (fderiv ℝ (splice f g)) := by
    rw [fderiv_splice (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) h0 h1]
    change ContDiff ℝ 2
      (splice (fderivWithin ℝ f left) (fderivWithin ℝ g right))
    exact splice_contDiff_two hdf hdg h1 h2 h3
  have hC2 : ContDiff ℝ 2 (splice f g) :=
    splice_contDiff_two hf2 hg2 h0 h1 h2
  have hC3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) (splice f g) :=
    (contDiff_succ_iff_fderiv (n := (2 : ℕ∞ω))).mpr
      ⟨hC2.differentiable (by norm_num), (by simp), hD⟩
  convert hC3 using 1
  norm_num

end SteklovLean.ProductHalfPlaneC1Splice

/-- info: 'SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff

/-- info: 'SteklovLean.ProductHalfPlaneC1Splice.fderiv_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneC1Splice.fderiv_splice

/-- info: 'SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff_two

/-- info: 'SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductHalfPlaneC1Splice.splice_contDiff_three
