module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FlatBoundaryCauchy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section

open Complex Filter InnerProductSpace Metric Set
open scoped Laplacian
open Asymptotics

namespace SteklovLean.FlatOddReflection

/-!
# Flat Odd Reflection

This module supplies the flat odd-reflection bridge needed for flat-boundary Cauchy uniqueness.  It
proves invariance of the Laplacian under conjugation, harmonicity of both open half-plane branches,
and exact matching of the first and second derivatives at the seam.  The endpoint turns a `C²`
extension of a function harmonic on the open upper half-ball and zero on its diameter into a
harmonic odd reflection on the full ball.

The `C²` extension is boundary regularity data only: it is not assumed harmonic below or on the
diameter.  Harmonicity at the seam is derived from continuity of the second derivatives and an
upper-half approach.
-/

/-- A generic first-order gluing lemma: a piecewise choice of two branches with the same value and
Fréchet derivative at the seam has that common derivative, with no regularity assumption on the
predicate defining the seam. -/
theorem hasFDerivAt_ite_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → Prop} [DecidablePred p]
    {f g : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g f' x) (hfg : f x = g x) :
    HasFDerivAt (fun y ↦ if p y then f y else g y) f' x := by
  apply HasFDerivAt.of_isLittleO
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hf.isLittleO.bound hc, hg.isLittleO.bound hc] with y hfy hgy
  by_cases hy : p y
  · by_cases hx : p x
    · simpa [hy, hx] using hfy
    · simpa [hy, hx, hfg] using hfy
  · by_cases hx : p x
    · simpa [hy, hx, hfg] using hgy
    · simpa [hy, hx] using hgy

/-- A generic second-order assembly lemma.  The first derivative `D` is itself differentiated with
derivative field `D₂`; the two local `HasFDerivAt` hypotheses are strictly weaker data than the
conclusion and are convenient for piecewise gluing. -/
theorem contDiffAt_two_of_eventually_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {D : E → E →L[ℝ] F} {D₂ : E → E →L[ℝ] E →L[ℝ] F} {x : E}
    (hf : ∀ᶠ y in nhds x, HasFDerivAt f (D y) y)
    (hD : ∀ᶠ y in nhds x, HasFDerivAt D (D₂ y) y)
    (hD₂ : ContDiffAt ℝ 0 D₂ x) : ContDiffAt ℝ 2 f x := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
  refine ⟨D, ⟨{y | HasFDerivAt f (D y) y}, hf, fun y hy ↦ hy⟩, ?_⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).2
  exact ⟨D₂, ⟨{y | HasFDerivAt D (D₂ y) y}, hD, fun y hy ↦ hy⟩, hD₂⟩

/-- Piecewise functions are continuous at a seam point when both branches are continuous and have
the same value there. -/
theorem continuousAt_ite_of_eq {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {p : E → Prop} [DecidablePred p] {f g : E → F} {x : E}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hfg : f x = g x) :
    ContinuousAt (fun y ↦ if p y then f y else g y) x := by
  by_cases hx : p x
  · have hg' : Tendsto g (nhds x) (nhds (f x)) := by rw [hfg]; exact hg
    simpa [ContinuousAt, hx] using hf.if' hg'
  · have hf' : Tendsto f (nhds x) (nhds (g x)) := by rw [← hfg]; exact hf
    simpa [ContinuousAt, hx] using hf'.if' hg

/-- A real-linear functional with zero tangential component has the same derivative after odd
reflection across the real axis. -/
lemma neg_comp_conjCLE_eq_self_of_apply_one_eq_zero (L : ℂ →L[ℝ] ℝ)
    (hL : L 1 = 0) :
    -(L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) = L := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.re • (1 : ℂ) + z.im • I := by simp
  have hzconj : Complex.conjCLE z =
      z.re • (1 : ℂ) + (-z.im) • I := by
    apply Complex.ext <;> simp
  have hLz : L z = z.im * L I := by
    calc
      L z = L (z.re • (1 : ℂ) + z.im • I) := congrArg L hz
      _ = z.re • L 1 + z.im • L I := by rw [map_add, map_smul, map_smul]
      _ = z.im * L I := by simp [hL]
  have hLconj : L (Complex.conjCLE z) = -z.im * L I := by
    calc
      L (Complex.conjCLE z) = L (z.re • (1 : ℂ) + (-z.im) • I) := congrArg L hzconj
      _ = z.re • L 1 + (-z.im) • L I := by rw [map_add, map_smul, map_smul]
      _ = -z.im * L I := by simp [hL]
  change -L (Complex.conjCLE z) = L z
  rw [hLconj, hLz]
  ring

/-- The lower odd-reflected branch has the same first derivative as the upper branch at a real-axis
point with zero tangential derivative. -/
theorem hasFDerivAt_lowerReflection_real {u : ℂ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u (x : ℂ))
    (htangent : fderiv ℝ u (x : ℂ) 1 = 0) :
    HasFDerivAt (-((u ∘ (Complex.conjCLE : ℂ → ℂ))))
      (fderiv ℝ u (x : ℂ)) (x : ℂ) := by
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ u (x : ℂ)
  have hL : -(L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) = L :=
    neg_comp_conjCLE_eq_self_of_apply_one_eq_zero L htangent
  have huConj : HasFDerivAt u L (Complex.conjCLE (x : ℂ)) := by
    simpa [L] using hu.hasFDerivAt
  have hneg := (huConj.comp (x : ℂ) Complex.conjCLE.hasFDerivAt).neg
  rw [hL] at hneg
  exact hneg

/-- Odd pullback preserves a real bilinear form whose pure tangential and pure normal components
vanish.  The mixed components need not vanish or be assumed symmetric. -/
lemma neg_bilinear_conjCLE_apply_eq_self
    (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (h11 : B 1 1 = 0) (hII : B I I = 0)
    (v w : ℂ) : -B (Complex.conjCLE v) (Complex.conjCLE w) = B v w := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp
  have hw : w = w.re • (1 : ℂ) + w.im • I := by simp
  have hvc : Complex.conjCLE v = v.re • (1 : ℂ) + (-v.im) • I := by
    apply Complex.ext <;> simp
  have hwc : Complex.conjCLE w = w.re • (1 : ℂ) + (-w.im) • I := by
    apply Complex.ext <;> simp
  rw [hvc, hwc, hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply]
  rw [h11, hII]
  simp
  ring

/-- A `C²` extension whose restriction to the open upper half-ball is harmonic has zero
Laplacian on the diameter.  The extension is used only to make the second derivatives continuous
up to the boundary; harmonicity at the boundary is derived by closure from upper-half points. -/
theorem laplacian_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hx : x ∈ Set.Ioo (-r) r) :
    ((Δ u) : ℂ → ℝ) (x : ℂ) = 0 := by
  let upper : Set ℂ := ball 0 r ∩ {z : ℂ | 0 < z.im}
  let seamUpper : Set ℂ := insert (x : ℂ) upper
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  have hlapCont : ContinuousOn ((Δ u) : ℂ → ℝ) (ball 0 r) := by
    intro z hz
    have huAt : ContDiffAt ℝ 2 u z := huC2.contDiffAt (isOpen_ball.mem_nhds hz)
    have hsecond : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
      (huAt.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
    have h11 : ContinuousAt (fun w ↦ fderiv ℝ (fderiv ℝ u) w 1 1) z :=
      (hsecond.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hII : ContinuousAt (fun w ↦ fderiv ℝ (fderiv ℝ u) w I I) z :=
      (hsecond.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hsum : ContinuousAt
        (fun w ↦ fderiv ℝ (fderiv ℝ u) w 1 1 +
          fderiv ℝ (fderiv ℝ u) w I I) z :=
      h11.add hII
    simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      hsum.continuousWithinAt
  have hxClosureHalf : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hxClosureUpper : (x : ℂ) ∈ closure upper := by
    exact isOpen_ball.inter_closure ⟨hxr, hxClosureHalf⟩
  have hUpperSubsetSeam : upper ⊆ seamUpper := subset_insert _ _
  have hSeamSubsetClosure : seamUpper ⊆ closure upper := by
    intro z hz
    rcases hz with rfl | hz
    · exact hxClosureUpper
    · exact subset_closure hz
  have hSeamSubsetBall : seamUpper ⊆ ball 0 r := by
    intro z hz
    rcases hz with rfl | hz
    · exact hxr
    · exact hz.1
  have hzeroUpper : Set.EqOn ((Δ u) : ℂ → ℝ) 0 upper := by
    intro z hz
    exact (huUpper z hz).2.eq_of_nhds
  have hzeroSeam := Set.EqOn.of_subset_closure hzeroUpper
    (hlapCont.mono hSeamSubsetBall) continuousOn_const hUpperSubsetSeam hSeamSubsetClosure
  exact hzeroSeam (mem_insert (x : ℂ) upper)

/-- Twice differentiating zero boundary trace gives a zero pure tangential second derivative. -/
theorem second_fderiv_apply_one_one_eq_zero_of_eq_zero_on_real_interval
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    fderiv ℝ (fderiv ℝ u) (x : ℂ) 1 1 = 0 := by
  have huDiff : DifferentiableOn ℝ u (ball 0 r) := huC2.differentiableOn (by norm_num)
  have hDuC1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 r) :=
    huC2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hDuDiff : DifferentiableOn ℝ (fderiv ℝ u) (ball 0 r) :=
    hDuC1.differentiableOn one_ne_zero
  let v : ℂ → ℝ := fun z ↦ fderiv ℝ u z 1
  have hvDiff : DifferentiableOn ℝ v (ball 0 r) := by
    intro z hz
    exact (hDuDiff z hz).clm_apply (differentiableWithinAt_const (c := (1 : ℂ)))
  have hvzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → v (y : ℂ) = 0 := by
    intro y hy
    exact FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval
      huDiff hzero y hy
  have hvx := FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval
    hvDiff hvzero x hx
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  have hDuAt : DifferentiableAt ℝ (fderiv ℝ u) (x : ℂ) :=
    (hDuDiff (x : ℂ) hxr).differentiableAt (isOpen_ball.mem_nhds hxr)
  have hformula := fderiv_clm_apply hDuAt
    (differentiableAt_const (c := (1 : ℂ)))
  have happly := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hformula
  change fderiv ℝ v (x : ℂ) 1 = 0 at hvx
  simpa [v, hvx] using happly.symm

/-- Harmonicity converts the preceding tangential identity into the corresponding pure normal
second-derivative identity. -/
theorem second_fderiv_apply_I_I_eq_zero_of_eq_zero_on_real_interval
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    fderiv ℝ (fderiv ℝ u) (x : ℂ) I I = 0 := by
  have hlap := laplacian_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper
    huC2 huUpper hx
  have h11 := second_fderiv_apply_one_one_eq_zero_of_eq_zero_on_real_interval huC2 hzero hx
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlap
  linarith

/-- The complete second derivative of the lower odd-reflected branch agrees with that of the upper
branch at every point of the zero-Dirichlet diameter. -/
theorem second_fderiv_lowerReflection_eq_of_eq_zero_on_real_interval
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    fderiv ℝ (fderiv ℝ (-((u ∘ (Complex.conjCLE : ℂ → ℂ))))) (x : ℂ) =
      fderiv ℝ (fderiv ℝ u) (x : ℂ) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) (x : ℂ)
  have h11 : B 1 1 = 0 :=
    second_fderiv_apply_one_one_eq_zero_of_eq_zero_on_real_interval huC2 hzero hx
  have hII : B I I = 0 :=
    second_fderiv_apply_I_I_eq_zero_of_eq_zero_on_real_interval huC2 huUpper hzero hx
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hcomp := Complex.conjCLE.iteratedFDerivWithin_comp_right
    u uniqueDiffOn_univ (Set.mem_univ (Complex.conjCLE (x : ℂ))) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
  have hcompApply := congrArg (fun M : ℂ [×2]→L[ℝ] ℝ ↦ M ![v, w]) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hcompApply
  change fderiv ℝ (fderiv ℝ (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))))
      (x : ℂ) v w = B v w
  calc
    fderiv ℝ (fderiv ℝ (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))))
        (x : ℂ) v w =
        iteratedFDeriv ℝ 2 (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))) (x : ℂ) ![v, w] := by
          symm
          exact iteratedFDeriv_two_apply _ _ _
    _ = -iteratedFDeriv ℝ 2 (u ∘ (Complex.conjCLE : ℂ → ℂ))
        (x : ℂ) ![v, w] := by rw [iteratedFDeriv_neg_apply]; rfl
    _ = -(iteratedFDeriv ℝ 2 u (Complex.conjCLE (x : ℂ))
        (fun i ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (![v, w] i))) :=
      congrArg Neg.neg hcompApply
    _ = -B (Complex.conjCLE v) (Complex.conjCLE w) := by
      simp [iteratedFDeriv_two_apply, B]
    _ = B v w := neg_bilinear_conjCLE_apply_eq_self B h11 hII v w

/-- Odd reflection of a real-valued function across the real axis. -/
noncomputable def oddReflection (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then u z else -u (Complex.conjCLE z)

@[simp] lemma oddReflection_of_im_nonneg {u : ℂ → ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    oddReflection u z = u z := by simp [oddReflection, hz]

@[simp] lemma oddReflection_of_im_neg {u : ℂ → ℝ} {z : ℂ} (hz : z.im < 0) :
    oddReflection u z = -u (Complex.conjCLE z) := by
  simp [oddReflection, not_le_of_gt hz]

@[simp] lemma oddReflection_real (u : ℂ → ℝ) (x : ℝ) :
    oddReflection u (x : ℂ) = u x := by simp [oddReflection]

theorem laplacian_comp_conjCLE (u : ℂ → ℝ) (z : ℂ) :
    ((Δ (u ∘ (Complex.conjCLE : ℂ → ℂ))) : ℂ → ℝ) z =
      ((Δ u) : ℂ → ℝ) (Complex.conjCLE z) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  have hiter := Complex.conjCLE.iteratedFDerivWithin_comp_right
    u uniqueDiffOn_univ (Set.mem_univ (Complex.conjCLE z)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hiter
  rw [hiter]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hOne : (fun i : Fin 2 ↦
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (![1, 1] i)) = ![1, 1] := by
    funext i
    fin_cases i <;> simp
  have hI : (fun i : Fin 2 ↦
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (![I, I] i)) = -![I, I] := by
    funext i
    fin_cases i <;> simp
  rw [hOne, hI]
  simp [iteratedFDeriv_two_apply]

theorem harmonicAt_comp_conjCLE {u : ℂ → ℝ} {z : ℂ}
    (hu : HarmonicAt u (Complex.conjCLE z)) :
    HarmonicAt (u ∘ (Complex.conjCLE : ℂ → ℂ)) z := by
  constructor
  · exact hu.1.comp z Complex.conjCLE.contDiff.contDiffAt
  · have hnear : ∀ᶠ w in nhds z, HarmonicAt u (Complex.conjCLE w) := by
      exact (Complex.conjCLE.continuous.tendsto z).eventually hu.eventually
    filter_upwards [hnear] with w hw
    rw [laplacian_comp_conjCLE]
    exact hw.2.eq_of_nhds

/-- On the open upper half-plane the odd reflection is the original harmonic branch. -/
theorem harmonicAt_oddReflection_of_im_pos {u : ℂ → ℝ} {z : ℂ}
    (hz : 0 < z.im) (hu : HarmonicAt u z) : HarmonicAt (oddReflection u) z := by
  have him : {w : ℂ | 0 < w.im} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have heq : oddReflection u =ᶠ[nhds z] u := by
    filter_upwards [him] with w hw
    exact oddReflection_of_im_nonneg hw.le
  exact (harmonicAt_congr_nhds heq).2 hu

/-- On the open lower half-plane the odd reflection is the negative conjugate pullback, hence is
harmonic whenever the reflected upper branch is harmonic. -/
theorem harmonicAt_oddReflection_of_im_neg {u : ℂ → ℝ} {z : ℂ}
    (hz : z.im < 0) (hu : HarmonicAt u (Complex.conjCLE z)) :
    HarmonicAt (oddReflection u) z := by
  have him : {w : ℂ | w.im < 0} ∈ nhds z :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz
  have heq : oddReflection u =ᶠ[nhds z]
      ((-u) ∘ (Complex.conjCLE : ℂ → ℂ)) := by
    filter_upwards [him] with w hw
    simpa only [Function.comp_apply, Pi.neg_apply] using oddReflection_of_im_neg hw
  apply (harmonicAt_congr_nhds heq).2
  exact (harmonicAt_comp_conjCLE (u := u) (z := z) hu).neg

/-- Odd reflection is continuous at the seam once the original function is continuous there and
has zero Dirichlet value. -/
theorem continuousAt_oddReflection_real {u : ℂ → ℝ} {x : ℝ}
    (hu : ContinuousAt u (x : ℂ)) (hzero : u (x : ℂ) = 0) :
    ContinuousAt (oddReflection u) (x : ℂ) := by
  have huConj : ContinuousAt u (Complex.conjCLE (x : ℂ)) := by simpa using hu
  have hupper : Tendsto u (nhds (x : ℂ)) (nhds 0) := by
    rw [← hzero]
    exact hu
  have hlower : Tendsto (fun z : ℂ ↦ -u (Complex.conjCLE z))
      (nhds (x : ℂ)) (nhds 0) := by
    change Tendsto ((-u) ∘ (Complex.conjCLE : ℂ → ℂ))
      (nhds (x : ℂ)) (nhds 0)
    have hcomp := huConj.comp Complex.conjCLE.continuous.continuousAt
    have hcompneg : ContinuousAt ((-u) ∘ (Complex.conjCLE : ℂ → ℂ)) (x : ℂ) :=
      hcomp.neg
    have hvalue : ((-u) ∘ (Complex.conjCLE : ℂ → ℂ)) (x : ℂ) = 0 := by
      simp [hzero]
    rw [ContinuousAt, hvalue] at hcompneg
    exact hcompneg
  rw [ContinuousAt, oddReflection_real, hzero]
  change Tendsto (fun z : ℂ ↦ if 0 ≤ z.im then u z else -u (Complex.conjCLE z))
    (nhds (x : ℂ)) (nhds 0)
  exact hupper.if' hlower

/-- First-order seam matching for odd reflection.  Zero tangential derivative is exactly the
condition which makes the reflected lower derivative agree with the upper derivative. -/
theorem hasFDerivAt_oddReflection_real {u : ℂ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u (x : ℂ)) (hzero : u (x : ℂ) = 0)
    (htangent : fderiv ℝ u (x : ℂ) 1 = 0) :
    HasFDerivAt (oddReflection u) (fderiv ℝ u (x : ℂ)) (x : ℂ) := by
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ u (x : ℂ)
  have hL : -(L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) = L :=
    neg_comp_conjCLE_eq_self_of_apply_one_eq_zero L htangent
  have huConj : HasFDerivAt u L (Complex.conjCLE (x : ℂ)) := by
    simpa [L] using hu.hasFDerivAt
  have hlower : HasFDerivAt
      (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))) L (x : ℂ) := by
    have hcomp := huConj.comp (x : ℂ) Complex.conjCLE.hasFDerivAt
    have hneg := hcomp.neg
    rw [hL] at hneg
    exact hneg
  have hvalue : u (x : ℂ) =
      (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))) (x : ℂ) := by
    simp [hzero]
  change HasFDerivAt
    (fun z : ℂ ↦ if 0 ≤ z.im then u z
      else (-((u ∘ (Complex.conjCLE : ℂ → ℂ)))) z) L (x : ℂ)
  exact hasFDerivAt_ite_of_eq hu.hasFDerivAt hlower hvalue

/-- Consequently, the normal derivative of the odd reflection at the seam is the original normal
derivative.  This is the Cauchy-data bridge needed by `FlatBoundaryCauchy`; only the remaining
second-order gluing is not supplied here. -/
theorem fderiv_oddReflection_real_apply_I {u : ℂ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u (x : ℂ)) (hzero : u (x : ℂ) = 0)
    (htangent : fderiv ℝ u (x : ℂ) 1 = 0) :
    fderiv ℝ (oddReflection u) (x : ℂ) I = fderiv ℝ u (x : ℂ) I := by
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L I)
    (hasFDerivAt_oddReflection_real hu hzero htangent).fderiv

/-- Interval-valued zero Dirichlet data supply the tangential derivative premise in the preceding
seam theorem. -/
theorem hasFDerivAt_oddReflection_real_of_eq_zero_on_real_interval
    {u : ℂ → ℝ} {r x : ℝ} (hu : DifferentiableOn ℝ u (ball 0 r))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    HasFDerivAt (oddReflection u) (fderiv ℝ u (x : ℂ)) (x : ℂ) := by
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  exact hasFDerivAt_oddReflection_real
    (hu.differentiableAt (isOpen_ball.mem_nhds hxr)) (hzero x hx)
    (FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval hu hzero x hx)

/-- Full second-order seam gluing for odd reflection.  A `C²` extension supplies boundary
regularity; upper-half harmonicity, continued to the seam, matches the pure normal second
derivative. -/
theorem contDiffAt_two_oddReflection_real_of_contDiffOn_two_of_harmonicOn_upper
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) : ContDiffAt ℝ 2 (oddReflection u) (x : ℂ) := by
  let lower : ℂ → ℝ := -((u ∘ (Complex.conjCLE : ℂ → ℂ)))
  let D : ℂ → ℂ →L[ℝ] ℝ := fun z ↦
    if 0 ≤ z.im then fderiv ℝ u z else fderiv ℝ lower z
  let D₂ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z ↦
    if 0 ≤ z.im then fderiv ℝ (fderiv ℝ u) z else fderiv ℝ (fderiv ℝ lower) z
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  have huDiff : DifferentiableOn ℝ u (ball 0 r) :=
    huC2.differentiableOn (by norm_num)
  apply contDiffAt_two_of_eventually_hasFDerivAt (D := D) (D₂ := D₂)
  · filter_upwards [isOpen_ball.mem_nhds hxr] with z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hzConj : Complex.conjCLE z ∈ ball 0 r := by
        simpa [mem_ball, dist_zero_right] using hz
      have hlowerH : HarmonicAt lower z := by
        dsimp [lower]
        have hupper := huUpper (Complex.conjCLE z)
          ⟨hzConj, by simpa using (neg_pos.mpr him)⟩
        exact (harmonicAt_comp_conjCLE hupper).neg
      have hlocal : {w : ℂ | w.im < 0} ∈ nhds z :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds him
      have heq : oddReflection u =ᶠ[nhds z] lower := by
        filter_upwards [hlocal] with w hw
        simpa [lower, Function.comp_def] using oddReflection_of_im_neg (u := u) hw
      have hbranch :=
        (hlowerH.1.differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq heq
      simpa [D, not_le_of_gt him] using hbranch
    · have hzReal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hzRe : z.re ∈ Set.Ioo (-r) r := by
        have habs : |z.re| < r := by
          calc
            |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
            _ < r := by simpa [mem_ball, dist_zero_right] using hz
        exact abs_lt.mp habs
      rw [hzReal]
      simpa [D] using
        hasFDerivAt_oddReflection_real_of_eq_zero_on_real_interval huDiff hzero hzRe
    · have hlocal : {w : ℂ | 0 < w.im} ∈ nhds z :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
      have heq : oddReflection u =ᶠ[nhds z] u := by
        filter_upwards [hlocal] with w hw
        exact oddReflection_of_im_nonneg hw.le
      have hbranch := ((huC2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
          two_ne_zero).hasFDerivAt
        |>.congr_of_eventuallyEq heq
      simpa [D, him.le] using hbranch
  · filter_upwards [isOpen_ball.mem_nhds hxr] with z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hzConj : Complex.conjCLE z ∈ ball 0 r := by
        simpa [mem_ball, dist_zero_right] using hz
      have hlowerH : HarmonicAt lower z := by
        dsimp [lower]
        have hupper := huUpper (Complex.conjCLE z)
          ⟨hzConj, by simpa using (neg_pos.mpr him)⟩
        exact (harmonicAt_comp_conjCLE hupper).neg
      have hlocal : {w : ℂ | w.im < 0} ∈ nhds z :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds him
      have heq : D =ᶠ[nhds z] (fderiv ℝ lower) := by
        filter_upwards [hlocal] with w hw
        simp [D, not_le_of_gt hw]
      have hbranch :=
        ((hlowerH.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
          |>.congr_of_eventuallyEq heq
      simpa [D₂, not_le_of_gt him] using hbranch
    · have hzReal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hzRe : z.re ∈ Set.Ioo (-r) r := by
        have habs : |z.re| < r := by
          calc
            |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
            _ < r := by simpa [mem_ball, dist_zero_right] using hz
        exact abs_lt.mp habs
      have hzPoint : (z.re : ℂ) ∈ ball 0 r := by simpa [← hzReal] using hz
      have huDeriv : DifferentiableAt ℝ (fderiv ℝ u) (z.re : ℂ) :=
        ((huC2.contDiffAt (isOpen_ball.mem_nhds hzPoint)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      have hlowerC2 : ContDiffAt ℝ 2 lower (z.re : ℂ) := by
        dsimp [lower]
        have huRealC2 : ContDiffAt ℝ 2 u (Complex.conjCLE (z.re : ℂ)) := by
          simpa using huC2.contDiffAt (isOpen_ball.mem_nhds hzPoint)
        exact (huRealC2.comp
          (z.re : ℂ) Complex.conjCLE.contDiff.contDiffAt).neg
      have hlowerDeriv : DifferentiableAt ℝ (fderiv ℝ lower) (z.re : ℂ) :=
        (hlowerC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have htangent := FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval
        huDiff hzero z.re hzRe
      have hfirst : fderiv ℝ lower (z.re : ℂ) = fderiv ℝ u (z.re : ℂ) := by
        simpa [lower] using (hasFDerivAt_lowerReflection_real
          (huDiff.differentiableAt (isOpen_ball.mem_nhds hzPoint)) htangent).fderiv
      have hsecond : fderiv ℝ (fderiv ℝ lower) (z.re : ℂ) =
          fderiv ℝ (fderiv ℝ u) (z.re : ℂ) := by
        simpa [lower] using
          second_fderiv_lowerReflection_eq_of_eq_zero_on_real_interval
            huC2 huUpper hzero hzRe
      rw [hzReal]
      have hglue := hasFDerivAt_ite_of_eq
        (p := fun w : ℂ ↦ 0 ≤ w.im) huDeriv.hasFDerivAt
        (hlowerDeriv.hasFDerivAt.congr_fderiv hsecond) hfirst.symm
      simpa [D, D₂] using hglue
    · have hlocal : {w : ℂ | 0 < w.im} ∈ nhds z :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
      have heq : D =ᶠ[nhds z] (fderiv ℝ u) := by
        filter_upwards [hlocal] with w hw
        simp [D, hw.le]
      have hbranch :=
        (((huC2.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
          |>.congr_of_eventuallyEq heq
      simpa [D₂, him.le] using hbranch
  · apply contDiffAt_zero.2
    refine ⟨ball 0 r, isOpen_ball.mem_nhds hxr, ?_⟩
    intro z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hzConj : Complex.conjCLE z ∈ ball 0 r := by
        simpa [mem_ball, dist_zero_right] using hz
      have hlowerC2 : ContDiffAt ℝ 2 lower z := by
        dsimp [lower]
        exact ((huC2.contDiffAt (isOpen_ball.mem_nhds hzConj)).comp
          z Complex.conjCLE.contDiff.contDiffAt).neg
      have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ lower)) z :=
        (hlowerC2.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hlocal : {w : ℂ | w.im < 0} ∈ nhds z :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds him
      have heq : D₂ =ᶠ[nhds z] (fderiv ℝ (fderiv ℝ lower)) := by
        filter_upwards [hlocal] with w hw
        simp [D₂, not_le_of_gt hw]
      exact ((continuousAt_congr heq).2 hcont).continuousWithinAt

    · have hzReal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hzRe : z.re ∈ Set.Ioo (-r) r := by
        have habs : |z.re| < r := by
          calc
            |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
            _ < r := by simpa [mem_ball, dist_zero_right] using hz
        exact abs_lt.mp habs
      have hzPoint : (z.re : ℂ) ∈ ball 0 r := by simpa [← hzReal] using hz
      have huSecondCont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) (z.re : ℂ) :=
        ((huC2.contDiffAt (isOpen_ball.mem_nhds hzPoint)).fderiv_right
          (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hlowerC2 : ContDiffAt ℝ 2 lower (z.re : ℂ) := by
        dsimp [lower]
        have huRealC2 : ContDiffAt ℝ 2 u (Complex.conjCLE (z.re : ℂ)) := by
          simpa using huC2.contDiffAt (isOpen_ball.mem_nhds hzPoint)
        exact (huRealC2.comp
          (z.re : ℂ) Complex.conjCLE.contDiff.contDiffAt).neg
      have hlowerSecondCont : ContinuousAt (fderiv ℝ (fderiv ℝ lower)) (z.re : ℂ) :=
        (hlowerC2.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hsecond : fderiv ℝ (fderiv ℝ lower) (z.re : ℂ) =
          fderiv ℝ (fderiv ℝ u) (z.re : ℂ) := by
        simpa [lower] using
          second_fderiv_lowerReflection_eq_of_eq_zero_on_real_interval
            huC2 huUpper hzero hzRe
      rw [hzReal]
      exact (continuousAt_ite_of_eq (p := fun w : ℂ ↦ 0 ≤ w.im)
        huSecondCont hlowerSecondCont hsecond.symm).continuousWithinAt
    · have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
        ((huC2.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hlocal : {w : ℂ | 0 < w.im} ∈ nhds z :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
      have heq : D₂ =ᶠ[nhds z] (fderiv ℝ (fderiv ℝ u)) := by
        filter_upwards [hlocal] with w hw
        simp [D₂, hw.le]
      exact ((continuousAt_congr heq).2 hcont).continuousWithinAt

/-- The second derivative of the fully glued odd reflection is the upper second derivative on the
diameter.  This exposes the jet equality implicit in the preceding `ContDiffAt` construction. -/
theorem second_fderiv_oddReflection_real_eq_of_contDiffOn_two_of_harmonicOn_upper
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    fderiv ℝ (fderiv ℝ (oddReflection u)) (x : ℂ) =
      fderiv ℝ (fderiv ℝ u) (x : ℂ) := by
  let lower : ℂ → ℝ := -((u ∘ (Complex.conjCLE : ℂ → ℂ)))
  let D : ℂ → ℂ →L[ℝ] ℝ := fun z ↦
    if 0 ≤ z.im then fderiv ℝ u z else fderiv ℝ lower z
  have hxr : (x : ℂ) ∈ ball 0 r := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hx
  have huDiff : DifferentiableOn ℝ u (ball 0 r) :=
    huC2.differentiableOn (by norm_num)
  have hfield : fderiv ℝ (oddReflection u) =ᶠ[nhds (x : ℂ)] D := by
    filter_upwards [isOpen_ball.mem_nhds hxr] with z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · have hzConj : Complex.conjCLE z ∈ ball 0 r := by
        simpa [mem_ball, dist_zero_right] using hz
      have hlowerC2 : ContDiffAt ℝ 2 lower z := by
        dsimp [lower]
        exact ((huC2.contDiffAt (isOpen_ball.mem_nhds hzConj)).comp
          z Complex.conjCLE.contDiff.contDiffAt).neg
      have hlocal : {w : ℂ | w.im < 0} ∈ nhds z :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds him
      have heq : oddReflection u =ᶠ[nhds z] lower := by
        filter_upwards [hlocal] with w hw
        simpa [lower, Function.comp_def] using oddReflection_of_im_neg (u := u) hw
      have hderiv :=
        ((hlowerC2.differentiableAt two_ne_zero).hasFDerivAt.congr_of_eventuallyEq heq).fderiv
      simpa [D, not_le_of_gt him] using hderiv
    · have hzReal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hzRe : z.re ∈ Set.Ioo (-r) r := by
        have habs : |z.re| < r := calc
          |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          _ < r := by simpa [mem_ball, dist_zero_right] using hz
        exact abs_lt.mp habs
      rw [hzReal]
      simpa [D] using
        (hasFDerivAt_oddReflection_real_of_eq_zero_on_real_interval huDiff hzero hzRe).fderiv
    · have hlocal : {w : ℂ | 0 < w.im} ∈ nhds z :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
      have heq : oddReflection u =ᶠ[nhds z] u := by
        filter_upwards [hlocal] with w hw
        exact oddReflection_of_im_nonneg hw.le
      have hderiv :=
        (((huC2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
          two_ne_zero).hasFDerivAt.congr_of_eventuallyEq heq).fderiv
      simpa [D, him.le] using hderiv
  have huAt : DifferentiableAt ℝ u (x : ℂ) :=
    huDiff.differentiableAt (isOpen_ball.mem_nhds hxr)
  have huDeriv : DifferentiableAt ℝ (fderiv ℝ u) (x : ℂ) :=
    ((huC2.contDiffAt (isOpen_ball.mem_nhds hxr)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlowerC2 : ContDiffAt ℝ 2 lower (x : ℂ) := by
    dsimp [lower]
    have huRealC2 : ContDiffAt ℝ 2 u (Complex.conjCLE (x : ℂ)) := by
      simpa using huC2.contDiffAt (isOpen_ball.mem_nhds hxr)
    exact (huRealC2.comp (x : ℂ) Complex.conjCLE.contDiff.contDiffAt).neg
  have hlowerDeriv : DifferentiableAt ℝ (fderiv ℝ lower) (x : ℂ) :=
    (hlowerC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htangent := FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval
    huDiff hzero x hx
  have hfirst : fderiv ℝ lower (x : ℂ) = fderiv ℝ u (x : ℂ) := by
    simpa [lower] using (hasFDerivAt_lowerReflection_real huAt htangent).fderiv
  have hsecond : fderiv ℝ (fderiv ℝ lower) (x : ℂ) =
      fderiv ℝ (fderiv ℝ u) (x : ℂ) := by
    simpa [lower] using
      second_fderiv_lowerReflection_eq_of_eq_zero_on_real_interval
        huC2 huUpper hzero hx
  have hD : HasFDerivAt D (fderiv ℝ (fderiv ℝ u) (x : ℂ)) (x : ℂ) := by
    have hglue := hasFDerivAt_ite_of_eq
      (p := fun w : ℂ ↦ 0 ≤ w.im) huDeriv.hasFDerivAt
      (hlowerDeriv.hasFDerivAt.congr_fderiv hsecond) hfirst.symm
    simpa [D] using hglue
  exact (hD.congr_of_eventuallyEq hfield).fderiv

/-- The glued odd reflection has zero Laplacian on the diameter. -/
theorem laplacian_oddReflection_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper
    {u : ℂ → ℝ} {r x : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0)
    (hx : x ∈ Set.Ioo (-r) r) :
    ((Δ (oddReflection u)) : ℂ → ℝ) (x : ℂ) = 0 := by
  have hsecond :=
    second_fderiv_oddReflection_real_eq_of_contDiffOn_two_of_harmonicOn_upper
      huC2 huUpper hzero hx
  have hlap := laplacian_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper
    huC2 huUpper hx
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlap ⊢
  rw [hsecond]
  exact hlap

/-- Odd reflection across a zero-Dirichlet diameter turns a function harmonic on the open upper
half-ball into a harmonic function on the full disk.  The `C²` extension is only a
boundary-regularity/extension bridge: no harmonic extension across the diameter is assumed. -/
theorem harmonicOnNhd_oddReflection_ball
    {u : ℂ → ℝ} {r : ℝ} (huC2 : ContDiffOn ℝ 2 u (ball 0 r))
    (huUpper : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ y : ℝ, y ∈ Set.Ioo (-r) r → u (y : ℂ) = 0) :
    HarmonicOnNhd (oddReflection u) (ball 0 r) := by
  intro z hz
  rcases lt_trichotomy z.im 0 with him | him | him
  · have hzConj : Complex.conjCLE z ∈ ball 0 r := by
      simpa [mem_ball, dist_zero_right] using hz
    apply harmonicAt_oddReflection_of_im_neg him
    apply huUpper (Complex.conjCLE z)
    exact ⟨hzConj, by simpa using (neg_pos.mpr him)⟩
  · have hzReal : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hzRe : z.re ∈ Set.Ioo (-r) r := by
      have habs : |z.re| < r := calc
        |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ < r := by simpa [mem_ball, dist_zero_right] using hz
      exact abs_lt.mp habs
    have hzRealPoint : (z.re : ℂ) ∈ ball 0 r := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hzRe
    rw [hzReal]
    constructor
    · exact
        contDiffAt_two_oddReflection_real_of_contDiffOn_two_of_harmonicOn_upper
          huC2 huUpper hzero hzRe
    · filter_upwards [isOpen_ball.mem_nhds hzRealPoint] with w hw
      rcases lt_trichotomy w.im 0 with hwim | hwim | hwim
      · have hwConj : Complex.conjCLE w ∈ ball 0 r := by
          simpa [mem_ball, dist_zero_right] using hw
        apply (harmonicAt_oddReflection_of_im_neg hwim ?_).2.eq_of_nhds
        apply huUpper (Complex.conjCLE w)
        exact ⟨hwConj, by simpa using (neg_pos.mpr hwim)⟩
      · have hwReal : w = (w.re : ℂ) := by
          apply Complex.ext <;> simp [hwim]
        have hwRe : w.re ∈ Set.Ioo (-r) r := by
          have habs : |w.re| < r := calc
            |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
            _ < r := by simpa [mem_ball, dist_zero_right] using hw
          exact abs_lt.mp habs
        rw [hwReal]
        exact
          laplacian_oddReflection_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper
            huC2 huUpper hzero hwRe
      · exact (harmonicAt_oddReflection_of_im_pos hwim
          (huUpper w ⟨hw, hwim⟩)).2.eq_of_nhds
  · exact harmonicAt_oddReflection_of_im_pos him (huUpper z ⟨hz, him⟩)

/-- Direct flat boundary Cauchy uniqueness on an upper half-ball.  The input function is only
assumed harmonic on the open upper half of the larger ball; its `C²` extension to that ball is
boundary regularity data, not a harmonic extension.  Zero Dirichlet and upward-normal data on the
diameter produce a harmonic odd reflection, to which interior Cauchy uniqueness applies.

Here `I` is the upward unit vector, pointing into the upper half-plane.  The outward unit normal of
the upper half-ball along its diameter is `-I`; the following corollary records that convention
directly. -/
theorem eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_cauchy
    {u : ℂ → ℝ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (huC2 : ContDiffOn ℝ 2 u (ball 0 R))
    (huUpper : HarmonicOnNhd u (ball 0 R ∩ {z : ℂ | 0 < z.im}))
    (hdir : ∀ x : ℝ, x ∈ Set.Ioo (-r) r → u (x : ℂ) = 0)
    (hupward : ∀ x : ℝ, x ∈ Set.Ioo (-r) r →
      fderiv ℝ u (x : ℂ) I = 0) :
    Set.EqOn u 0 (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) := by
  have hball : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have huC2r : ContDiffOn ℝ 2 u (ball 0 r) := huC2.mono hball
  have huUpperr : HarmonicOnNhd u (ball 0 r ∩ {z : ℂ | 0 < z.im}) := by
    intro z hz
    exact huUpper z ⟨hball hz.1, hz.2⟩
  have hoddHarmonic : HarmonicOnNhd (oddReflection u) (ball 0 r) :=
    harmonicOnNhd_oddReflection_ball huC2r huUpperr hdir
  have huDiffR : DifferentiableOn ℝ u (ball 0 r) :=
    huC2r.differentiableOn (by norm_num)
  have hhalfSub : Set.Ioo (-(r / 2)) (r / 2) ⊆ Set.Ioo (-r) r := by
    intro x hx
    rcases hx with ⟨hxL, hxR⟩
    constructor <;> linarith
  have hoddDir : ∀ x : ℝ, x ∈ Set.Ioo (-(r / 2)) (r / 2) →
      oddReflection u (x : ℂ) = 0 := by
    intro x hx
    simpa using hdir x (hhalfSub hx)
  have hoddNormal : ∀ x : ℝ, x ∈ Set.Ioo (-(r / 2)) (r / 2) →
      fderiv ℝ (oddReflection u) (x : ℂ) I = 0 := by
    intro x hx
    have hxr : x ∈ Set.Ioo (-r) r := hhalfSub hx
    have hxBall : (x : ℂ) ∈ ball 0 r := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] using hxr
    have huAt : DifferentiableAt ℝ u (x : ℂ) :=
      huDiffR.differentiableAt (isOpen_ball.mem_nhds hxBall)
    have htangent := FlatBoundaryCauchy.fderiv_one_eq_zero_of_eq_zero_on_real_interval
      huDiffR hdir x hxr
    rw [fderiv_oddReflection_real_apply_I huAt (hdir x hxr) htangent]
    exact hupward x hxr
  have hoddZero : Set.EqOn (oddReflection u) 0 (ball 0 r) :=
    FlatBoundaryCauchy.eqOn_zero_ball_of_harmonic_of_zero_cauchy_on_real_interval
      (half_pos hr) (half_lt_self hr) hoddHarmonic hoddDir hoddNormal
  intro z hz
  have hz0 := hoddZero hz.1
  simpa [oddReflection_of_im_nonneg hz.2] using hz0

/-- Paper-oriented sign convention for the preceding flat boundary-UCP consumer.  Along the
diameter of the upper half-ball the outward unit normal is `-I`; zero outward conormal data are
therefore equivalent, by linearity, to the zero upward-normal data used by the odd reflection. -/
theorem eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy
    {u : ℂ → ℝ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (huC2 : ContDiffOn ℝ 2 u (ball 0 R))
    (huUpper : HarmonicOnNhd u (ball 0 R ∩ {z : ℂ | 0 < z.im}))
    (hdir : ∀ x : ℝ, x ∈ Set.Ioo (-r) r → u (x : ℂ) = 0)
    (houtward : ∀ x : ℝ, x ∈ Set.Ioo (-r) r →
      fderiv ℝ u (x : ℂ) (-I) = 0) :
    Set.EqOn u 0 (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) := by
  apply eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_cauchy
    hr hrR huC2 huUpper hdir
  intro x hx
  have hout := houtward x hx
  simpa only [map_neg, neg_eq_zero] using hout

end SteklovLean.FlatOddReflection

section AxiomCheck

/-- info: 'SteklovLean.FlatOddReflection.hasFDerivAt_ite_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.hasFDerivAt_ite_of_eq

/-- info: 'SteklovLean.FlatOddReflection.laplacian_comp_conjCLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.laplacian_comp_conjCLE

/-- info: 'SteklovLean.FlatOddReflection.harmonicAt_comp_conjCLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.harmonicAt_comp_conjCLE

/-- info: 'SteklovLean.FlatOddReflection.harmonicAt_oddReflection_of_im_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.harmonicAt_oddReflection_of_im_neg

/-- info: 'SteklovLean.FlatOddReflection.hasFDerivAt_oddReflection_real_of_eq_zero_on_real_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.hasFDerivAt_oddReflection_real_of_eq_zero_on_real_interval

/-- info: 'SteklovLean.FlatOddReflection.laplacian_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.laplacian_real_eq_zero_of_contDiffOn_two_of_harmonicOn_upper

/-- info: 'SteklovLean.FlatOddReflection.contDiffAt_two_oddReflection_real_of_contDiffOn_two_of_harmonicOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.contDiffAt_two_oddReflection_real_of_contDiffOn_two_of_harmonicOn_upper

/-- info: 'SteklovLean.FlatOddReflection.harmonicOnNhd_oddReflection_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.harmonicOnNhd_oddReflection_ball

/-- info: 'SteklovLean.FlatOddReflection.eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_cauchy

/-- info: 'SteklovLean.FlatOddReflection.eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatOddReflection.eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy

end AxiomCheck
