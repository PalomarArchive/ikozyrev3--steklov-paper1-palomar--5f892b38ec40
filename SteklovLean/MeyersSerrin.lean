module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.WeakDeriv
public import SteklovLean.Mollify
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Meyers–Serrin on a vector space

`H = W`: a function with a weak derivative is approximated, in the Sobolev norm and not merely in
`L²`, by smooth functions.  The word "mollifier" does not occur anywhere in Mathlib, and neither
does this theorem; the three ingredients it needs were built here for the purpose:

* `SteklovLean.WeakDeriv` — the weak derivative, and that it commutes with convolution;
* `SteklovLean.Mollify` — convergence of mollifications in `L²`, together with the `p = 2`
  convolution bound it proves inline that makes the family uniformly bounded.  (`SteklovLean.Young`
  proves the sharper bound, at every exponent, and is stand-alone — see its docstring for why the
  two are not wired together.)

The one step that is neither of those is the identity `∂ᵥ(u ⋆ φ) = (∂ᵥu) ⋆ φ`: Mathlib
differentiates a convolution by differentiating the *smooth* factor, and `WeakDeriv` moves the
derivative across, so composing the two gives it — pointwise, with no almost-everywhere caveat,
because the left-hand side is a genuine Fréchet derivative of a smooth function.

## A trap this file fell into once, and the shape that avoids it

The approximation clauses are stated in `ℝ≥0∞`, as `eLpNorm … < ENNReal.ofReal ε`, and **not** as
`(eLpNorm …).toReal < ε`.  The second form is vacuous: `ENNReal.toReal ⊤ = 0`, so a candidate at
*infinite* `L²` distance passes it, and on any space of dimension `≥ 1` the whole conclusion then
follows from nothing — `w = id` satisfies it for arbitrary `u` and `g`.  An adversarial audit of
this package caught exactly that, and the repair was to state what the proof had established all
along and was throwing away at the last step.

The same idiom is safe wherever a `MemLp` hypothesis forces the norms finite — which is why it
survives in `SteklovLean.ClosableManifold` — but it is not safe in an existential conclusion.

## Scope

Everything is on a finite-dimensional real vector space with a translation-invariant measure.
Carrying it to the weighted space of `SteklovLean.SobolevW12` is a localisation, not a
generalisation — Young's inequality is false for a weighted measure — and the localisation is
`SteklovLean.ChartTransport`.  The manifold case additionally needs a partition of unity
subordinate to charts.

## Main results

* `fderiv_convolution_eq_weakDeriv` — `∂ᵥ(u ⋆ φ) = (∂ᵥu) ⋆ φ`, pointwise.
* `tendsto_eLpNorm_fderiv_bump_convolution` — the derivatives of a mollified family converge in
  `L²` to the weak derivative.
* `exists_smooth_approx_of_weakDeriv` — **Meyers–Serrin**: `u` and its weak derivative are
  approximated simultaneously, to any accuracy, by a `C^∞` function and its classical derivative.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Convolution ENNReal Topology ContDiff

noncomputable section

namespace SteklovLean.MeyersSerrin

open SteklovLean.WeakDeriv

/-! ## 0. Reconciling the two sides of the convolution

`SteklovLean.Mollify` mollifies with the bump on the **left**, `φ ⋆ u`; Mathlib's
`HasCompactSupport.contDiff_convolution_right` wants it on the **right**, `u ⋆ φ`.  For a scalar
kernel the two agree, because `lsmul ℝ ℝ` is symmetric. -/

/-- Multiplication of reals is a symmetric bilinear map. -/
theorem lsmul_real_flip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convolution of real-valued functions is commutative.**  `Mathlib`'s `convolution_flip`
plus `lsmul_real_flip`. -/
theorem convolution_comm_real (f h : E → ℝ) :
    h ⋆[lsmul ℝ ℝ, μ] f = f ⋆[lsmul ℝ ℝ, μ] h := by
  have H := convolution_flip (L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (μ := μ) (f := f) (g := h)
  rwa [lsmul_real_flip] at H


/-! ## 1. The derivative of a mollification -/

/-- **The derivative of a mollification is the mollification of the weak derivative.**
Pointwise, no almost-everywhere caveat: the left-hand side is a genuine Fréchet derivative of the
smooth function `u ⋆ φ`. -/
theorem fderiv_convolution_eq_weakDeriv
    {u g : E → ℝ} (hu : LocallyIntegrable u μ) {v : E}
    (hw : HasWeakLineDerivAt μ u g v)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (x : E) :
    fderiv ℝ (convolution u φ (lsmul ℝ ℝ) μ) x v = convolution g φ (lsmul ℝ ℝ) μ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  -- (a) Mathlib differentiates the smooth factor
  have hd := hφc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hφ1 x
  rw [hd.fderiv]
  -- (b) evaluate the `precompR` convolution at `v`: the evaluation moves inside the integral
  rw [convolution_precompR_apply (L := lsmul ℝ ℝ) hu (hφc.fderiv ℝ)
    (hφ1.continuous_fderiv one_ne_zero) x v]
  -- (c)+(d) move `∂ᵥ` from the test function to `u`
  exact congrFun (convolution_weakDeriv_eq hw hφ hφc) x

/-- the same, as an equality of functions -/
theorem fderiv_convolution_eq_weakDeriv'
    {u g : E → ℝ} (hu : LocallyIntegrable u μ) {v : E}
    (hw : HasWeakLineDerivAt μ u g v)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (fun x ↦ fderiv ℝ (convolution u φ (lsmul ℝ ℝ) μ) x v) = convolution g φ (lsmul ℝ ℝ) μ :=
  funext fun x ↦ fderiv_convolution_eq_weakDeriv hu hw hφ hφc x

/-- **The derivatives of a mollified family converge in `L²` to the weak derivative.**  This is the
statement Meyers–Serrin needs: the mollifications `ψ_i ⋆ u` are smooth, and their `v`-derivatives
converge to `∂ᵥ u` in `L²`, not merely almost everywhere. -/
theorem tendsto_eLpNorm_fderiv_bump_convolution
    {ι : Type*} {ψ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hψ : Tendsto (fun i ↦ (ψ i).rOut) l (𝓝 0))
    {u g : E → ℝ} (hu : LocallyIntegrable u μ) {v : E}
    (hw : HasWeakLineDerivAt μ u g v) (hg : MemLp g 2 μ) :
    Tendsto (fun i ↦ eLpNorm
        ((fun x ↦ fderiv ℝ (convolution u ((ψ i).normed μ) (lsmul ℝ ℝ) μ) x v) - g) 2 μ)
      l (𝓝 0) := by
  have key : ∀ i, (fun x ↦ fderiv ℝ (convolution u ((ψ i).normed μ) (lsmul ℝ ℝ) μ) x v)
      = convolution ((ψ i).normed μ) g (lsmul ℝ ℝ) μ := by
    intro i
    rw [fderiv_convolution_eq_weakDeriv' hu hw (ψ i).contDiff_normed
      (ψ i).hasCompactSupport_normed]
    exact convolution_comm_real _ _
  simp only [key]
  exact Mollify.tendsto_eLpNorm_bump_convolution_sub hψ hg


/-! ## 2. The assembly -/

/-- **Meyers–Serrin, assembled, with the derivative identity as a hypothesis.**

If `u ∈ L²`, `g ∈ L²`, and mollification of `u` differentiates to mollification of `g`
(hypothesis `hderiv`, proved separately), then `u` is approximated in `L²` by a `C^∞` function
whose `v`-derivative approximates `g` in `L²`, to any prescribed accuracy. -/
theorem exists_smooth_approx
    {u g : E → ℝ} {v : E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hderiv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x v) =ᵐ[μ] (g ⋆[lsmul ℝ ℝ, μ] φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x => fderiv ℝ w x v) - g) 2 μ < ENNReal.ofReal ε := by
  -- a sequence of bumps whose outer radii shrink to `0`
  obtain ⟨β, hβr⟩ : ∃ β : ℕ → ContDiffBump (0 : E), ∀ n, (β n).rOut = 1 / ((n : ℝ) + 1) :=
    ⟨fun n => Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩, fun _ => rfl⟩
  have hrout : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) := by
    simp only [hβr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- both mollified errors tend to `0` in `L²`
  have h1 := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hu
  have h2 := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hg
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have e1 := h1.eventually (Iio_mem_nhds hεpos)
  have e2 := h2.eventually (Iio_mem_nhds hεpos)
  -- one index at which BOTH are small (`atTop` on `ℕ` is `NeBot`)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  set φ : E → ℝ := (β n).normed μ with hφdef
  have hφsmooth : ContDiff ℝ ∞ φ := (β n).contDiff_normed
  have hφcs : HasCompactSupport φ := (β n).hasCompactSupport_normed
  refine ⟨u ⋆[lsmul ℝ ℝ, μ] φ, ?_, ?_, ?_⟩
  · -- smoothness: differentiate the smooth compactly supported factor
    exact hφcs.contDiff_convolution_right (lsmul ℝ ℝ) (hu.locallyIntegrable (by norm_num)) hφsmooth
  · -- first error: `Mollify` applied to `u`, read through commutativity
    rw [← convolution_comm_real (μ := μ) u φ]
    exact hn1
  · -- second error: `hderiv`, then `Mollify` applied to `g`
    have hcongr : eLpNorm ((fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x v) - g) 2 μ
        = eLpNorm ((g ⋆[lsmul ℝ ℝ, μ] φ) - g) 2 μ :=
      eLpNorm_congr_ae ((hderiv φ hφsmooth hφcs).sub (EventuallyEq.refl _ g))
    rw [hcongr, ← convolution_comm_real (μ := μ) g φ]
    exact hn2


/-! ## 3. Keeping the mollification inside an open set

The classical Meyers–Serrin theorem is about an arbitrary open `Ω`, and mollification does not
respect `Ω` — a mollified function spreads.  It spreads by at most the radius of the bump, so for a
function with compact support inside `Ω` a small enough radius keeps it there.  This is the local
step a partition of unity is built on, and the step a chart of a manifold needs. -/

set_option linter.unusedSectionVars false in
/-- the support of a mollification spreads by at most the outer radius of the bump -/
theorem tsupport_convolution_bump_subset {u : E → ℝ} (ψ : ContDiffBump (0 : E)) :
    tsupport (u ⋆[lsmul ℝ ℝ, μ] ψ.normed μ) ⊆ Metric.cthickening ψ.rOut (tsupport u) := by
  refine closure_minimal ?_ Metric.isClosed_cthickening
  refine (support_convolution_subset _).trans ?_
  rw [ψ.support_normed_eq]
  rintro y ⟨a, ha, b, hb, rfl⟩
  have hb' : ‖b‖ < ψ.rOut := by
    simpa [Metric.mem_ball, dist_zero_right] using hb
  refine Metric.mem_cthickening_of_dist_le (a + b) a ψ.rOut (tsupport u)
    (subset_tsupport _ ha) ?_
  rw [dist_eq_norm]
  simpa using hb'.le

/-- **Meyers–Serrin, localised.**  A compactly supported function inside an open `Ω` is
approximated in the Sobolev norm by a smooth function *still supported inside `Ω`*. -/
theorem exists_smooth_approx_supported {Ω : Set E} (hΩ : IsOpen Ω) {u g : E → ℝ} {v : E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hderiv : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x v) =ᵐ[μ] (g ⋆[lsmul ℝ ℝ, μ] φ))
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x => fderiv ℝ w x v) - g) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := hcs.exists_cthickening_subset_open hΩ hsub
  obtain ⟨β, hβr⟩ : ∃ β : ℕ → ContDiffBump (0 : E), ∀ n, (β n).rOut = 1 / ((n : ℝ) + 1) :=
    ⟨fun n => Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩, fun _ => rfl⟩
  have hrout : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) := by
    simp only [hβr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hu
  have h2 := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hg
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have e1 := h1.eventually (Iio_mem_nhds hεpos)
  have e2 := h2.eventually (Iio_mem_nhds hεpos)
  -- the third condition: the bump is small enough not to leave `Ω`
  have e3 := hrout.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
  set φ : E → ℝ := (β n).normed μ with hφdef
  have hφsmooth : ContDiff ℝ ∞ φ := (β n).contDiff_normed
  have hφcs : HasCompactSupport φ := (β n).hasCompactSupport_normed
  refine ⟨u ⋆[lsmul ℝ ℝ, μ] φ,
    hφcs.contDiff_convolution_right (lsmul ℝ ℝ) (hu.locallyIntegrable (by norm_num)) hφsmooth,
    HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ) hcs hφcs, ?_, ?_, ?_⟩
  · -- the support has not left `Ω`
    refine (tsupport_convolution_bump_subset (μ := μ) (u := u) (β n)).trans ?_
    exact (Metric.cthickening_mono (le_of_lt hn3) _).trans hδΩ
  · rw [← convolution_comm_real (μ := μ) u φ]
    exact hn1
  · have hcongr : eLpNorm ((fun x => fderiv ℝ (u ⋆[lsmul ℝ ℝ, μ] φ) x v) - g) 2 μ
        = eLpNorm ((g ⋆[lsmul ℝ ℝ, μ] φ) - g) 2 μ :=
      eLpNorm_congr_ae ((hderiv φ hφsmooth hφcs).sub (EventuallyEq.refl _ g))
    rw [hcongr, ← convolution_comm_real (μ := μ) g φ]
    exact hn2

/-! ## 4. Meyers–Serrin, unconditionally -/

/-- **Meyers–Serrin on a vector space.**  A function in `L²` whose weak `v`-derivative is in `L²`
is approximated, *simultaneously in the function and in the derivative*, by a `C^∞` function.  This
is the statement that identifies the abstract completion `H` with the honest space `W`. -/
theorem exists_smooth_approx_of_weakDeriv {u g : E → ℝ} {v : E}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hw : HasWeakLineDerivAt μ u g v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ w x v) - g) 2 μ < ENNReal.ofReal ε :=
  exists_smooth_approx hu hg
    (fun _φ hφ hφc ↦ Filter.EventuallyEq.of_eq
      (fderiv_convolution_eq_weakDeriv' (hu.locallyIntegrable one_le_two) hw hφ hφc)) hε

/-- **Second-order Meyers--Serrin on a vector space.**  A function with two successive weak
derivatives in `L²` admits one smooth mollified approximant for which the function, the first
directional derivative, and the ordered second directional derivative all converge in `L²`.
The second derivative is obtained by applying the same convolution identity to the intermediate
weak derivative; no commutation of the two directions is asserted.  This is Euclidean density
only: it does not construct a manifold `W^(2,2)` space, transport across charts, or identify a
Riemannian Hessian.
-/
theorem exists_smooth_approx_of_weakSecondDeriv
    {f g h : E → ℝ} {v w : E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (H : HasWeakSecondLineDerivAt μ f g h v w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      eLpNorm (u - f) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ u x v) - g) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w) - h) 2 μ <
        ENNReal.ofReal ε := by
  obtain ⟨β, hβr⟩ : ∃ β : ℕ → ContDiffBump (0 : E),
      ∀ n, (β n).rOut = 1 / ((n : ℝ) + 1) :=
    ⟨fun n ↦ Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩,
      fun _ ↦ rfl⟩
  have hrout : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := by
    simp only [hβr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have h0 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] f) - f) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hf).eventually
      (Iio_mem_nhds hεpos)
  have h1 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hg).eventually
      (Iio_mem_nhds hεpos)
  have h2 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hh).eventually
      (Iio_mem_nhds hεpos)
  obtain ⟨n, ⟨hn0, hn1⟩, hn2⟩ := ((h0.and h1).and h2).exists
  let φ : E → ℝ := (β n).normed μ
  have hφsmooth : ContDiff ℝ ∞ φ := (β n).contDiff_normed
  have hφcs : HasCompactSupport φ := (β n).hasCompactSupport_normed
  have hfirst : (fun x ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) x v) =
      convolution g φ (lsmul ℝ ℝ) μ := by
    exact fderiv_convolution_eq_weakDeriv' (hf.locallyIntegrable one_le_two) H.1
      hφsmooth hφcs
  have hsecond :
      (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) y v) x w) =
        convolution h φ (lsmul ℝ ℝ) μ := by
    rw [hfirst]
    exact fderiv_convolution_eq_weakDeriv' (hg.locallyIntegrable one_le_two) H.2
      hφsmooth hφcs
  refine ⟨convolution f φ (lsmul ℝ ℝ) μ, ?_, ?_, ?_, ?_⟩
  · exact hφcs.contDiff_convolution_right (lsmul ℝ ℝ)
      (hf.locallyIntegrable one_le_two) hφsmooth
  · rw [← convolution_comm_real (μ := μ) f φ]
    exact hn0
  · rw [hfirst, ← convolution_comm_real (μ := μ) g φ]
    exact hn1
  · rw [hsecond, ← convolution_comm_real (μ := μ) h φ]
    exact hn2

/-- **Supported second-order Meyers--Serrin on a vector space.**  If the base function has compact
support inside an open set, the simultaneous three-slot approximation can be chosen with support
still inside that open set.  The convolution radius is selected after the three `L²` convergence
conditions, so the same approximant controls the ordered pair of directions.  This is the local
Euclidean input for chart arguments; it does not provide a manifold gluing or weighted Sobolev
identification.
-/
theorem exists_smooth_approx_supported_of_weakSecondDeriv
    {Ω : Set E} (hΩ : IsOpen Ω) {f g h : E → ℝ} {v w : E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (H : HasWeakSecondLineDerivAt μ f g h v w)
    (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
      eLpNorm (u - f) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ u x v) - g) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w) - h) 2 μ <
        ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := hcs.exists_cthickening_subset_open hΩ hsub
  obtain ⟨β, hβr⟩ : ∃ β : ℕ → ContDiffBump (0 : E),
      ∀ n, (β n).rOut = 1 / ((n : ℝ) + 1) :=
    ⟨fun n ↦ Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩,
      fun _ ↦ rfl⟩
  have hrout : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) := by
    simp only [hβr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have h0 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] f) - f) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hf).eventually
      (Iio_mem_nhds hεpos)
  have h1 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hg).eventually
      (Iio_mem_nhds hεpos)
  have h2 : ∀ᶠ n in atTop,
      eLpNorm (((β n).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ < ENNReal.ofReal ε :=
    (Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := μ) hrout hh).eventually
      (Iio_mem_nhds hεpos)
  have h3 : ∀ᶠ n in atTop, (β n).rOut < δ :=
    hrout.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, ⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩ := ((h0.and h1).and h2).and h3 |>.exists
  let φ : E → ℝ := (β n).normed μ
  have hφsmooth : ContDiff ℝ ∞ φ := (β n).contDiff_normed
  have hφcs : HasCompactSupport φ := (β n).hasCompactSupport_normed
  have hfirst : (fun x ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) x v) =
      convolution g φ (lsmul ℝ ℝ) μ := by
    exact fderiv_convolution_eq_weakDeriv' (hf.locallyIntegrable one_le_two) H.1
      hφsmooth hφcs
  have hsecond :
      (fun x ↦ fderiv ℝ
        (fun y ↦ fderiv ℝ (convolution f φ (lsmul ℝ ℝ) μ) y v) x w) =
        convolution h φ (lsmul ℝ ℝ) μ := by
    rw [hfirst]
    exact fderiv_convolution_eq_weakDeriv' (hg.locallyIntegrable one_le_two) H.2
      hφsmooth hφcs
  refine ⟨convolution f φ (lsmul ℝ ℝ) μ, ?_,
    HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := μ) hcs hφcs, ?_, ?_, ?_, ?_⟩
  · exact hφcs.contDiff_convolution_right (lsmul ℝ ℝ)
      (hf.locallyIntegrable one_le_two) hφsmooth
  · refine (tsupport_convolution_bump_subset (μ := μ) (u := f) (β n)).trans ?_
    exact (Metric.cthickening_mono (le_of_lt hn3) _).trans hδΩ
  · rw [← convolution_comm_real (μ := μ) f φ]
    exact hn0
  · rw [hfirst, ← convolution_comm_real (μ := μ) g φ]
    exact hn1
  · rw [hsecond, ← convolution_comm_real (μ := μ) h φ]
    exact hn2

/-! A measure-theoretic consumer of the supported construction. -/

/-- **Supported second-order density under explicitly dominated target measures.**  A single
supported mollifier can be read in three different `L²` target measures, provided each target is
dominated by a displayed multiple of the Haar measure used by the weak identities.  The factors
are the exact `p = 2` measure-scaling factors from Mathlib.  This is a reduction seam for compact
weighted chart pieces: it does not assert the required local density domination for a particular
Riemannian chart, and it does not construct a manifold `W^(2,2)` space.
-/
theorem exists_smooth_approx_supported_of_weakSecondDeriv_of_measure_le_smul
    {ν₀ ν₁ ν₂ : Measure E} {c₀ c₁ c₂ : ℝ≥0∞}
    {Ω : Set E} (hΩ : IsOpen Ω) {f g h : E → ℝ} {v w : E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (H : HasWeakSecondLineDerivAt μ f g h v w)
    (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω)
    (hν₀ : ν₀ ≤ c₀ • μ) (hν₁ : ν₁ ≤ c₁ • μ) (hν₂ : ν₂ ≤ c₂ • μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧
      eLpNorm (u - f) 2 ν₀ ≤ c₀ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ u x v) - g) 2 ν₁ ≤
        c₁ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w) - h) 2 ν₂ ≤
        c₂ ^ (1 / (2 : ℝ≥0∞)).toReal • ENNReal.ofReal ε := by
  rcases exists_smooth_approx_supported_of_weakSecondDeriv hΩ hf hg hh H hcs hsub hε with
    ⟨u, hu, hucs, husub, h0, h1, h2⟩
  refine ⟨u, hu, hucs, husub, ?_, ?_, ?_⟩
  · exact (eLpNorm_le_of_measure_le_smul hν₀).trans (by gcongr)
  · exact (eLpNorm_le_of_measure_le_smul hν₁).trans (by gcongr)
  · exact (eLpNorm_le_of_measure_le_smul hν₂).trans (by gcongr)

/-- **Meyers–Serrin, localised and unconditional.**  The form a chart of a manifold consumes: a
compactly supported Sobolev function on an open set is approximated, in the Sobolev norm, by a
smooth function with support still inside that set. -/
theorem exists_smooth_approx_supported_of_weakDeriv {Ω : Set E} (hΩ : IsOpen Ω) {u g : E → ℝ}
    {v : E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (hw : HasWeakLineDerivAt μ u g v)
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      eLpNorm (w - u) 2 μ < ENNReal.ofReal ε ∧
      eLpNorm ((fun x ↦ fderiv ℝ w x v) - g) 2 μ < ENNReal.ofReal ε :=
  exists_smooth_approx_supported hΩ hu hg
    (fun _φ hφ hφc ↦ Filter.EventuallyEq.of_eq
      (fderiv_convolution_eq_weakDeriv' (hu.locallyIntegrable one_le_two) hw hφ hφc))
    hcs hsub hε

end SteklovLean.MeyersSerrin

section AxiomCheck
/-- info: 'SteklovLean.MeyersSerrin.fderiv_convolution_eq_weakDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.fderiv_convolution_eq_weakDeriv
/-- info: 'SteklovLean.MeyersSerrin.tendsto_eLpNorm_fderiv_bump_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.tendsto_eLpNorm_fderiv_bump_convolution
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx_of_weakDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx_of_weakDeriv
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx_of_weakSecondDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx_of_weakSecondDeriv
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakSecondDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakSecondDeriv
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakSecondDeriv_of_measure_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakSecondDeriv_of_measure_le_smul
/-- info: 'SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MeyersSerrin.exists_smooth_approx_supported_of_weakDeriv
end AxiomCheck
