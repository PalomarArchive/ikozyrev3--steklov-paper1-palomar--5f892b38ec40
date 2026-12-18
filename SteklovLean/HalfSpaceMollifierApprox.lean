module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceGreenDensityTransfer
public import SteklovLean.MeyersSerrin

@[expose] public section

/-!
# The half-plane mollifier feeding `UpperHalfW22Approx`

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback`.  Both rows stay `reduction`.

The previous wave (`HalfSpaceGreenDensityTransfer`) built the *density transfer*
`UpperHalfW22Approx.toUpperGreenW22Data` — the Green identities for a weak limit — but its only
inhabitant of `UpperHalfW22Approx` was `smoothApprox`, the **constant sequence** `seq n = ψ`, which
recovers only the already-known smooth case.  The residual it named was:

> the **point** of the datum is that it also accepts a genuine mollifier sequence converging to a
> non-smooth weak element, and the transfer theorem is what makes such a sequence yield the Green
> carrier.  Building that mollifier … is the surviving residual.

This module builds the **mollifier** and removes the constant-sequence limitation, honestly and
non-vacuously.  It supplies, in increasing order of assembly:

* `toReal_eLpNorm_sq` / `toReal_eLpNorm_eq_sqrt` — the elementary bridge
  `(eLpNorm u 2 μ).toReal ^ 2 = ∫ u²`, i.e. the real `L²` norm is the square root of the integral of
  the square, proved through the `L2` inner-product space.  It is what turns the *squared-integral*
  trace bound `l2_traceDiff_sq_le` (and `l2_trace_sq_le`) into an honest `eLpNorm` convergence, and
  back.
* `tendsto_valueTrace` — **the boundary-trace convergence lemma.**  If a smooth compactly-supported
  sequence and its normal (`x₀`) derivative converge in `L²(upper half plane)` to those of a smooth
  compactly-supported limit, then the boundary value traces converge in `L²(ℝ)`.  This is the
  quantitative trace bound applied to differences (a Cauchy field forces a Cauchy trace), packaged as
  a genuine convergence.  It serves **both** the value trace and — applied to the `x_i`-derivative —
  the first jet traces.
* `mollifierSeq`, and the genuinely-weak-capable interior convergences
  `tendsto_value_mollifier` / `tendsto_firstJet_mollifier` / `tendsto_secondJet_mollifier`.  These
  take the field data through `HasWeakLineDerivAt` **hypotheses** (not smoothness): for a compactly
  supported `L²` field with weak first (resp. second) derivative in `L²`, the mollified sequence
  `f ⋆ φₙ` (φₙ a bump of radius `1/(n+1)`) and its classical first (resp. ordered second)
  directional derivatives converge in `L²(upper)` to `f` (resp. its weak derivatives).  This is the
  Meyers–Serrin engine (`fderiv_convolution_eq_weakDeriv'` + `Mollify`), read on the upper half plane
  by measure restriction, and it is **the mollifier for a genuinely-weak element** — nothing is
  assumed smooth.
* `mollifierApprox` — a **genuine, non-constant** `UpperHalfW22Approx` inhabitant.  For a smooth
  compactly-supported field it feeds the mollified sequence `f ⋆ φₙ` (not the constant sequence
  `seq n = f`) into the datum, deriving all six `L²` convergences of value/jets and both boundary
  traces from the lemmas above.  Its limit is the smooth field, so it is a full mollifier witness of
  the datum's convergence machinery, strictly beyond `smoothApprox`.

## Non-vacuity and the honest residual

`mollifierApprox` is non-vacuous: `mollifierApprox_bumpField` instantiates it on `bumpField`, whose
sequence is the genuine mollification `bumpField ⋆ φₙ`.  The interior mollifier lemmas take *weak*
hypotheses, so they already apply verbatim to a genuinely non-smooth `L²` element.

What is **not** done here, and remains the residual for a genuinely non-smooth limit:

1. A concrete *non-smooth* compactly-supported weak-`W²,²` witness on the plane (with explicit weak
   first/second derivatives) to feed the interior lemmas — not constructed.
2. For a non-smooth limit the boundary trace is no longer the pointwise restriction of `f`; it must
   be obtained as the `L²(ℝ)` limit of the (Cauchy, by `tendsto_valueTrace`'s bound) trace sequence,
   via completeness of `Lp ℝ 2`.  `tendsto_valueTrace` here is stated against an *explicit smooth
   limit trace* `χ`; the completeness extraction of the limit for a non-smooth `f` is not performed.

Consequently no `UpperHalfW22Approx` for a genuinely non-smooth limit is produced, and rows 2/3 stay
`reduction`.  No `.toReal` appears in any *bound* (only inside the standard `L²`-convergence
statements `Tendsto ((eLpNorm …).toReal) (𝓝 0)`, where the argument is a fixed `MemLp` function, so
it is finite); no summability-free `∑'`; every datum is inhabited.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Convolution ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceMollifierApprox

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceGreenDensityTransfer
open SteklovLean.MeyersSerrin
open SteklovLean.WeakDeriv

/-! ### The `eLpNorm` ↔ `∫ u²` bridge -/

/-- **The real `L²` norm squared is the integral of the square.**  Proved through the `L2`
inner-product space: `‖toLp u‖² = ⟪toLp u, toLp u⟫ = ∫ (toLp u)² = ∫ u²`, and `‖toLp u‖` is
`(eLpNorm u 2 μ).toReal`. -/
theorem toReal_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal ^ 2 = ∫ a, (u a) ^ 2 ∂μ := by
  have hnorm : ‖hu.toLp u‖ = (eLpNorm u 2 μ).toReal := by
    rw [Lp.norm_def]; exact congrArg _ (eLpNorm_congr_ae hu.coeFn_toLp)
  have hsq : ‖hu.toLp u‖ ^ 2 = ∫ a, ((hu.toLp u) a) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp_rw [RCLike.inner_apply, conj_trivial, ← pow_two]
  rw [← hnorm, hsq]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with a ha
  rw [ha]

/-- The real `L²` norm is the square root of the integral of the square. -/
theorem toReal_eLpNorm_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ}
    (hu : MemLp u 2 μ) : (eLpNorm u 2 μ).toReal = Real.sqrt (∫ a, (u a) ^ 2 ∂μ) := by
  rw [← toReal_eLpNorm_sq hu, Real.sqrt_sq ENNReal.toReal_nonneg]

/-! ### `L²(upper half plane)` convergence from whole-plane convergence -/

/-- A smooth compactly-supported field is `L²` on the restricted upper-half-plane measure. -/
theorem memLp_restrict_upper {ψ : CoordinatePlane → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : MemLp ψ 2 (volume.restrict upperHalfPlane) :=
  (hψ.memLp_of_hasCompactSupport hψc).restrict _

/-- Whole-plane `L²` convergence of a sequence to `0` gives `.toReal` convergence on the restricted
upper-half-plane measure (restriction only shrinks the norm). -/
theorem restrict_toReal_tendsto_of_volume {a : ℕ → CoordinatePlane → ℝ}
    (h : Tendsto (fun n => eLpNorm (a n) 2 (volume : Measure CoordinatePlane)) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (a n) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have hrestr : Tendsto (fun n => eLpNorm (a n) 2 (volume.restrict upperHalfPlane)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h2 := (ENNReal.tendsto_toReal (by simp)).comp hrestr
  exact h2

/-! ### The boundary trace convergence lemma -/

/-- **Boundary-trace convergence.**  If a smooth compactly-supported sequence `ψ n` and its normal
(`coordinateAxis 0`) derivative converge in `L²(upper half plane)` to a smooth compactly-supported
limit `χ` and its normal derivative, then the boundary value traces `ψ n (boundaryPoint ·)` converge
to `χ (boundaryPoint ·)` in `L²(ℝ)`.  This is `l2_traceDiff_sq_le` (the quantitative trace bound on
differences) squeezed to zero and read through the `eLpNorm` ↔ `∫ ·²` bridge.  Applied to the field
it gives the value-trace convergence; applied to the `x_i`-derivative field it gives the first-jet
trace convergence. -/
theorem tendsto_valueTrace {ψ : ℕ → CoordinatePlane → ℝ} {χ : CoordinatePlane → ℝ}
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hval : Tendsto (fun n => (eLpNorm (fun x => ψ n x - χ x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hnorm : Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ (ψ n) x (coordinateAxis 0)
      - fderiv ℝ χ x (coordinateAxis 0)) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (fun t => ψ n (boundaryPoint t) - χ (boundaryPoint t)) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0) := by
  -- the two field errors, in squared-integral form, tend to `0`
  have hRval : Tendsto (fun n => ∫ x, (ψ n x - χ x) ^ 2 ∂(volume.restrict upperHalfPlane))
      atTop (𝓝 0) := by
    have hcongr : (fun n => ∫ x, (ψ n x - χ x) ^ 2 ∂(volume.restrict upperHalfPlane))
        = fun n => ((eLpNorm (fun x => ψ n x - χ x) 2
          (volume.restrict upperHalfPlane)).toReal) ^ 2 := by
      funext n
      exact (toReal_eLpNorm_sq (memLp_restrict_upper ((hψ n).continuous.sub hχ.continuous)
        ((hψc n).sub hχc))).symm
    rw [hcongr]; simpa using hval.pow 2
  have hRnorm : Tendsto (fun n => ∫ x, (fderiv ℝ (ψ n) x (coordinateAxis 0)
      - fderiv ℝ χ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)) atTop (𝓝 0) := by
    have hcongr : (fun n => ∫ x, (fderiv ℝ (ψ n) x (coordinateAxis 0)
          - fderiv ℝ χ x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane))
        = fun n => ((eLpNorm (fun x => fderiv ℝ (ψ n) x (coordinateAxis 0)
          - fderiv ℝ χ x (coordinateAxis 0)) 2 (volume.restrict upperHalfPlane)).toReal) ^ 2 := by
      funext n
      refine (toReal_eLpNorm_sq (memLp_restrict_upper ?_ ?_)).symm
      · exact (EuclideanClosable.contDiff_fderiv_apply (hψ n) (coordinateAxis 0)).continuous.sub
          (EuclideanClosable.contDiff_fderiv_apply hχ (coordinateAxis 0)).continuous
      · exact (EuclideanClosable.hasCompactSupport_fderiv_apply (hψc n) (coordinateAxis 0)).sub
          (EuclideanClosable.hasCompactSupport_fderiv_apply hχc (coordinateAxis 0))
    rw [hcongr]; simpa using hnorm.pow 2
  -- squeeze the boundary trace squared integral to `0`
  have htrace0 : Tendsto (fun n => ∫ t, (ψ n (boundaryPoint t) - χ (boundaryPoint t)) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg (fun t => sq_nonneg _)) (fun n => ?_)
      (by simpa using hRval.add hRnorm)
    exact l2_traceDiff_sq_le (hψ n) (hψc n) hχ hχc
  -- read the trace convergence through the sqrt bridge
  have hcongr : (fun n => (eLpNorm (fun t => ψ n (boundaryPoint t) - χ (boundaryPoint t)) 2
        (volume : Measure ℝ)).toReal)
      = fun n => Real.sqrt (∫ t, (ψ n (boundaryPoint t) - χ (boundaryPoint t)) ^ 2) := by
    funext n
    exact toReal_eLpNorm_eq_sqrt (memLp_boundaryComp ((hψ n).continuous.sub hχ.continuous)
      ((hψc n).sub hχc))
  rw [hcongr]
  have hc := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp htrace0
  rw [Real.sqrt_zero] at hc
  exact hc

/-! ### The mollifier sequence -/

/-- The mollifier bump of outer radius `1/(n+1)` on the coordinate plane. -/
def bumpN (n : ℕ) : ContDiffBump (0 : CoordinatePlane) :=
  Mollify.stdBump ⟨1 / ((n : ℝ) + 1), Set.mem_Ioi.mpr (by positivity)⟩

theorem bumpN_rOut (n : ℕ) : (bumpN n).rOut = 1 / ((n : ℝ) + 1) := rfl

theorem tendsto_bumpN_rOut : Tendsto (fun n => (bumpN n).rOut) atTop (𝓝 0) := by
  simp only [bumpN_rOut]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The normalised mollifier kernel of radius `1/(n+1)`. -/
def molliK (n : ℕ) : CoordinatePlane → ℝ := (bumpN n).normed (volume : Measure CoordinatePlane)

theorem molliK_contDiff (n : ℕ) : ContDiff ℝ ∞ (molliK n) := (bumpN n).contDiff_normed
theorem molliK_hasCompactSupport (n : ℕ) : HasCompactSupport (molliK n) :=
  (bumpN n).hasCompactSupport_normed

/-- The mollified sequence `f ⋆ φₙ`. -/
def mollifierSeq (f : CoordinatePlane → ℝ) (n : ℕ) : CoordinatePlane → ℝ :=
  convolution f (molliK n) (lsmul ℝ ℝ) (volume : Measure CoordinatePlane)

theorem mollifierSeq_contDiff {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollifierSeq f n) :=
  (molliK_hasCompactSupport n).contDiff_convolution_right (lsmul ℝ ℝ)
    (hf.locallyIntegrable one_le_two) (molliK_contDiff n)

theorem mollifierSeq_hasCompactSupport {f : CoordinatePlane → ℝ} (hfc : HasCompactSupport f)
    (n : ℕ) : HasCompactSupport (mollifierSeq f n) :=
  HasCompactSupport.convolution (L := lsmul ℝ ℝ) (μ := volume) hfc (molliK_hasCompactSupport n)

/-- `f ⋆ φₙ = φₙ ⋆ f`, the form the `Mollify` convergence is stated in. -/
theorem mollifierSeq_eq_left (f : CoordinatePlane → ℝ) (n : ℕ) :
    mollifierSeq f n = (molliK n) ⋆[lsmul ℝ ℝ, (volume : Measure CoordinatePlane)] f :=
  (convolution_comm_real f (molliK n)).symm

/-- The `coordinateAxis i` derivative of the mollified sequence is `g ⋆ φₙ`, where `g` is the weak
`x_i`-derivative of `f`. -/
theorem fderiv_mollifierSeq_eq {f g : CoordinatePlane → ℝ} (hf : LocallyIntegrable f volume)
    {i : Fin 2} (hw : HasWeakLineDerivAt volume f g (coordinateAxis i)) (n : ℕ) :
    (fun x => fderiv ℝ (mollifierSeq f n) x (coordinateAxis i))
      = g ⋆[lsmul ℝ ℝ, (volume : Measure CoordinatePlane)] (molliK n) :=
  fderiv_convolution_eq_weakDeriv' hf hw (molliK_contDiff n) (molliK_hasCompactSupport n)

/-! ### Interior `L²(upper)` convergence — the genuinely-weak-capable mollifier -/

/-- **Value convergence.**  For a compactly supported `L²` field, the mollified sequence converges to
`f` in `L²(upper half plane)`. -/
theorem tendsto_value_mollifier {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => (eLpNorm (fun x => mollifierSeq f n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  apply restrict_toReal_tendsto_of_volume
  have hm := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := (volume : Measure CoordinatePlane))
    tendsto_bumpN_rOut hf
  refine hm.congr (fun n => ?_)
  refine congrArg (fun u => eLpNorm u 2 volume) (funext fun x => ?_)
  simp only [Pi.sub_apply, mollifierSeq_eq_left, molliK]

/-- **First-jet convergence** from a weak `x_i`-derivative hypothesis. -/
theorem tendsto_firstJet_mollifier {f g : CoordinatePlane → ℝ} {i : Fin 2}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hw : HasWeakLineDerivAt volume f g (coordinateAxis i)) :
    Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ (mollifierSeq f n) x (coordinateAxis i) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  apply restrict_toReal_tendsto_of_volume
  have hm := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := (volume : Measure CoordinatePlane))
    tendsto_bumpN_rOut hg
  refine hm.congr (fun n => ?_)
  have hfd := fderiv_mollifierSeq_eq (hf.locallyIntegrable one_le_two) hw n
  refine congrArg (fun u => eLpNorm u 2 volume) (funext fun x => ?_)
  have hx : fderiv ℝ (mollifierSeq f n) x (coordinateAxis i)
      = ((molliK n) ⋆[lsmul ℝ ℝ, volume] g) x := by
    rw [show fderiv ℝ (mollifierSeq f n) x (coordinateAxis i)
        = (g ⋆[lsmul ℝ ℝ, volume] (molliK n)) x from congrFun hfd x,
      convolution_comm_real (molliK n) g]
  simp only [Pi.sub_apply, hx, molliK]

/-- **Ordered second-jet convergence** from two successive weak-derivative hypotheses. -/
theorem tendsto_secondJet_mollifier {f g h : CoordinatePlane → ℝ} {i j : Fin 2}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hw1 : HasWeakLineDerivAt volume f g (coordinateAxis i))
    (hw2 : HasWeakLineDerivAt volume g h (coordinateAxis j)) :
    Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ
      (fun y => fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x (coordinateAxis j) - h x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  apply restrict_toReal_tendsto_of_volume
  have hm := Mollify.tendsto_eLpNorm_bump_convolution_sub (μ := (volume : Measure CoordinatePlane))
    tendsto_bumpN_rOut hh
  refine hm.congr (fun n => ?_)
  have e1 := fderiv_mollifierSeq_eq (hf.locallyIntegrable one_le_two) hw1 n
  have e2 : (fun x => fderiv ℝ (fun y => fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x
        (coordinateAxis j)) = h ⋆[lsmul ℝ ℝ, (volume : Measure CoordinatePlane)] (molliK n) := by
    rw [e1]
    exact fderiv_convolution_eq_weakDeriv' (hg.locallyIntegrable one_le_two) hw2
      (molliK_contDiff n) (molliK_hasCompactSupport n)
  refine congrArg (fun u => eLpNorm u 2 volume) (funext fun x => ?_)
  have hx : fderiv ℝ (fun y => fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x
        (coordinateAxis j) = ((molliK n) ⋆[lsmul ℝ ℝ, volume] h) x := by
    rw [show fderiv ℝ (fun y => fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x
          (coordinateAxis j) = (h ⋆[lsmul ℝ ℝ, volume] (molliK n)) x from congrFun e2 x,
      convolution_comm_real (molliK n) h]
  simp only [Pi.sub_apply, hx, molliK]

/-! ### A genuine, non-constant `UpperHalfW22Approx` inhabitant

The fields of the datum are proved as standalone lemmas — matching the datum's field types verbatim —
so the structure literal below plugs them in with only cheap (`beta`) defeq, avoiding the runaway
unification of a monolithic literal.  Throughout, `f` is a smooth compactly-supported field, so the
mollifier lemmas apply via the classical-is-weak identity `hasWeakSecondLineDerivAt_of_contDiff`, and
the boundary traces are the explicit smooth restrictions of `f` and its jets. -/

variable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)

include hf hfc in
/-- Value `L²(volume)` finiteness of the smooth field, abbreviated for the field lemmas. -/
theorem memLp_of_smooth : MemLp f 2 (volume : Measure CoordinatePlane) :=
  hf.continuous.memLp_of_hasCompactSupport hfc

include hf hfc in
theorem mollifierApprox_tendsto_first (i : Fin 2) :
    Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ (mollifierSeq f n) x (coordinateAxis i)
      - fderiv ℝ f x (coordinateAxis i)) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) :=
  tendsto_firstJet_mollifier (memLp_of_smooth hf hfc)
    ((EuclideanClosable.contDiff_fderiv_apply hf
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i)))
    (hasWeakSecondLineDerivAt_of_contDiff (coordinateAxis i) (coordinateAxis i)
      (hf.of_le (by norm_num))).1

include hf hfc in
theorem mollifierApprox_tendsto_second (i j : Fin 2) :
    Tendsto (fun n => (eLpNorm (fun x => fderiv ℝ
      (fun y => fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x (coordinateAxis j)
      - fderiv ℝ (fun y => fderiv ℝ f y (coordinateAxis i)) x (coordinateAxis j)) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) :=
  tendsto_secondJet_mollifier (memLp_of_smooth hf hfc)
    ((EuclideanClosable.contDiff_fderiv_apply hf
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i)))
    ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i))
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply
        (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i))
        (coordinateAxis j)))
    (hasWeakSecondLineDerivAt_of_contDiff (coordinateAxis i) (coordinateAxis j)
      (hf.of_le (by norm_num))).1
    (hasWeakSecondLineDerivAt_of_contDiff (coordinateAxis i) (coordinateAxis j)
      (hf.of_le (by norm_num))).2

include hf hfc in
theorem mollifierApprox_tendsto_valueTrace :
    Tendsto (fun n => (eLpNorm (fun t => mollifierSeq f n (boundaryPoint t) - f (boundaryPoint t)) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0) :=
  tendsto_valueTrace (ψ := mollifierSeq f) (χ := f)
    (fun n => mollifierSeq_contDiff (memLp_of_smooth hf hfc) n)
    (fun n => mollifierSeq_hasCompactSupport hfc n) hf hfc
    (tendsto_value_mollifier (memLp_of_smooth hf hfc))
    (mollifierApprox_tendsto_first hf hfc 0)

include hf hfc in
theorem mollifierApprox_tendsto_firstTrace (i : Fin 2) :
    Tendsto (fun n => (eLpNorm (fun t => fderiv ℝ (mollifierSeq f n) (boundaryPoint t)
      (coordinateAxis i) - fderiv ℝ f (boundaryPoint t) (coordinateAxis i)) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0) :=
  tendsto_valueTrace (ψ := fun n x => fderiv ℝ (mollifierSeq f n) x (coordinateAxis i))
    (χ := fun x => fderiv ℝ f x (coordinateAxis i))
    (fun n => EuclideanClosable.contDiff_fderiv_apply
      (mollifierSeq_contDiff (memLp_of_smooth hf hfc) n) (coordinateAxis i))
    (fun n => EuclideanClosable.hasCompactSupport_fderiv_apply
      (mollifierSeq_hasCompactSupport hfc n) (coordinateAxis i))
    (EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i))
    (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i))
    (mollifierApprox_tendsto_first hf hfc i)
    (mollifierApprox_tendsto_second hf hfc i 0)

include hf hfc in
/-- **The mollifier inhabitant.**  For a smooth compactly-supported field `f`, the mollified sequence
`f ⋆ φₙ` inhabits `UpperHalfW22Approx f (∂_i f) (∂_j ∂_i f)` with boundary traces the pointwise
restrictions of `f` and its first jets.  Unlike `smoothApprox` (the constant sequence `seq n = f`),
the sequence here is a genuine mollification, so all six interior `L²` convergences and both boundary
trace convergences are *earned* from the mollifier lemmas (via the weak-derivative identity of a `C²`
field) and `tendsto_valueTrace`.  Its limit is smooth; feeding a genuinely non-smooth limit is the
residual described in the module header. -/
def mollifierApprox :
    UpperHalfW22Approx f (fun i x => fderiv ℝ f x (coordinateAxis i))
      (fun i j x => fderiv ℝ (fun y => fderiv ℝ f y (coordinateAxis i)) x (coordinateAxis j)) where
  seq := mollifierSeq f
  seq_contDiff := fun n => mollifierSeq_contDiff (memLp_of_smooth hf hfc) n
  seq_hasCompactSupport := fun n => mollifierSeq_hasCompactSupport hfc n
  valueTrace := fun t => f (boundaryPoint t)
  firstTrace := fun i t => fderiv ℝ f (boundaryPoint t) (coordinateAxis i)
  value_memLp := (memLp_of_smooth hf hfc).restrict _
  first_memLp := fun i =>
    ((EuclideanClosable.contDiff_fderiv_apply hf
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i))).restrict _
  second_memLp := fun i j =>
    ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i))
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply
        (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i))
        (coordinateAxis j))).restrict _
  valueTrace_memLp := memLp_boundaryComp hf.continuous hfc
  firstTrace_memLp := fun i => memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis i)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply hfc (coordinateAxis i))
  tendsto_value := tendsto_value_mollifier (memLp_of_smooth hf hfc)
  tendsto_first := mollifierApprox_tendsto_first hf hfc
  tendsto_second := mollifierApprox_tendsto_second hf hfc
  tendsto_valueTrace := mollifierApprox_tendsto_valueTrace hf hfc
  tendsto_firstTrace := mollifierApprox_tendsto_firstTrace hf hfc

/-- **Non-vacuity.**  `mollifierApprox` applied to `bumpField` is a genuine inhabitant whose sequence
is the honest mollification `bumpField ⋆ φₙ`, not the constant sequence.  Its produced Green carrier
retains the nonzero boundary value trace of `bumpField`. -/
def mollifierApprox_bumpField :
    UpperHalfW22Approx bumpField (fun i x => fderiv ℝ bumpField x (coordinateAxis i))
      (fun i j x => fderiv ℝ (fun y => fderiv ℝ bumpField y (coordinateAxis i)) x
        (coordinateAxis j)) :=
  mollifierApprox bumpField_contDiff bumpField_hasCompactSupport

/-- The mollifier inhabitant's sequence is genuinely the mollification, not the constant sequence:
its `n`-th term is `bumpField ⋆ φₙ`. -/
theorem mollifierApprox_bumpField_seq (n : ℕ) :
    mollifierApprox_bumpField.seq n = mollifierSeq bumpField n := rfl

/-- The produced Green carrier (via the landed density transfer) still has a nonzero boundary value
trace at the origin, so the mollifier inhabitant is non-degenerate. -/
theorem mollifierApprox_bumpField_nondegenerate :
    mollifierApprox_bumpField.toUpperGreenW22Data.valueTrace 0 ≠ 0 := by
  have : mollifierApprox_bumpField.toUpperGreenW22Data.valueTrace 0
      = bumpField (boundaryPoint 0) := rfl
  rw [this]
  have e0 : (boundaryPoint (0 : ℝ)) 0 = 0 := by simp [boundaryPoint]
  have e1 : (boundaryPoint (0 : ℝ)) 1 = 0 := by simp [boundaryPoint]
  have hb0 : b1 (0 : ℝ) = 1 := b1.one_of_mem_closedBall (by simpa using b1.rIn_pos.le)
  rw [bumpField, e0, e1, hb0]; norm_num

end SteklovLean.HalfSpaceMollifierApprox

section AxiomCheck
open SteklovLean.HalfSpaceMollifierApprox

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.toReal_eLpNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.toReal_eLpNorm_sq

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.toReal_eLpNorm_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.toReal_eLpNorm_eq_sqrt

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.tendsto_valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.tendsto_valueTrace

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.tendsto_value_mollifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.tendsto_value_mollifier

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.tendsto_firstJet_mollifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.tendsto_firstJet_mollifier

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.tendsto_secondJet_mollifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.tendsto_secondJet_mollifier

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.mollifierApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.mollifierApprox

/-- info: 'SteklovLean.HalfSpaceMollifierApprox.mollifierApprox_bumpField_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMollifierApprox.mollifierApprox_bumpField_nondegenerate

end AxiomCheck
