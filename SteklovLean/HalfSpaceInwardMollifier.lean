module

public import SteklovLean.LocalWeakConvolution
public import SteklovLean.HalfSpaceMollifierApprox
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-!
# Inward mollification of genuinely weak half-plane functions

The kernel has radius r and its centre is shifted inward by 2r. Consequently
all reflected tests stay in the open upper half-plane, including when the
smooth approximant is evaluated on the boundary. No whole-plane weak extension
or already defined boundary trace is an input.
-/

noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal

namespace SteklovLean.HalfSpaceInwardMollifier

open WeakDeriv LocalWeakConvolution HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceMollifierApprox

/-- The kernel centre is moved inward by twice its support radius. -/
def inwardShift (n : ℕ) : CoordinatePlane := (2 * (bumpN n).rOut) • coordinateAxis 0

theorem inwardShift_zero (n : ℕ) : inwardShift n 0 = 2 * (bumpN n).rOut := by
  simp [inwardShift, coordinateAxis_apply]

theorem inwardShift_tendsto : Tendsto inwardShift atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ (2 * (bumpN n).rOut) • coordinateAxis 0) atTop
    (𝓝 (0 : CoordinatePlane))
  simpa only [mul_zero, zero_smul] using
    (tendsto_bumpN_rOut.const_mul 2).smul_const (coordinateAxis 0)

/-- At a kernel centre farther than r from the boundary, the entire
reflected test support stays in the open weak domain. -/
theorem reflected_kernel_support (n : ℕ) {x : CoordinatePlane} (hx : (bumpN n).rOut < x 0) :
    tsupport (fun y ↦ molliK n (x - y)) ⊆ openUpperHalfPlane := by
  intro y hy
  have hc : Continuous (fun z : CoordinatePlane ↦ x - z) := by fun_prop
  have hk := tsupport_comp_subset_preimage (molliK n) hc hy
  have hball : x - y ∈ Metric.closedBall 0 (bumpN n).rOut := by
    simpa only [molliK, ContDiffBump.tsupport_normed_eq, mem_preimage] using hk
  have hnorm : ‖x - y‖ ≤ (bumpN n).rOut := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  have hcoord : |x 0 - y 0| ≤ (bumpN n).rOut := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (x - y) 0).trans hnorm
  change 0 < y 0
  linarith [le_abs_self (x 0 - y 0)]

/-- The old mollifier sequence differentiates to the local weak
derivative at every centre whose kernel stays above the boundary. -/
theorem fderiv_mollifier_on {f g : CoordinatePlane → ℝ} (hf : MemLp f 2 volume)
    {i : Fin 2} (H : HasWeakLineDerivAtOn volume f g (coordinateAxis i) openUpperHalfPlane)
    (n : ℕ) {x : CoordinatePlane} (hx : (bumpN n).rOut < x 0) :
    fderiv ℝ (mollifierSeq f n) x (coordinateAxis i) = mollifierSeq g n x :=
  fderiv_convolution_eq_weakDeriv_on (hf.locallyIntegrable one_le_two) H
    (molliK_contDiff n) (molliK_hasCompactSupport n) x (reflected_kernel_support n hx)

/-- Both local weak identities suffice for the ordered second classical
derivative at an interior kernel centre. -/
theorem second_fderiv_mollifier_on {f g h : CoordinatePlane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {i j : Fin 2}
    (H : HasWeakSecondLineDerivAtOn volume f g h (coordinateAxis i) (coordinateAxis j)
      openUpperHalfPlane) (n : ℕ) {x : CoordinatePlane} (hx : (bumpN n).rOut < x 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (mollifierSeq f n) y (coordinateAxis i)) x (coordinateAxis j) =
      mollifierSeq h n x := by
  exact second_fderiv_convolution_eq_weakDeriv_on (hf.locallyIntegrable one_le_two)
    (hg.locallyIntegrable one_le_two) H (molliK_contDiff n) (molliK_hasCompactSupport n)
    (V := {y : CoordinatePlane | (bumpN n).rOut < y 0})
    (isOpen_lt continuous_const (continuous_apply 0))
    (fun y hy ↦ reflected_kernel_support n hy) hx

/-- Smooth approximants are evaluated inward from the original point. -/
def smoothSeq (f : CoordinatePlane → ℝ) (n : ℕ) (x : CoordinatePlane) : ℝ :=
  mollifierSeq f n (x + inwardShift n)

theorem smoothSeq_contDiff {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    ContDiff ℝ ∞ (smoothSeq f n) :=
  (mollifierSeq_contDiff hf n).comp (contDiff_id.add contDiff_const)

theorem smoothSeq_hasCompactSupport {f : CoordinatePlane → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (smoothSeq f n) :=
  (mollifierSeq_hasCompactSupport hf n).comp_homeomorph (Homeomorph.addRight (inwardShift n))

private theorem fderiv_shift {q : CoordinatePlane → ℝ} (hq : ContDiff ℝ ∞ q)
    (a x v : CoordinatePlane) :
    fderiv ℝ (fun y ↦ q (y + a)) x v = fderiv ℝ q (x + a) v := by
  have hd : HasFDerivAt (fun y : CoordinatePlane ↦ y + a) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const a
  change fderiv ℝ (q ∘ (fun y ↦ y + a)) x v = _
  rw [fderiv_comp x (hq.differentiable (by simp) (x + a)) hd.differentiableAt,
    hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

private theorem shifted_centre_above_radius (n : ℕ) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (bumpN n).rOut < (x + inwardShift n) 0 := by
  change (bumpN n).rOut < x 0 + inwardShift n 0
  rw [inwardShift_zero]
  have hx0 : 0 ≤ x 0 := hx
  linarith [(bumpN n).rOut_pos]

/-- First derivative identities hold on the closed upper half-plane,
even though the original weak identity is required only on its interior. -/
theorem fderiv_smoothSeq_eq {f g : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) {i : Fin 2}
    (H : HasWeakLineDerivAtOn volume f g (coordinateAxis i) openUpperHalfPlane)
    (n : ℕ) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    fderiv ℝ (smoothSeq f n) x (coordinateAxis i) = smoothSeq g n x := by
  change fderiv ℝ (fun y ↦ mollifierSeq f n (y + inwardShift n)) x (coordinateAxis i) = _
  rw [fderiv_shift (mollifierSeq_contDiff hf n)]
  exact fderiv_mollifier_on hf H n (shifted_centre_above_radius n hx)

/-- Ordered second derivative identities also hold up to the boundary,
using the strictly positive inward buffer around every evaluation point. -/
theorem second_fderiv_smoothSeq_eq {f g h : CoordinatePlane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {i j : Fin 2}
    (H : HasWeakSecondLineDerivAtOn volume f g h (coordinateAxis i) (coordinateAxis j)
      openUpperHalfPlane) (n : ℕ) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    fderiv ℝ (fun y ↦ fderiv ℝ (smoothSeq f n) y (coordinateAxis i)) x (coordinateAxis j) =
      smoothSeq h n x := by
  have he : (fun y ↦ fderiv ℝ (smoothSeq f n) y (coordinateAxis i)) =
      (fun y ↦ fderiv ℝ (mollifierSeq f n) (y + inwardShift n) (coordinateAxis i)) :=
    funext fun y ↦ fderiv_shift (mollifierSeq_contDiff hf n) (inwardShift n) y (coordinateAxis i)
  rw [he, fderiv_shift (EuclideanClosable.contDiff_fderiv_apply (mollifierSeq_contDiff hf n)
    (coordinateAxis i))]
  exact second_fderiv_mollifier_on hf hg H n (shifted_centre_above_radius n hx)

/-- Young's inequality places every mollification in global L². -/
theorem mollifierSeq_memLp {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (mollifierSeq f n) 2 volume := by
  apply memLp_iff.mpr
  rw [mollifierSeq_eq_left]
  exact (Mollify.eLpNorm_convolution_two_le (bumpN n).continuous_normed.measurable
    (bumpN n).nonneg_normed (bumpN n).integrable_normed (bumpN n).integral_normed
    hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

theorem smoothSeq_memLp {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (smoothSeq f n) 2 volume :=
  (mollifierSeq_memLp hf n).comp_measurePreserving
    (measurePreserving_add_right volume (inwardShift n))

private def shiftMaps : C(CoordinatePlane, C(CoordinatePlane, CoordinatePlane)) :=
  (⟨fun p : CoordinatePlane × CoordinatePlane ↦ p.2 + p.1,
    continuous_snd.add continuous_fst⟩ : C(CoordinatePlane × CoordinatePlane, CoordinatePlane)).curry

private theorem shiftMaps_preserving (a : CoordinatePlane) :
    MeasurePreserving (shiftMaps a) (volume : Measure CoordinatePlane) volume :=
  measurePreserving_add_right volume a

/-- The inward shift vanishes together with the mollifier radius. Joint
continuity of L² composition gives convergence without any weak extension. -/
theorem tendsto_eLpNorm_smoothSeq_sub {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n ↦ eLpNorm (smoothSeq f n - f) 2 volume) atTop (𝓝 0) := by
  have hm : Tendsto (fun n ↦ eLpNorm (mollifierSeq f n - f) 2 volume) atTop (𝓝 0) := by
    simpa only [mollifierSeq_eq_left, molliK] using
      Mollify.tendsto_eLpNorm_bump_convolution_sub tendsto_bumpN_rOut hf
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (mollifierSeq f)
    (mollifierSeq_memLp hf) f hf).mpr hm
  have hs := (shiftMaps.continuous.tendsto 0).comp inwardShift_tendsto
  have ht := hl.compMeasurePreservingLp hs
    (fun n ↦ shiftMaps_preserving (inwardShift n)) (shiftMaps_preserving 0) (by simp)
  have h0 : Lp.compMeasurePreserving (shiftMaps 0) (shiftMaps_preserving 0) (hf.toLp f) =
      hf.toLp f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) (shiftMaps_preserving 0)] with x hx
    simpa only [Function.comp_apply, shiftMaps, ContinuousMap.curry_apply,
      ContinuousMap.coe_mk, add_zero] using hx
  simp only [h0] at ht
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (smoothSeq f) (smoothSeq_memLp hf) f hf).mp ht

/-- Interior value convergence on the closed upper half-plane. -/
theorem tendsto_value {f : CoordinatePlane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ smoothSeq f n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) :=
  restrict_toReal_tendsto_of_volume (tendsto_eLpNorm_smoothSeq_sub hf)

/-- First derivatives converge to the supplied genuine local weak slots. -/
theorem tendsto_first {f g : CoordinatePlane → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {i : Fin 2}
    (H : HasWeakLineDerivAtOn volume f g (coordinateAxis i) openUpperHalfPlane) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (smoothSeq f n) x (coordinateAxis i) - g x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  refine (tendsto_value hg).congr fun n ↦ ?_
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [fderiv_smoothSeq_eq hf H n hx]

/-- All ordered second derivatives converge using weak identities only
inside the physical half-plane. -/
theorem tendsto_second {f g h : CoordinatePlane → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) {i j : Fin 2}
    (H : HasWeakSecondLineDerivAtOn volume f g h (coordinateAxis i) (coordinateAxis j)
      openUpperHalfPlane) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (smoothSeq f n) y (coordinateAxis i)) x (coordinateAxis j) - h x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  refine (tendsto_value hh).congr fun n ↦ ?_
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [second_fderiv_smoothSeq_eq hf hg H n hx]

/-- Interior H² approximation data. Boundary limits are to be derived
from these data and the trace inequality, rather than supplied as inputs. -/
structure InteriorApprox (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ) where
  seq : ℕ → CoordinatePlane → ℝ
  seq_contDiff : ∀ n, ContDiff ℝ ∞ (seq n)
  seq_hasCompactSupport : ∀ n, HasCompactSupport (seq n)
  value_memLp : MemLp f 2 (volume.restrict upperHalfPlane)
  first_memLp : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane)
  second_memLp : ∀ i j, MemLp (hh i j) 2 (volume.restrict upperHalfPlane)
  tendsto_value : Tendsto (fun n ↦ (eLpNorm (fun x ↦ seq n x - f x) 2
    (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  tendsto_first : ∀ i, Tendsto (fun n ↦ (eLpNorm
    (fun x ↦ fderiv ℝ (seq n) x (coordinateAxis i) - g i x) 2
    (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  tendsto_second : ∀ i j, Tendsto (fun n ↦ (eLpNorm
    (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (seq n) y (coordinateAxis i)) x (coordinateAxis j) -
      hh i j x) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)

/-- A single smooth compact sequence approximates the function, both
first derivatives, and all four second derivatives of any compactly supported
L² function with L² weak derivatives on the open upper half-plane. -/
def interiorApprox {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f)
    (hg : ∀ i, MemLp (g i) 2 volume) (hhh : ∀ i j, MemLp (hh i j) 2 volume)
    (H : ∀ i j, HasWeakSecondLineDerivAtOn volume f (g i) (hh i j)
      (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane) : InteriorApprox f g hh where
  seq := smoothSeq f
  seq_contDiff := smoothSeq_contDiff hf
  seq_hasCompactSupport := smoothSeq_hasCompactSupport hfc
  value_memLp := hf.mono_measure Measure.restrict_le_self
  first_memLp := fun i ↦ (hg i).mono_measure Measure.restrict_le_self
  second_memLp := fun i j ↦ (hhh i j).mono_measure Measure.restrict_le_self
  tendsto_value := tendsto_value hf
  tendsto_first := fun i ↦ tendsto_first hf (hg i) (H i 0).1
  tendsto_second := fun i j ↦ tendsto_second hf (hg i) (hhh i j) (H i j)

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.inwardShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inwardShift

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.inwardShift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inwardShift_zero

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.inwardShift_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inwardShift_tendsto

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.reflected_kernel_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_kernel_support

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.fderiv_mollifier_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_mollifier_on

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.second_fderiv_mollifier_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_fderiv_mollifier_on

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.smoothSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothSeq

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.smoothSeq_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothSeq_contDiff

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.smoothSeq_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothSeq_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.fderiv_smoothSeq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_smoothSeq_eq

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.second_fderiv_smoothSeq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_fderiv_smoothSeq_eq

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.mollifierSeq_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mollifierSeq_memLp

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.smoothSeq_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothSeq_memLp

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.tendsto_eLpNorm_smoothSeq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_eLpNorm_smoothSeq_sub

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.tendsto_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_value

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.tendsto_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_first

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.tendsto_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_second

/-- info: 'SteklovLean.HalfSpaceInwardMollifier.interiorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interiorApprox

end SteklovLean.HalfSpaceInwardMollifier
