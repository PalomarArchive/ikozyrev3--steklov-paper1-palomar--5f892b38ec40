module

public import SteklovLean.WeakLineDiffeomorphism
public import SteklovLean.WeakDerivChangeOfVariables
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-! # Compact-local L2 weak chain rule for genuine one-dimensional diffeomorphisms.

Intrinsic whole-boundary atlas H1 identification remains a separate obligation.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Filter
open scoped ContDiff ENNReal Topology
namespace SteklovLean.WeakLineCompactChain
open WeakDeriv
variable (e : OpenPartialHomeomorph ℝ ℝ)
  (he : ∀ x ∈ e.source,ContDiffAt ℝ ∞ e x)
  (hi : ∀ y ∈ e.target,ContDiffAt ℝ ∞ e.symm y)

include he hi in
theorem inverse_deriv_mul {x : ℝ} (hx : x ∈ e.source) :
    deriv e.symm (e x)*deriv e x=1 := by
  have hEq : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have H := (((hi (e x) (e.map_source hx)).differentiableAt (by simp)).hasDerivAt.comp x
    ((he x hx).differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq hEq.symm
  exact H.unique (hasDerivAt_id x)

include he hi in
theorem exists_compact_map_bound {K : Set ℝ} (hK : IsCompact K) (hKS : K ⊆ e.source) :
    ∃ B : ℝ,0<B ∧ Measure.map e (volume.restrict K) ≤ ENNReal.ofReal B • volume.restrict (e '' K) := by
  have hcont : ContinuousOn (fun x ↦ |deriv e x|) K := fun x hx ↦
    (((he x (hKS hx)).derivWithin (m := 1) (by simp)).continuousAt.abs).continuousWithinAt
  have hn (x : ℝ) (hx : x ∈ K) : 0 < |deriv e x| := by
    apply abs_pos.mpr
    intro hz
    have H := inverse_deriv_mul e he hi (hKS hx)
    rw [hz,mul_zero] at H
    exact zero_ne_one H
  obtain ⟨a,ha,hlower⟩ := hK.exists_forall_le' hcont hn
  have hm : AEMeasurable e (volume.restrict K) :=
    (e.continuousOn.mono hKS).aemeasurable hK.measurableSet
  let J : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |deriv e x|
  have hmJ : AEMeasurable e ((volume.restrict K).withDensity J) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hjac : Measure.map e ((volume.restrict K).withDensity J)=volume.restrict (e '' K) := by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      map_withDensity_abs_det_fderiv_eq_addHaar volume hK.measurableSet.nullMeasurableSet
        (fun x hx ↦ ((he x (hKS hx)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
        (e.injOn.mono hKS)
  have hμ : ENNReal.ofReal a • volume.restrict K ≤ (volume.restrict K).withDensity J := by
    rw [←withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hlower x hx)
  refine ⟨a⁻¹,inv_pos.mpr ha,Measure.le_iff.mpr ?_⟩
  intro A hA
  have H := hμ (e ⁻¹' A)
  rw [Measure.smul_apply,smul_eq_mul,←Measure.map_apply_of_aemeasurable hmJ hA,hjac] at H
  rw [Measure.map_apply_of_aemeasurable hm hA,Measure.smul_apply,smul_eq_mul]
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc
    _=(ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * (volume.restrict K) (e ⁻¹' A)) := by
      rw [←mul_assoc,ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top,one_mul]
    _≤(ENNReal.ofReal a)⁻¹ * (volume.restrict (e '' K)) A := by gcongr
    _=_ := by rw [ENNReal.ofReal_inv_of_pos ha]

include he hi in
theorem weakLine_comp_locallyL2 {f g : ℝ → ℝ} {W : Set ℝ}
    (h : HasWeakLineDerivAtOnLocallyL2 volume f g 1 W) :
    HasWeakLineDerivAtOnLocallyL2 volume (f ∘ e)
      (fun x ↦ deriv e x*g (e x)) 1 (e.source ∩ e ⁻¹' W) := by
  refine ⟨WeakLineDiffeomorphism.weakLine_comp e he hi h.1,fun K hK hKU ↦ ?_⟩
  have hKS : K ⊆ e.source := fun _ hx ↦ (hKU hx).1
  have hI : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKS)
  have hIW : e '' K ⊆ W := by
    rintro y ⟨x,hx,rfl⟩
    exact (hKU hx).2
  obtain ⟨hf,hg⟩ := h.2 _ hI hIW
  obtain ⟨B,_,hB⟩ := exists_compact_map_bound e he hi hK hKS
  have hm : AEMeasurable e (volume.restrict K) :=
    (e.continuousOn.mono hKS).aemeasurable hK.measurableSet
  have hfK := (hf.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map hm
  have hgK := (hg.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map hm
  have hdc : ContinuousOn (deriv e) K := fun x hx ↦
    ((he x (hKS hx)).derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hdc
  have hd : MemLp (deriv e) (⊤ : ℝ≥0∞) (volume.restrict K) :=
    memLp_top_of_bound (hdc.aestronglyMeasurable hK.measurableSet) A
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hA x hx)
  exact ⟨hfK,hd.fun_mul (r := 2) hgK⟩
end SteklovLean.WeakLineCompactChain

namespace SteklovLean.WeakLineCompactChain
open WeakDeriv
/-- Genuine local weak L2 data can be smoothly cut off without imposing any
regularity on its representatives or a target Sobolev membership. -/
theorem localized_weak_global {f g : ℝ → ℝ} {W : Set ℝ}
    (hW : IsOpen W) (h : HasWeakLineDerivAtOnLocallyL2 volume f g 1 W)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχW : tsupport χ ⊆ W) :
    let u : ℝ → ℝ := fun t ↦ χ t*f t
    let v : ℝ → ℝ := fun t ↦ deriv χ t*f t+χ t*g t
    MemLp u 2 volume ∧ MemLp v 2 volume ∧ HasWeakLineDerivAt volume u v 1 ∧
      tsupport u ∪ tsupport v ⊆ tsupport χ := by
  dsimp only
  let u : ℝ → ℝ := fun t ↦ χ t*f t
  let v : ℝ → ℝ := fun t ↦ deriv χ t*f t+χ t*g t
  have H : HasWeakLineDerivAtOnLocallyL2 volume u v 1 W := by
    have H := h.mul_smooth_locallyL2 hχ
    apply H.congr_on (fun _ _ ↦ rfl)
    intro t _
    dsimp only [v]
    rw [fderiv_apply_one_eq_deriv]
    ring
  have hzero (t : ℝ) (ht : t ∉ tsupport χ) : u t=0 ∧ v t=0 := by
    simp only [u,v,image_eq_zero_of_notMem_tsupport ht,deriv_of_notMem_tsupport ht,
      zero_mul,add_zero,and_self]
  have huS : tsupport u ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).1)
  have hvS : tsupport v ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro t ht
    by_contra hc
    exact ht ((hzero t hc).2)
  have hmem (q : ℝ → ℝ) (hqS : tsupport q ⊆ tsupport χ)
      (hq : MemLp q 2 (volume.restrict (tsupport χ))) : MemLp q 2 volume := by
    have hi := (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet).mpr hq
    apply hi.ae_eq
    filter_upwards [] with t
    by_cases ht : t ∈ tsupport χ
    · exact indicator_of_mem ht q
    · rw [indicator_of_notMem ht,image_eq_zero_of_notMem_tsupport (fun H ↦ ht (hqS H))]
  have hglob := WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp hW
    (huS.trans hχW) (hvS.trans hχW)
    (hχc.of_isClosed_subset ((isClosed_tsupport u).union (isClosed_tsupport v))
      (union_subset huS hvS)) H.1
  exact ⟨hmem u huS (H.2 _ hχc hχW).1,hmem v hvS (H.2 _ hχc hχW).2,
    hglob,union_subset huS hvS⟩
end SteklovLean.WeakLineCompactChain


/-- info: 'SteklovLean.WeakLineCompactChain.inverse_deriv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineCompactChain.inverse_deriv_mul

/-- info: 'SteklovLean.WeakLineCompactChain.exists_compact_map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineCompactChain.exists_compact_map_bound

/-- info: 'SteklovLean.WeakLineCompactChain.weakLine_comp_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineCompactChain.weakLine_comp_locallyL2

/-- info: 'SteklovLean.WeakLineCompactChain.localized_weak_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineCompactChain.localized_weak_global
