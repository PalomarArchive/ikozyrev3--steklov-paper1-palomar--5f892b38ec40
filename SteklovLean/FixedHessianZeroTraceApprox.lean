module

public import SteklovLean.FixedHessianZeroTraceGreenPatch
public import SteklovLean.HalfSpaceGreenCompactCutoff
public import SteklovLean.HalfSpaceGreenTangentialTrace
public import SteklovLean.HalfSpaceDirichletOddExtension
public import SteklovLean.WholePlaneWeakW22Elliptic
public import SteklovLean.OddSmoothApproximation

public import SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox
public import SteklovLean.HalfSpaceTraceLocality

@[expose] public section

/-! # Compact continuous boundary approximations from fixed H² packets

Retain the weak derivatives, genuine zero trace, and local physical gradient
reading of the continuous representative constructed by odd reflection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace SteklovLean.FixedHessianZeroTraceApprox

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceGreenMultiplier HalfSpaceDirichletOddExtension
open OddSmoothApproximation WholePlaneWeakW22Elliptic WeakDeriv
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open VariableEllipticWeakJetState

/-- A local fixed-Hessian zero-trace packet gives a compact continuous scalar
with a genuine H² approximation and zero value trace. Its gradient agrees
literally with the input field on an open neighborhood of the base point;
the scalar agrees there almost everywhere. -/
theorem exists_local_continuous_zero_trace_approx
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z : CoordinatePlane} {s : ℝ}
    (hs : 0 < s) (hH2 : OriginalCenteredFixedHessian.OnBall v J z s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn
      v (fun _ ↦ 0) z s) :
    ∃ (U : Set CoordinatePlane) (w : CoordinatePlane → ℝ)
      (g : Fin 2 → CoordinatePlane → ℝ)
      (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
      (base : InteriorApprox w g h),
      IsOpen U ∧ z ∈ U ∧ Continuous w ∧ HasCompactSupport w ∧
      (∀ᵐ x ∂(volume : Measure CoordinatePlane),
        x ∈ U ∩ upperHalfPlane → w x = v x) ∧
      (∀ x ∈ U ∩ upperHalfPlane, ∀ i, g i x = J i x) ∧
      valueTrace base =ᵐ[volume] (0 : ℝ → ℝ) ∧
      (∀ y, y 0 = 0 → w y = 0) ∧
      ∃ K : Set CoordinatePlane, IsCompact K ∧
        ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
          oddExtendValue (g 1) x = 0 ∧
            ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0 := by
  classical
  obtain ⟨χ, O, hχ, hχc, hχs, hO, hzO, hOs, hχone, hgreen⟩ :=
    FixedHessianZeroTraceGreenPatch.exists_green hs hH2 htrace
  obtain ⟨H, Q, hq, hr, hvalue⟩ := hgreen
  obtain ⟨a, _D, ha, hac, haO, haone, _harange, _hD, _hderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := z)) hO
      (singleton_subset_iff.mpr hzO)
  let U : Set CoordinatePlane := interior {x | a x = 1} ∩ O
  have hU : IsOpen U := isOpen_interior.inter hO
  have hzU : z ∈ U := by
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, hzO⟩
    change ∀ᶠ x in 𝓝 z, a x = 1
    exact haone z (mem_singleton z)
  let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
  let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
    (coordinateAxis i) (coordinateAxis j)
  let R := HalfSpaceGreenCompactCutoff.of_compact Q a ha hac
  have hRvalue : R.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hvalue] with t ht
    change a (boundaryPoint t) * Q.valueTrace t = 0
    by_cases hto : boundaryPoint t ∈ O
    · rw [ht hto, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hto (haO hm)), zero_mul]
  have hweak := HalfSpaceGreenTangentialTrace.weakLine R
  have hzeroValue : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ)
      (R.firstTrace 1) 1 univ :=
    hweak.congr_ae_on
      (hRvalue.mono fun t ht _ ↦ ht)
      (.of_forall fun _ _ ↦ rfl)
  have hzero : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ)
      (0 : ℝ → ℝ) 1 univ :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (1 : ℝ)).toOn,
      fun _ _ _ ↦ ⟨MemLp.zero, MemLp.zero⟩⟩
  have hRtangent : R.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
    have hu := hzeroValue.unique_on isOpen_univ hzero
    filter_upwards [hu] with t ht
    exact ht (mem_univ t)
  let W := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    R hRvalue hRtangent
  have hsupp := HalfSpaceGreenCompactCutoff.support a
    (fun x ↦ χ x * v x) q r
  have hslots : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ tsupport a →
      mulValue a (fun y ↦ χ y * v y) x = 0 ∧
        (∀ i, mulFirst a (fun y ↦ χ y * v y) q i x = 0) ∧
        ∀ i j, mulSecond a (fun y ↦ χ y * v y) q r i j x = 0 := by
    apply Filter.Eventually.of_forall
    intro x hx
    exact ⟨image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp.1 hm)),
      fun i ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp.2.1 i hm)),
      fun i j ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp.2.2 i j hm))⟩
  have hWslots : ∀ᵐ x ∂(volume : Measure CoordinatePlane),
      x ∉ oddReflectedSupport (tsupport a) →
        W.value x = 0 ∧ (∀ i, W.first i x = 0) ∧
          ∀ i j, W.second i j x = 0 :=
    HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside
      R hRvalue hRtangent hslots
  have hcompact : IsCompact (oddReflectedSupport (tsupport a)) :=
    oddReflectedSupport_compact hac
  obtain ⟨w, hw, hwc, _hws, hweq⟩ :=
    exists_continuous_compact_representative_of_coordinate_compact_support
      W hcompact hWslots
  have hlocal : ∀ᵐ x ∂(volume : Measure CoordinatePlane),
      x ∈ U ∩ upperHalfPlane → w x = v x := by
    filter_upwards [hweq] with x hx hxU
    have ha1 : a x = 1 := by
      exact (show x ∈ {y | a y = 1} from interior_subset hxU.1.1)
    have hχ1 : χ x = 1 := hχone x hxU.1.2
    have hupper :=
      HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
        R hRvalue hRtangent hxU.2
    calc
      w x = W.value x := hx.symm
      _ = mulValue a (fun y ↦ χ y * v y) x := hupper.1
      _ = v x := by simp [mulValue, ha1, hχ1]
  let state : GlobalWeakH2State volume coordinateAxis :=
    ⟨w, W.first, W.second, W.value_memLp.ae_eq hweq,
      W.first_memLp, W.second_memLp,
      fun i ↦ (W.weak_first i).congr hweq Filter.EventuallyEq.rfl,
      W.weak_second⟩
  let base := HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox state hwc
  have hvalueEq : w =ᵐ[volume.restrict upperHalfPlane]
      mulValue a (fun y ↦ χ y * v y) := by
    filter_upwards [ae_restrict_of_ae hweq,
      ae_restrict_mem measurableSet_upperHalfPlane] with x hx hxU
    exact hx.symm.trans
      (UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
        R hRvalue hRtangent hxU).1
  have hgradientEq : ∀ i, W.first i =ᵐ[volume.restrict upperHalfPlane]
      mulFirst a (fun y ↦ χ y * v y) q i := by
    intro i
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hxU
    exact (UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
      R hRvalue hRtangent hxU).2.1 i
  have hbaseTrace : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ) := by
    have he := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      (toUpperGreenW22Data base).valueTrace_memLp R.valueTrace_memLp
      (fun φ hφ hc ↦ by
        simpa only [ite_true] using (toUpperGreenW22Data base).firstGreen 0 φ hφ hc)
      (fun φ hφ hc ↦ by simpa only [ite_true] using R.firstGreen 0 φ hφ hc)
      (U := univ) isOpen_univ
      (hvalueEq.mono fun x hx _ ↦ hx)
      ((hgradientEq 0).mono fun x hx _ ↦ hx)
    filter_upwards [he, hRvalue] with t ht htzero
    exact (ht (mem_univ _)).trans htzero
  have hgradientLocal : ∀ x ∈ U ∩ upperHalfPlane, ∀ i, W.first i x = J i x := by
    intro x hx i
    have ha1 : a x = 1 :=
      (show x ∈ {y | a y = 1} from interior_subset hx.1.1)
    have hχ1 : χ x = 1 := hχone x hx.1.2
    have haNear : a =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      mem_interior_iff_mem_nhds.mp hx.1.1
    have hχNear : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hO.mem_nhds hx.1.2] with y hy
      exact hχone y hy
    have hda : fderiv ℝ a x = 0 := by
      rw [haNear.fderiv_eq]
      simp
    have hdχ : fderiv ℝ χ x = 0 := by
      rw [hχNear.fderiv_eq]
      simp
    have he := (UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
      R hRvalue hRtangent hx.2).2.1 i
    simpa [mulFirst, q, LocalWeakSecondCutoff.first, ha1, hχ1, hda, hdχ] using he
  have hboundary : ∀ y, y 0 = 0 → w y = 0 := by
    intro y hy
    apply continuous_ae_oddExtendValue_zero_on_boundary hw
      (f := mulValue a (fun x ↦ χ x * v x)) (x := y) ?_ hy
    simpa only [W, UpperGreenW22Data.toOddWholePlaneWeakW22, oddExtendValue] using hweq
  refine ⟨U, w, W.first, W.second, base, hU, hzU, hw, hwc,
    hlocal, hgradientLocal, hbaseTrace, hboundary,
    oddReflectedSupport (oddReflectedSupport (tsupport a)),
    oddReflectedSupport_compact hcompact, ?_⟩
  have hgzero := oddJetExtension_zero_ae_outside 0
    (hWslots.mono fun x hx hnot ↦ (hx hnot).2.1 1)
  have hhzero := ae_all_iff.mpr fun j : Fin 2 ↦
    oddJetExtension_zero_ae_outside (normalMultiplicity₁ j)
      (hWslots.mono fun x hx hnot ↦ (hx hnot).2.2 1 j)
  filter_upwards [hgzero, hhzero] with x hx hxj hnot
  exact ⟨hx hnot, fun j ↦ hxj j hnot⟩

end SteklovLean.FixedHessianZeroTraceApprox

/-- info: 'SteklovLean.FixedHessianZeroTraceApprox.exists_local_continuous_zero_trace_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianZeroTraceApprox.exists_local_continuous_zero_trace_approx
