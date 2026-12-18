module

public import SteklovLean.HalfSpaceTraceLocality
public import SteklovLean.WeakSecondSymmetry

@[expose] public section

/-! # The tangential Green trace is the weak derivative of the value trace

This uses the two actual Green identities and symmetry of the weak Hessian.
It applies to arbitrary upper-half-plane Green data, including the canonical
Robin fields. No Dirichlet-domain membership or new trace is assumed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceGreenTangentialTrace
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTraceLocality
open WeakDeriv

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Symmetry follows from the genuine weak extension, rather than being
an extra condition on the supplied Green carrier. -/
theorem second_symm (Q : UpperGreenW22Data f g h) (i j : Fin 2) :
    h i j =ᵐ[volume.restrict upperHalfPlane] h j i := by
  let W := Q.toWholePlaneWeakW22
  have H (i j : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 volume
      W.value (W.first i) (W.second i j) (coordinateAxis i) (coordinateAxis j) univ := by
    refine ⟨⟨fun φ hφ hc _ ↦ W.weak_first i φ hφ hc,
      fun φ hφ hc _ ↦ W.weak_second i j φ hφ hc⟩, ?_⟩
    intro K _ _
    exact ⟨W.value_memLp.restrict K, (W.first_memLp i).restrict K,
      (W.second_memLp i j).restrict K⟩
  have he := WeakSecondSymmetry.mixed volume isOpen_univ (H i j) (H j i)
  filter_upwards [he.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_upperHalfPlane] with x hx hxu
  have hx' := hx (mem_univ x)
  change extendSecondJet h i j x = extendSecondJet h j i x at hx'
  simpa only [extendSecondJet_eq_on_upper h i j hxu,
    extendSecondJet_eq_on_upper h j i hxu] using hx'

/-- Tangential integration by parts on the boundary, derived from the
normal and tangential bulk Green identities for the SAME fields. -/
theorem boundary_tangential_green (Q : UpperGreenW22Data f g h)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    boundaryPairing Q.valueTrace (fun x ↦ fderiv ℝ φ x (coordinateAxis 1)) =
      -boundaryPairing (Q.firstTrace 1) φ := by
  have h01 := Q.firstGreen 0 (fun x ↦ fderiv ℝ φ x (coordinateAxis 1))
    (EuclideanClosable.contDiff_fderiv_apply hφ _) (hc.fderiv_apply ℝ _)
  have h10 := Q.firstGreen 1 (fun x ↦ fderiv ℝ φ x (coordinateAxis 0))
    (EuclideanClosable.contDiff_fderiv_apply hφ _) (hc.fderiv_apply ℝ _)
  have hg01 := Q.secondGreen 0 1 φ hφ hc
  have hg10 := Q.secondGreen 1 0 φ hφ hc
  have hh : (∫ x, h 0 1 x * φ x ∂volume.restrict upperHalfPlane) =
      ∫ x, h 1 0 x * φ x ∂volume.restrict upperHalfPlane :=
    integral_congr_ae ((second_symm Q 0 1).mul (EventuallyEq.rfl))
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_zero,
    zero_sub] at h01 h10 hg01 hg10
  simp_rw [WeakMixedDerivativeRecovery.test_commute φ hφ (coordinateAxis 1)
    (coordinateAxis 0)] at h01
  linarith only [h01, h10, hg01, hg10, hh]

private theorem boundaryLift_tangential {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    fderiv ℝ (boundaryLift η) (boundaryPoint t) (coordinateAxis 1) = fderiv ℝ η t 1 := by
  have hp : HasDerivAt boundaryPoint (coordinateAxis 1) t := by
    have he : boundaryPoint = fun s : ℝ ↦ s • coordinateAxis 1 := by
      funext s i
      fin_cases i <;> simp [boundaryPoint, coordinateAxis_apply]
    rw [he]
    simpa using (hasDerivAt_id t).smul_const (coordinateAxis 1)
  have hd := ((boundaryLift_contDiff hη).differentiable (by simp)
    (boundaryPoint t)).hasFDerivAt.comp_hasDerivAt t hp
  have he : boundaryLift η ∘ boundaryPoint = η := funext (boundaryLift_boundary η)
  have hh := hd.deriv
  rw [he] at hh
  exact hh.symm

/-- The original tangential first trace is the actual global weak line
derivative of the original value trace. Both are already genuine L2 fields. -/
theorem weakLine (Q : UpperGreenW22Data f g h) :
    HasWeakLineDerivAtOnLocallyL2 volume Q.valueTrace (Q.firstTrace 1) 1 univ := by
  refine ⟨?_, fun K _ _ ↦ ⟨Q.valueTrace_memLp.restrict K,
    (Q.firstTrace_memLp 1).restrict K⟩⟩
  intro η hη hc _
  have he := boundary_tangential_green Q (boundaryLift η)
    (boundaryLift_contDiff hη) (boundaryLift_hasCompactSupport hc)
  simpa only [boundaryPairing, boundaryLift_tangential hη,
    boundaryLift_boundary] using he

/-- A zero value trace forces the tangential first trace to vanish.  This is
the uniqueness of the weak line derivative of the zero boundary function,
not an additional Dirichlet compatibility assumption. -/
theorem firstTrace_one_eq_zero_of_valueTrace_eq_zero
    (Q : UpperGreenW22Data f g h)
    (hvalue : Q.valueTrace =ᵐ[volume] (0 : ℝ → ℝ)) :
    Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
  have hweak := weakLine Q
  have hzeroValue : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ)
      (Q.firstTrace 1) 1 univ :=
    hweak.congr_ae_on
      (hvalue.mono fun t ht _ ↦ ht)
      (.of_forall fun _ _ ↦ rfl)
  have hzero : HasWeakLineDerivAtOnLocallyL2 volume (0 : ℝ → ℝ)
      (0 : ℝ → ℝ) 1 univ :=
    ⟨(hasWeakLineDerivAt_const (μ := volume) 0 (1 : ℝ)).toOn,
      fun _ _ _ ↦ ⟨MemLp.zero, MemLp.zero⟩⟩
  have hu := hzeroValue.unique_on isOpen_univ hzero
  filter_upwards [hu] with t ht
  exact ht (mem_univ t)

end SteklovLean.HalfSpaceGreenTangentialTrace

/-- info: 'SteklovLean.HalfSpaceGreenTangentialTrace.second_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenTangentialTrace.second_symm

/-- info: 'SteklovLean.HalfSpaceGreenTangentialTrace.boundary_tangential_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenTangentialTrace.boundary_tangential_green

/-- info: 'SteklovLean.HalfSpaceGreenTangentialTrace.weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenTangentialTrace.weakLine

/-- info: 'SteklovLean.HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
