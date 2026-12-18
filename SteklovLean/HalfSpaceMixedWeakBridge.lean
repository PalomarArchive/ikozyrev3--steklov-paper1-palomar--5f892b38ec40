module

public import SteklovLean.WeakMixedDerivativeRecovery
public import SteklovLean.HalfSpaceWeakDifferenceIdentification
public import SteklovLean.HalfSpaceWeakFirstCalculus

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace SteklovLean.HalfSpaceMixedWeakBridge
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstCalculus
local notation "ν" => volume.restrict upperHalfPlane

/-- Transfer a restricted half-plane derivative identity to the existing local
weak interface only on the common interior test domain. -/
theorem interior {V : Set CoordinatePlane} {f g : CoordinatePlane → ℝ} (v : CoordinatePlane)
    (hf : MemLp f 2 ((ν).restrict V)) (hg : MemLp g 2 ((ν).restrict V))
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in V, g x*φ x ∂ν) = -(∫ x in V, f x*fderiv ℝ φ x v ∂ν)) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume f g v (V ∩ openUpperHalfPlane) := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hc hs
    have hsV : tsupport φ ⊆ V := fun x hx ↦ (hs hx).1
    have hsU : tsupport φ ⊆ upperHalfPlane := fun x hx ↦ (show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from (hs hx).2))
    have hzD (x : CoordinatePlane) (hx : x ∉ tsupport φ) : fderiv ℝ φ x v = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y v)
      exact fun hy ↦ hx ((tsupport_fderiv_apply_subset ℝ v) hy)
    have hl : (∫ x in V, g x*φ x ∂ν) = ∫ x, g x*φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsV hy)), mul_zero])]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsU hy)), mul_zero])
    have hr : (∫ x in V, f x*fderiv ℝ φ x v ∂ν) = ∫ x, f x*fderiv ℝ φ x v := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [hzD x (fun hy ↦ hx (hsV hy)), mul_zero])]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [hzD x (fun hy ↦ hx (hsU hy)), mul_zero])
    have hh := he φ (hφ.of_le (by norm_num)) hc hsV
    rw [hl, hr] at hh
    linarith
  · intro K hK hKU
    have hKV : K ⊆ V := fun x hx ↦ (hKU hx).1
    have hKU' : K ⊆ upperHalfPlane := fun x hx ↦ (show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from (hKU hx).2))
    have hfK := hf.restrict K
    have hgK := hg.restrict K
    rw [Measure.restrict_restrict_of_subset hKV, Measure.restrict_restrict_of_subset hKU'] at hfK hgK
    exact ⟨hfK, hgK⟩

/-- Recover the normal derivative of the tangent first reading on the common
interior domain, retaining the supplied H in L2 on the entire boundary region. -/
theorem recover {V : Set CoordinatePlane} {f H : CoordinatePlane → ℝ}
    (J : Fin 2 → CoordinatePlane → ℝ)
    (hf : MemLp f 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (hfirst : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (J i) (coordinateAxis i) openUpperHalfPlane)
    (hH : MemLp H 2 ((ν).restrict V))
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in V, H x*φ x ∂ν) = -(∫ x in V, J 0 x*fderiv ℝ φ x (coordinateAxis 1) ∂ν)) :
    MemLp H 2 ((ν).restrict V) ∧
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume (J 1) H (coordinateAxis 0)
      (V ∩ openUpperHalfPlane) := by
  have hlocal (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume f (J i)
      (coordinateAxis i) (V ∩ openUpperHalfPlane) := by
    refine ⟨fun φ hφ hc hs ↦ hfirst i φ hφ hc (fun x hx ↦ (hs hx).2), ?_⟩
    intro K hK hKU
    have hsub : K ⊆ upperHalfPlane := fun x hx ↦ (show 0 ≤ x 0 from le_of_lt (show 0 < x 0 from (hKU hx).2))
    have hm := Measure.restrict_mono hsub (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hf.mono_measure hm, (hJ i).mono_measure hm⟩
  exact ⟨hH, WeakMixedDerivativeRecovery.recover volume (hlocal 0) (hlocal 1)
    (interior (coordinateAxis 1) ((hJ 0).restrict V) hH he)⟩

end SteklovLean.HalfSpaceMixedWeakBridge

/-- info: 'SteklovLean.HalfSpaceMixedWeakBridge.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMixedWeakBridge.interior

/-- info: 'SteklovLean.HalfSpaceMixedWeakBridge.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceMixedWeakBridge.recover
