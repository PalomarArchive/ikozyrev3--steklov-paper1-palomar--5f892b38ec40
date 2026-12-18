module

public import SteklovLean.HalfSpaceWeakDifferenceIdentification

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SteklovLean.HalfSpaceCompactReadingL1
open HalfSpaceW22Extension
local notation "ν" => volume.restrict upperHalfPlane

/-- A compactly supported actual half-plane L2 reading is integrable. No
continuity of the reading is required. -/
theorem integrable {f : CoordinatePlane → ℝ} (hc : HasCompactSupport f)
    (hf : MemLp f 2 ν) : Integrable f ν := by
  let : IsFiniteMeasure ((ν).restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have hi : IntegrableOn f (tsupport f) ν :=
    (hf.restrict (tsupport f)).integrable (by norm_num)
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)

/-- The full localized first Leibniz reading has compact support and is L1
whenever its actual half-plane L2 membership has been proved. -/
theorem reading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₜ CoordinatePlane) (χ : E → ℝ) (hc : HasCompactSupport χ)
    (h : E → ℝ) (v : E) (f : CoordinatePlane → ℝ)
    (hL : MemLp (fun x ↦ χ (T.symm x)*h (T.symm x)+fderiv ℝ χ (T.symm x) v*f x) 2 ν) :
    HasCompactSupport (fun x ↦ χ (T.symm x)*h (T.symm x)+fderiv ℝ χ (T.symm x) v*f x) ∧
    Integrable (fun x ↦ χ (T.symm x)*h (T.symm x)+fderiv ℝ χ (T.symm x) v*f x) ν := by
  have h1 : HasCompactSupport (fun x ↦ χ (T.symm x)*h (T.symm x)) :=
    (hc.comp_homeomorph T.symm).mul_right
  have h2 : HasCompactSupport (fun x ↦ fderiv ℝ χ (T.symm x) v*f x) :=
    ((hc.fderiv_apply ℝ v).comp_homeomorph T.symm).mul_right
  have hs := h1.add h2
  exact ⟨hs, integrable hs hL⟩

end SteklovLean.HalfSpaceCompactReadingL1

/-- info: 'SteklovLean.HalfSpaceCompactReadingL1.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCompactReadingL1.integrable

/-- info: 'SteklovLean.HalfSpaceCompactReadingL1.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCompactReadingL1.reading
