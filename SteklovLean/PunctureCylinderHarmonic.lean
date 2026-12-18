module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.LaplacianComposition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Harmonicity under the literal puncture covering exp(-t-iθ) -/
noncomputable section
open Set InnerProductSpace
open scoped ContDiff Laplacian
namespace SteklovLean.PunctureCylinderHarmonic

theorem preimage_disk {T : ℝ} (hT : 0 < T) :
    (fun z : ℂ ↦ Complex.exp (-z)) ⁻¹' {w : ℂ | w ≠ 0 ∧ ‖w‖ < T⁻¹} =
      {z : ℂ | Real.log T < z.re} := by
  ext z
  simp only [mem_preimage, mem_ofPred_eq, Complex.norm_exp, Complex.neg_re, Real.exp_neg]
  rw [inv_lt_inv₀ (Real.exp_pos _) hT, ← Real.log_lt_iff_lt_exp hT]
  exact and_iff_right (Complex.exp_ne_zero (-z))

theorem laplacian_zero_iff {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (Complex.exp (-z))) :
    (Δ (fun w : ℂ ↦ f (Complex.exp (-w)))) z = 0 ↔ (Δ f) (Complex.exp (-z)) = 0 := by
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) z :=
    analyticAt_cexp.comp (analyticAt_id.neg)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
    convert! (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg using 1 <;>
      simp only [Function.comp_def, mul_neg_one]
  change (Δ (f ∘ (fun w : ℂ ↦ Complex.exp (-w)))) z = 0 ↔ _
  rw [LaplacianComposition.laplacian_analytic (g := fun w : ℂ ↦ Complex.exp (-w)) hf ha,
    hd.deriv, mul_eq_zero]
  simp [Complex.exp_ne_zero]

theorem cylinder_laplacian (f : ℂ → ℝ) (z : ℂ) :
    (Δ f) z = fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The half-cylinder covers the whole punctured disk, with no inverse angle chosen. -/
theorem image_half_plane {T : ℝ} (hT : 0 < T) :
    (fun z : ℂ ↦ Complex.exp (-z)) '' {z : ℂ | Real.log T < z.re} =
      {w : ℂ | w ≠ 0 ∧ ‖w‖ < T⁻¹} := by
  apply Subset.antisymm
  · rintro w ⟨z, hz, rfl⟩
    have hmem : z ∈ (fun z : ℂ ↦ Complex.exp (-z)) ⁻¹'
        {w : ℂ | w ≠ 0 ∧ ‖w‖ < T⁻¹} := by rwa [preimage_disk hT]
    exact hmem
  · intro w hw
    have he : Complex.exp (-(-Complex.log w)) = w := by
      rw [neg_neg, Complex.exp_log hw.1]
    refine ⟨-Complex.log w, ?_, he⟩
    have hmem : -Complex.log w ∈ (fun z : ℂ ↦ Complex.exp (-z)) ⁻¹'
        {w : ℂ | w ≠ 0 ∧ ‖w‖ < T⁻¹} := by
      simpa only [mem_preimage, he] using hw
    rwa [preimage_disk hT] at hmem

/-- Composition with the genuine physical inverse covers its entire source. -/
theorem cover_image {M : Type*} [TopologicalSpace M]
    (p : OpenPartialHomeomorph M ℂ) {T : ℝ} (hT : 0 < T)
    (hp : p.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < T⁻¹}) :
    (fun z : ℂ ↦ p.symm (Complex.exp (-z))) '' {z : ℂ | Real.log T < z.re} = p.source := by
  rw [show (fun z : ℂ ↦ p.symm (Complex.exp (-z))) =
    p.symm ∘ (fun z : ℂ ↦ Complex.exp (-z)) from rfl, image_comp, image_half_plane hT,
    ← hp]
  exact p.symm_image_target_eq_source

end SteklovLean.PunctureCylinderHarmonic

/-- info: 'SteklovLean.PunctureCylinderHarmonic.preimage_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderHarmonic.preimage_disk

/-- info: 'SteklovLean.PunctureCylinderHarmonic.laplacian_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderHarmonic.laplacian_zero_iff

/-- info: 'SteklovLean.PunctureCylinderHarmonic.cylinder_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderHarmonic.cylinder_laplacian

/-- info: 'SteklovLean.PunctureCylinderHarmonic.image_half_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderHarmonic.image_half_plane

/-- info: 'SteklovLean.PunctureCylinderHarmonic.cover_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PunctureCylinderHarmonic.cover_image
