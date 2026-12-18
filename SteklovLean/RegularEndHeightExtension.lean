module

public import SteklovLean.RegularEndCoordinateAutomaticAssembly
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Extending a regular-end height without changing its tail

Only exterior regularity of the original height is assumed. A smooth cutoff
of the squared radius makes a global extension, identically zero near the
discarded interior and exactly equal to the original height farther out.
Equality of germs transfers all derivatives and the regular residual bounds.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.RegularEndHeightExtension

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cutoff switches from zero to one between the two squared radii. -/
def radialSwitch (a b : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_radialSwitch (a b : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (radialSwitch (E := E) a b) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const (b ^ 2 - a ^ 2))

omit [InnerProductSpace ℝ E] in
theorem radialSwitch_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : E} (hx : ‖x‖ ≤ a) : radialSwitch a b x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg x]
  · nlinarith

omit [InnerProductSpace ℝ E] in
theorem radialSwitch_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : E} (hx : b ≤ ‖x‖) : radialSwitch a b x = 1 := by
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hden).mpr
  nlinarith

/-- A global representative of an exterior height; no interior regularity
of f is needed because the switch vanishes there. -/
def extendHeight (a b : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  radialSwitch a b x * f x

omit [InnerProductSpace ℝ E] in
theorem extendHeight_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : E → ℝ) {x : E} (hx : ‖x‖ ≤ a) : extendHeight a b f x = 0 := by
  simp [extendHeight, radialSwitch_eq_zero ha hab hx]

omit [InnerProductSpace ℝ E] in
theorem extendHeight_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : E → ℝ) {x : E} (hx : b ≤ ‖x‖) : extendHeight a b f x = f x := by
  simp [extendHeight, radialSwitch_eq_one ha hab hx]

/-- Exterior Cⁿ regularity becomes global Cⁿ regularity after the cutoff.
The inner cutoff radius is strictly larger than the original excluded radius. -/
theorem contDiff_extendHeight {R a b : ℝ} (ha : 0 ≤ a) (hRa : R < a)
    (hab : a < b) {n : ℕ∞} {f : E → ℝ}
    (hf : ContDiffOn ℝ n f {x | R < ‖x‖}) :
    ContDiff ℝ n (extendHeight a b f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : R < ‖x‖
  · exact (contDiff_radialSwitch a b n).contDiffAt.mul
      (hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx))
  · have hxa : ‖x‖ < a := lt_of_le_of_lt (le_of_not_gt hx) hRa
    have heq : extendHeight a b f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxa] with y hy
      exact extendHeight_eq_zero ha hab f hy.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

omit [InnerProductSpace ℝ E] in
/-- On the open smaller end, the extension and the original height have
the same germ, not just the same point value. -/
theorem extendHeight_eventuallyEq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : E → ℝ) {x : E} (hx : b < ‖x‖) :
    extendHeight a b f =ᶠ[𝓝 x] f := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact extendHeight_eq ha hab f hy.le

theorem fderiv_extendHeight {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : E → ℝ) {x : E} (hx : b < ‖x‖) :
    fderiv ℝ (extendHeight a b f) x = fderiv ℝ f x :=
  (extendHeight_eventuallyEq ha hab f hx).fderiv_eq

theorem iteratedFDeriv_extendHeight {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : E → ℝ) {x : E} (hx : b < ‖x‖) (k : ℕ) :
    iteratedFDeriv ℝ k (extendHeight a b f) x = iteratedFDeriv ℝ k f x :=
  ((extendHeight_eventuallyEq ha hab f hx).iteratedFDeriv ℝ k).eq_of_nhds

/-- An arbitrary larger end admits a globally regular extension preserving
the original height and all its iterated derivatives there. -/
theorem exists_global_extension {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    {n : ℕ∞} {f : E → ℝ} (hf : ContDiffOn ℝ n f {x | R < ‖x‖}) :
    ∃ g : E → ℝ, ContDiff ℝ n g ∧
      (∀ x, S ≤ ‖x‖ → g x = f x) ∧
      (∀ x, S < ‖x‖ → ∀ k : ℕ, iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k f x) := by
  have ha : 0 ≤ (R + S) / 2 := by linarith
  have hRa : R < (R + S) / 2 := by linarith
  have haS : (R + S) / 2 < S := by linarith
  exact ⟨extendHeight ((R + S) / 2) S f, contDiff_extendHeight ha hRa haS hf,
    fun _ hx ↦ extendHeight_eq ha haS f hx,
    fun _ hx k ↦ iteratedFDeriv_extendHeight ha haS f hx k⟩

end Extension

open RegularEndGraph

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- The literal regular residual retains its germ after extension. -/
theorem residual_extendHeight_eventuallyEq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : GraphBase → ℝ) (A B : ℝ) (C : ℝ × ℝ) {x : GraphBase} (hx : b < ‖x‖) :
    cartesianRegularResidual (extendHeight a b f) A B C =ᶠ[𝓝 x]
      cartesianRegularResidual f A B C := by
  filter_upwards [extendHeight_eventuallyEq ha hab f hx] with y hy
  simp only [cartesianRegularResidual, hy]

theorem residual_iteratedFDeriv_extendHeight {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (f : GraphBase → ℝ) (A B : ℝ) (C : ℝ × ℝ) {x : GraphBase} (hx : b < ‖x‖) (k : ℕ) :
    iteratedFDeriv ℝ k (cartesianRegularResidual (extendHeight a b f) A B C) x =
      iteratedFDeriv ℝ k (cartesianRegularResidual f A B C) x :=
  ((residual_extendHeight_eventuallyEq ha hab f A B C hx).iteratedFDeriv ℝ k).eq_of_nhds

/-- A regular height smooth only on the original exterior admits a global
C² extension on any smaller end. The exact constants in the value residual,
second residual derivative and slope bounds are retained. The last slot has
precisely the cylindrical form consumed by C2RegularGraphEndDatum. -/
theorem exists_global_regular_height
    {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    {f : GraphBase → ℝ} (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖})
    (A B : ℝ) (C : ℝ × ℝ) (A₀ A₂ Cslope : ℝ)
    (hvalue : ∀ x : exteriorBase R,
      |cartesianRegularResidual f A B C x.1| ≤ A₀ / ‖(x : GraphBase)‖ ^ 2)
    (hsecond : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f A B C) x.1 m| ≤
        A₂ * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4)
    (hslope : ∀ x : exteriorBase R, ‖fderiv ℝ f x.1‖ ≤ Cslope) :
    ∃ g : GraphBase → ℝ, ContDiff ℝ 2 g ∧
      (∀ x, S ≤ ‖x‖ → g x = f x) ∧
      (∀ x : exteriorBase S,
        |cartesianRegularResidual g A B C x.1| ≤ A₀ / ‖(x : GraphBase)‖ ^ 2) ∧
      (∀ x : exteriorBase S, ∀ m : Fin 2 → GraphBase,
        |iteratedFDeriv ℝ 2 (cartesianRegularResidual g A B C) x.1 m| ≤
          A₂ * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4) ∧
      (∀ p : HuberOssermanGraphCarrier.exteriorCylinderDomain S,
        ‖fderiv ℝ g (HuberOssermanGraphCarrier.exteriorBaseCylinderMap
          (lt_trans hR hRS) p : GraphBase)‖ ≤ Cslope) := by
  have ha : 0 ≤ (R + S) / 2 := by linarith
  have hRa : R < (R + S) / 2 := by linarith
  have haS : (R + S) / 2 < S := by linarith
  refine ⟨extendHeight ((R + S) / 2) S f, contDiff_extendHeight ha hRa haS hf,
    fun _ hx ↦ extendHeight_eq ha haS f hx, ?_, ?_, ?_⟩
  · intro x
    have heq := (residual_extendHeight_eventuallyEq ha haS f A B C x.2).eq_of_nhds
    rw [heq]
    exact hvalue ⟨x.1, lt_trans hRS x.2⟩
  · intro x m
    rw [residual_iteratedFDeriv_extendHeight ha haS f A B C x.2 2]
    exact hsecond ⟨x.1, lt_trans hRS x.2⟩ m
  · intro p
    let x := HuberOssermanGraphCarrier.exteriorBaseCylinderMap (lt_trans hR hRS) p
    change ‖fderiv ℝ (extendHeight ((R + S) / 2) S f) (x : GraphBase)‖ ≤ Cslope
    rw [fderiv_extendHeight ha haS f x.2]
    exact hslope ⟨x.1, lt_trans hRS x.2⟩

end SteklovLean.RegularEndHeightExtension

/-- info: 'SteklovLean.RegularEndHeightExtension.radialSwitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.radialSwitch

/-- info: 'SteklovLean.RegularEndHeightExtension.contDiff_radialSwitch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.contDiff_radialSwitch

/-- info: 'SteklovLean.RegularEndHeightExtension.radialSwitch_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.radialSwitch_eq_zero

/-- info: 'SteklovLean.RegularEndHeightExtension.radialSwitch_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.radialSwitch_eq_one

/-- info: 'SteklovLean.RegularEndHeightExtension.extendHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.extendHeight

/-- info: 'SteklovLean.RegularEndHeightExtension.extendHeight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.extendHeight_eq_zero

/-- info: 'SteklovLean.RegularEndHeightExtension.extendHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.extendHeight_eq

/-- info: 'SteklovLean.RegularEndHeightExtension.contDiff_extendHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.contDiff_extendHeight

/-- info: 'SteklovLean.RegularEndHeightExtension.extendHeight_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.extendHeight_eventuallyEq

/-- info: 'SteklovLean.RegularEndHeightExtension.fderiv_extendHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.fderiv_extendHeight

/-- info: 'SteklovLean.RegularEndHeightExtension.iteratedFDeriv_extendHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.iteratedFDeriv_extendHeight

/-- info: 'SteklovLean.RegularEndHeightExtension.exists_global_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.exists_global_extension

/-- info: 'SteklovLean.RegularEndHeightExtension.residual_extendHeight_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.residual_extendHeight_eventuallyEq

/-- info: 'SteklovLean.RegularEndHeightExtension.residual_iteratedFDeriv_extendHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.residual_iteratedFDeriv_extendHeight

/-- info: 'SteklovLean.RegularEndHeightExtension.exists_global_regular_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHeightExtension.exists_global_regular_height
