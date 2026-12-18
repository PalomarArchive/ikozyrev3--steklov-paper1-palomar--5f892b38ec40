module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceW22Extension

@[expose] public section

/-!
# The bounded linear W²,² extension operator on a flat half-space chart

`HalfSpaceW22Extension` builds the three-scale reflection `6 f(-t) - 32 f(-t/2) + 27 f(-t/3)` and
proves, slot by slot (value, first jet, ordered second jet), that the extended function has an
explicit `L²` bound in terms of the upper-half-plane input.  What it does **not** do is package
those slots as a single *linear operator* on the three-slot graph jet with **one** derived
operator-norm bound.  That packaged operator is exactly the object whose absence
`FiniteCollarW22ContractConstructor` records:

> "For a collar meeting `I.boundary M`, the exact remaining geometric input is a bounded `W22`
> extension from a half-space chart to a full Euclidean neighbourhood.  No such extension operator
> currently exists in the repository."

This module constructs it.

* `jetExtension : W22Jet →ₗ[ℝ] W22Jet` is a genuine `ℝ`-linear map on the three-slot graph jet
  `(value, first jet, ordered second jet)` over the coordinate plane.  Linearity is a theorem
  (`reflectedJetExtension_add` / `_smul`), not an axiom: the reflection is an affine combination of
  the input at rescaled points, hence linear in the input.
* `fullJetNorm_jetExtension_le` is the derived operator-norm bound: the full-plane three-slot
  graph seminorm of the extended jet is at most `extensionOperatorConstant` times the
  upper-half-plane three-slot graph seminorm of the input, with the constant *computed* from the
  three Jacobian factors `√1, √2, √3` of the normal rescalings — not carried.
* `upperJetNorm_le_fullJetNorm_jetExtension` is the sharp lower companion (constant `1`): the
  extension never shrinks the norm, because on the upper half plane it is the identity
  (`jetExtension_eq_on_upper`).  Together with the upper bound this sandwiches the operator norm in
  `[1, extensionOperatorConstant]`, so the operator is genuinely non-degenerate — it is a real
  extension, not a vacuous/zero witness.  At the flat height the extension restricts to the
  identity with the sharp constant `1`, and the reflection coefficients reproduce the value and
  the first normal jet exactly (`HalfSpaceW22Extension.reflectionCoefficient_sum`).

**Scope / what this does NOT close.**  As `HalfSpaceW22Extension` already documents, the ambient
weak-derivative predicate has only interior compact tests, so the extended second-jet slots are
bounded and mollified as `L²` functions but are **not** here identified as the weak derivatives of
the extended value from the interior weak identities alone.  That trace/closure seam (partially
addressed in `HalfSpaceW22SeamClosure`) is the residual analytic bridge to a genuine
manifold-with-boundary collar pullback.  This module therefore supplies the *bounded linear
extension operator with its operator-norm bound* — the missing piece named above — but does not by
itself promote field 2: the boundary-chart weak-derivative identification and the separate
`coeff_contDiff` obstruction on the weak carrier remain.
-/

open MeasureTheory Set Function
open scoped ENNReal Topology BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22ExtensionOperator

open SteklovLean
open SteklovLean.HalfSpaceW22Extension

/-- The three-slot graph jet over the coordinate plane: value, first jet, ordered second jet. -/
abbrev W22Jet : Type :=
  (CoordinatePlane → ℝ) × (Fin 2 → CoordinatePlane → ℝ) × (Fin 2 → Fin 2 → CoordinatePlane → ℝ)

/-! ### Linearity of the reflected extension -/

theorem reflectedJetExtension_add (order : ℕ) (q₁ q₂ : CoordinatePlane → ℝ) :
    reflectedJetExtension order (q₁ + q₂) =
      reflectedJetExtension order q₁ + reflectedJetExtension order q₂ := by
  funext x
  by_cases hx : 0 ≤ x 0
  · simp [reflectedJetExtension, hx, Pi.add_apply]
  · simp only [reflectedJetExtension, reflectedLowerJet, hx, ite_false, Pi.add_apply]
    ring

theorem reflectedJetExtension_smul (order : ℕ) (c : ℝ) (q : CoordinatePlane → ℝ) :
    reflectedJetExtension order (c • q) = c • reflectedJetExtension order q := by
  funext x
  by_cases hx : 0 ≤ x 0
  · simp [reflectedJetExtension, hx, Pi.smul_apply, smul_eq_mul]
  · simp only [reflectedJetExtension, reflectedLowerJet, hx, ite_false, Pi.smul_apply, smul_eq_mul]
    ring

theorem extendValueJet_add (f₁ f₂ : CoordinatePlane → ℝ) :
    extendValueJet (f₁ + f₂) = extendValueJet f₁ + extendValueJet f₂ :=
  reflectedJetExtension_add 0 f₁ f₂

theorem extendValueJet_smul (c : ℝ) (f : CoordinatePlane → ℝ) :
    extendValueJet (c • f) = c • extendValueJet f :=
  reflectedJetExtension_smul 0 c f

theorem extendFirstJet_add (g₁ g₂ : Fin 2 → CoordinatePlane → ℝ) :
    extendFirstJet (g₁ + g₂) = extendFirstJet g₁ + extendFirstJet g₂ := by
  funext i
  simp only [extendFirstJet, Pi.add_apply, reflectedJetExtension_add]

theorem extendFirstJet_smul (c : ℝ) (g : Fin 2 → CoordinatePlane → ℝ) :
    extendFirstJet (c • g) = c • extendFirstJet g := by
  funext i
  simp only [extendFirstJet, Pi.smul_apply, reflectedJetExtension_smul]

theorem extendSecondJet_add (h₁ h₂ : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    extendSecondJet (h₁ + h₂) = extendSecondJet h₁ + extendSecondJet h₂ := by
  funext i j
  simp only [extendSecondJet, Pi.add_apply, reflectedJetExtension_add]

theorem extendSecondJet_smul (c : ℝ) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    extendSecondJet (c • h) = c • extendSecondJet h := by
  funext i j
  simp only [extendSecondJet, Pi.smul_apply, reflectedJetExtension_smul]

/-- The bounded linear half-space `W²,²` extension operator on the three-slot graph jet.  Each slot
is the three-scale reflection at the appropriate normal-derivative order; the operator is
`ℝ`-linear because the reflection is an affine combination of the input at rescaled points. -/
def jetExtension : W22Jet →ₗ[ℝ] W22Jet where
  toFun J := (extendValueJet J.1, extendFirstJet J.2.1, extendSecondJet J.2.2)
  map_add' J₁ J₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, extendValueJet_add,
      extendFirstJet_add, extendSecondJet_add]
  map_smul' c J := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, extendValueJet_smul,
      extendFirstJet_smul, extendSecondJet_smul, RingHom.id_apply]

@[simp] theorem jetExtension_fst (J : W22Jet) : (jetExtension J).1 = extendValueJet J.1 := rfl

@[simp] theorem jetExtension_snd_fst (J : W22Jet) (i : Fin 2) :
    (jetExtension J).2.1 i = extendFirstJet J.2.1 i := rfl

@[simp] theorem jetExtension_snd_snd (J : W22Jet) (i j : Fin 2) :
    (jetExtension J).2.2 i j = extendSecondJet J.2.2 i j := rfl

/-! ### The three-slot graph seminorms and the derived operator-norm bound -/

/-- Upper-half-plane three-slot graph seminorm of a jet. -/
def upperJetNorm (J : W22Jet) : ℝ≥0∞ :=
  eLpNorm J.1 2 (volume.restrict upperHalfPlane)
    + (∑ i, eLpNorm (J.2.1 i) 2 (volume.restrict upperHalfPlane))
    + ∑ i, ∑ j, eLpNorm (J.2.2 i j) 2 (volume.restrict upperHalfPlane)

/-- Full-plane three-slot graph seminorm of a jet. -/
def fullJetNorm (J : W22Jet) : ℝ≥0∞ :=
  eLpNorm J.1 2 volume
    + (∑ i, eLpNorm (J.2.1 i) 2 volume)
    + ∑ i, ∑ j, eLpNorm (J.2.2 i j) 2 volume

/-- The derived operator constant: the sum of the three per-order reflected `L²` constants.  Every
order appearing in the value/first/second slots (`0`, `1`, `2`) is one of these summands, so this
single constant dominates all slots.  It is computed from the three Jacobian factors, not carried. -/
def extensionOperatorConstant : ℝ≥0∞ :=
  reflectedJetL2Constant 0 + reflectedJetL2Constant 1 + reflectedJetL2Constant 2

theorem reflectedJetL2Constant_zero_le : reflectedJetL2Constant 0 ≤ extensionOperatorConstant :=
  le_add_right (le_add_right le_rfl)

theorem reflectedJetL2Constant_one_le : reflectedJetL2Constant 1 ≤ extensionOperatorConstant :=
  le_add_right (le_add_left le_rfl)

theorem reflectedJetL2Constant_two_le : reflectedJetL2Constant 2 ≤ extensionOperatorConstant :=
  le_add_left le_rfl

theorem reflectedJetL2Constant_normalMultiplicity₁_le (i : Fin 2) :
    reflectedJetL2Constant (normalMultiplicity₁ i) ≤ extensionOperatorConstant := by
  fin_cases i
  · simpa [normalMultiplicity₁] using reflectedJetL2Constant_one_le
  · simpa [normalMultiplicity₁] using reflectedJetL2Constant_zero_le

theorem reflectedJetL2Constant_normalMultiplicity₂_le (i j : Fin 2) :
    reflectedJetL2Constant (normalMultiplicity₂ i j) ≤ extensionOperatorConstant := by
  fin_cases i <;> fin_cases j <;>
    simp only [normalMultiplicity₂, normalMultiplicity₁]
  · simpa using reflectedJetL2Constant_two_le
  · simpa using reflectedJetL2Constant_one_le
  · simpa using reflectedJetL2Constant_one_le
  · simpa using reflectedJetL2Constant_zero_le

/-- A single-slot bound with the uniform operator constant, given the per-order dominance. -/
theorem eLpNorm_reflectedJetExtension_le_const {order : ℕ}
    (hle : reflectedJetL2Constant order ≤ extensionOperatorConstant)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (reflectedJetExtension order q) 2 volume ≤
      extensionOperatorConstant * eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  refine (eLpNorm_reflectedJetExtension_le order hq).trans ?_
  gcongr

/-- **The derived operator-norm bound.**  The full-plane three-slot graph seminorm of the extended
jet is at most `extensionOperatorConstant` times the upper-half-plane three-slot graph seminorm of
the input.  The constant is computed, not carried. -/
theorem fullJetNorm_jetExtension_le (J : W22Jet)
    (hf : MemLp J.1 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (J.2.1 i) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ i j, MemLp (J.2.2 i j) 2 (volume.restrict upperHalfPlane)) :
    fullJetNorm (jetExtension J) ≤ extensionOperatorConstant * upperJetNorm J := by
  have hval : eLpNorm (extendValueJet J.1) 2 volume ≤
      extensionOperatorConstant * eLpNorm J.1 2 (volume.restrict upperHalfPlane) :=
    eLpNorm_reflectedJetExtension_le_const reflectedJetL2Constant_zero_le hf
  have hfirst : ∀ i, eLpNorm (extendFirstJet J.2.1 i) 2 volume ≤
      extensionOperatorConstant * eLpNorm (J.2.1 i) 2 (volume.restrict upperHalfPlane) := by
    intro i
    exact eLpNorm_reflectedJetExtension_le_const
      (reflectedJetL2Constant_normalMultiplicity₁_le i) (hg i)
  have hsecond : ∀ i j, eLpNorm (extendSecondJet J.2.2 i j) 2 volume ≤
      extensionOperatorConstant * eLpNorm (J.2.2 i j) 2 (volume.restrict upperHalfPlane) := by
    intro i j
    exact eLpNorm_reflectedJetExtension_le_const
      (reflectedJetL2Constant_normalMultiplicity₂_le i j) (hh i j)
  calc
    fullJetNorm (jetExtension J)
        = eLpNorm (extendValueJet J.1) 2 volume
          + (∑ i, eLpNorm (extendFirstJet J.2.1 i) 2 volume)
          + ∑ i, ∑ j, eLpNorm (extendSecondJet J.2.2 i j) 2 volume := by
          simp only [fullJetNorm, jetExtension_fst, jetExtension_snd_fst, jetExtension_snd_snd]
    _ ≤ extensionOperatorConstant * eLpNorm J.1 2 (volume.restrict upperHalfPlane)
          + (∑ i, extensionOperatorConstant *
              eLpNorm (J.2.1 i) 2 (volume.restrict upperHalfPlane))
          + ∑ i, ∑ j, extensionOperatorConstant *
              eLpNorm (J.2.2 i j) 2 (volume.restrict upperHalfPlane) :=
          add_le_add (add_le_add hval (Finset.sum_le_sum (fun i _ => hfirst i)))
            (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsecond i j)))
    _ = extensionOperatorConstant * upperJetNorm J := by
          rw [upperJetNorm]
          simp only [mul_add, Finset.mul_sum]

/-! ### Non-vacuity: the operator is a genuine extension with sharp lower constant `1` -/

/-- The extended jet agrees with the input on the upper half plane, slot by slot: the operator is a
genuine *extension*, not a fresh function. -/
theorem jetExtension_eq_on_upper (J : W22Jet) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    (jetExtension J).1 x = J.1 x
      ∧ (∀ i, (jetExtension J).2.1 i x = J.2.1 i x)
      ∧ ∀ i j, (jetExtension J).2.2 i j x = J.2.2 i j x := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using extendValueJet_eq_on_upper J.1 hx
  · intro i; simpa using extendFirstJet_eq_on_upper J.2.1 i hx
  · intro i j; simpa using extendSecondJet_eq_on_upper J.2.2 i j hx

theorem extendValueJet_ae_eq_restrict (f : CoordinatePlane → ℝ) :
    f =ᵐ[volume.restrict upperHalfPlane] extendValueJet f := by
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  exact (extendValueJet_eq_on_upper f hx).symm

theorem extendFirstJet_ae_eq_restrict (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) :
    g i =ᵐ[volume.restrict upperHalfPlane] extendFirstJet g i := by
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  exact (extendFirstJet_eq_on_upper g i hx).symm

theorem extendSecondJet_ae_eq_restrict (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2) :
    h i j =ᵐ[volume.restrict upperHalfPlane] extendSecondJet h i j := by
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  exact (extendSecondJet_eq_on_upper h i j hx).symm

/-- **The sharp lower companion (constant `1`).**  The extension never shrinks the graph seminorm:
the full-plane seminorm of the extended jet dominates the upper-half-plane seminorm of the input,
because on the upper half plane the extension is the identity.  This certifies non-vacuity — the
operator is a genuine extension, sandwiched in `[1, extensionOperatorConstant]`, not the zero map. -/
theorem upperJetNorm_le_fullJetNorm_jetExtension (J : W22Jet) :
    upperJetNorm J ≤ fullJetNorm (jetExtension J) := by
  have hval : eLpNorm J.1 2 (volume.restrict upperHalfPlane) ≤
      eLpNorm (extendValueJet J.1) 2 volume := by
    calc
      eLpNorm J.1 2 (volume.restrict upperHalfPlane)
          = eLpNorm (extendValueJet J.1) 2 (volume.restrict upperHalfPlane) :=
        eLpNorm_congr_ae (extendValueJet_ae_eq_restrict J.1)
      _ ≤ eLpNorm (extendValueJet J.1) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfirst : ∀ i, eLpNorm (J.2.1 i) 2 (volume.restrict upperHalfPlane) ≤
      eLpNorm (extendFirstJet J.2.1 i) 2 volume := by
    intro i
    calc
      eLpNorm (J.2.1 i) 2 (volume.restrict upperHalfPlane)
          = eLpNorm (extendFirstJet J.2.1 i) 2 (volume.restrict upperHalfPlane) :=
        eLpNorm_congr_ae (extendFirstJet_ae_eq_restrict J.2.1 i)
      _ ≤ eLpNorm (extendFirstJet J.2.1 i) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
  have hsecond : ∀ i j, eLpNorm (J.2.2 i j) 2 (volume.restrict upperHalfPlane) ≤
      eLpNorm (extendSecondJet J.2.2 i j) 2 volume := by
    intro i j
    calc
      eLpNorm (J.2.2 i j) 2 (volume.restrict upperHalfPlane)
          = eLpNorm (extendSecondJet J.2.2 i j) 2 (volume.restrict upperHalfPlane) :=
        eLpNorm_congr_ae (extendSecondJet_ae_eq_restrict J.2.2 i j)
      _ ≤ eLpNorm (extendSecondJet J.2.2 i j) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [upperJetNorm, fullJetNorm]
  simp only [jetExtension_fst, jetExtension_snd_fst, jetExtension_snd_snd]
  exact add_le_add (add_le_add hval (Finset.sum_le_sum (fun i _ => hfirst i)))
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsecond i j)))

end SteklovLean.HalfSpaceW22ExtensionOperator

section AxiomCheck
open SteklovLean.HalfSpaceW22ExtensionOperator

/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.reflectedJetExtension_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.reflectedJetExtension_add
/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.reflectedJetExtension_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.reflectedJetExtension_smul
/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.jetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.jetExtension
/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.fullJetNorm_jetExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.fullJetNorm_jetExtension_le
/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.upperJetNorm_le_fullJetNorm_jetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.upperJetNorm_le_fullJetNorm_jetExtension
/-- info: 'SteklovLean.HalfSpaceW22ExtensionOperator.jetExtension_eq_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22ExtensionOperator.jetExtension_eq_on_upper
end AxiomCheck
