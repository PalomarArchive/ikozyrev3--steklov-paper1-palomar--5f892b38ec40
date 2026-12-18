module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

/-!
# Elementary cylinder coordinates for the Huber--Osserman route

This module contains only the elementary complex-coordinate part of the
Huber--Osserman route recorded in `PAPER1_ALIGNMENT.json`.  It neither supplies a finite-total-
curvature end nor proves Huber uniformization, Osserman's meromorphic normal form, metric
conformality, or any harmonic/Sobolev transfer.  In particular, `cylinderPunctureCoord` is not
identified with the literal logarithmic graph coordinate of `RegularEndGraph`.

The missing geometric input must produce a genuine conformal end before these coordinate
identities can be consumed.
-/

noncomputable section

open scoped Topology InnerProductSpace ContDiff
open Filter
open MeasureTheory

namespace SteklovLean.HuberOssermanBridge

/-- The standard punctured-disk coordinate on a flat cylinder: `ζ = exp (-(t + i θ))`. -/
def cylinderPunctureCoord (t θ : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) + Complex.I * (θ : ℂ)))

/-- The holomorphic exponential map from the complex cylinder cover to the punctured plane. -/
def punctureExp (w : ℂ) : ℂ := Complex.exp (-w)

/-- A chosen logarithmic lift of a nonzero punctured-plane point to the complex cylinder cover. -/
def punctureLog (z : ℂ) : ℂ := -Complex.log z

/-- The standard flat conformal chart branch for `exp (-w)`, bundled as an open partial
homeomorphism. Its source is the inverse image under negation of Mathlib's standard exponential
strip and its target is the slit plane; it is not a chart of the paper's geometric end. -/
noncomputable def punctureOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.neg ℂ).transOpenPartialHomeomorph Complex.expOpenPartialHomeomorph

/-- The bundled chart's forward map is the puncture map. -/
theorem punctureOpenPartialHomeomorph_apply (w : ℂ) :
    punctureOpenPartialHomeomorph w = punctureExp w := by rfl

/-- The bundled chart's inverse map is the chosen logarithmic lift. -/
theorem punctureOpenPartialHomeomorph_symm_apply (z : ℂ) :
    punctureOpenPartialHomeomorph.symm z = punctureLog z := by rfl

/-- The chosen logarithmic lift is a right inverse of the puncture map away from the puncture. -/
theorem punctureExp_punctureLog {z : ℂ} (hz : z ≠ 0) :
    punctureExp (punctureLog z) = z := by
  change Complex.exp (-(-Complex.log z)) = z
  rw [neg_neg, Complex.exp_log hz]

/-- On the indicated fundamental strip, the chosen logarithmic lift is also a left inverse. -/
theorem punctureLog_punctureExp {w : ℂ}
    (hlo : -Real.pi < (-w).im) (hhi : (-w).im ≤ Real.pi) :
    punctureLog (punctureExp w) = w := by
  change -Complex.log (Complex.exp (-w)) = w
  rw [Complex.log_exp hlo hhi, neg_neg]

/-- The real-cylinder notation is the restriction of the holomorphic puncture map. -/
theorem cylinderPunctureCoord_eq_punctureExp (t θ : ℝ) :
    cylinderPunctureCoord t θ = punctureExp ((t : ℂ) + Complex.I * (θ : ℂ)) := rfl

/-- The puncture map has the expected complex derivative. -/
theorem hasDerivAt_punctureExp (w : ℂ) :
    HasDerivAt punctureExp (-punctureExp w) w := by
  change HasDerivAt (fun x : ℂ ↦ Complex.exp (-x)) (-Complex.exp (-w)) w
  simpa [Function.comp_def] using
    (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg

/-- The complex derivative of the puncture map is never zero. -/
theorem deriv_punctureExp_ne_zero (w : ℂ) : deriv punctureExp w ≠ 0 := by
  rw [(hasDerivAt_punctureExp w).deriv]
  exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- The flat puncture map is conformal at every point as a real map of complex planes. -/
theorem conformalAt_punctureExp (w : ℂ) : ConformalAt punctureExp w :=
  (hasDerivAt_punctureExp w).differentiableAt.conformalAt (deriv_punctureExp_ne_zero w)

/-- The modulus of the complex derivative is the exact flat conformal scale. -/
theorem norm_deriv_punctureExp (w : ℂ) :
    ‖deriv punctureExp w‖ = Real.exp (-w.re) := by
  rw [(hasDerivAt_punctureExp w).deriv]
  rw [norm_neg, punctureExp, Complex.norm_exp]
  simp

/-- The squared flat conformal scale has reciprocal factor `exp (2 * re w)`. -/
theorem sq_norm_deriv_punctureExp_mul_exp_two_re (w : ℂ) :
    ‖deriv punctureExp w‖ ^ 2 * Real.exp (2 * w.re) = 1 := by
  rw [norm_deriv_punctureExp]
  calc
    Real.exp (-w.re) ^ 2 * Real.exp (2 * w.re) =
        (Real.exp (-w.re) * Real.exp (-w.re)) * Real.exp (2 * w.re) := by ring
    _ = Real.exp ((-w.re) + (-w.re)) * Real.exp (2 * w.re) := by rw [← Real.exp_add]
    _ = Real.exp ((-w.re) + (-w.re) + 2 * w.re) := by rw [← Real.exp_add]
    _ = 1 := by ring_nf; simp

/-- The cylinder-to-punctured-disk coordinate never reaches the puncture. -/
theorem cylinderPunctureCoord_ne_zero (t θ : ℝ) : cylinderPunctureCoord t θ ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- The punctured-disk radius in cylinder coordinates is exactly `exp (-t)`. -/
theorem norm_cylinderPunctureCoord (t θ : ℝ) :
    ‖cylinderPunctureCoord t θ‖ = Real.exp (-t) := by
  simp [cylinderPunctureCoord, Complex.norm_exp]

/- The flat cylinder coordinate has an explicit radial polar expression on the positive-radius
   tail.  This is a coordinate dictionary only; it does not identify the flat carrier with a
   geometric end chart. -/
theorem cylinderPunctureCoord_log_eq_inv_mul_exp_neg_I {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    cylinderPunctureCoord (Real.log r) θ =
      (r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [cylinderPunctureCoord]
  rw [show -((Real.log r : ℂ) + Complex.I * (θ : ℂ)) =
      (-(Real.log r : ℂ)) + (-Complex.I * (θ : ℂ)) by ring, Complex.exp_add]
  have hfirst : Complex.exp (-(Real.log r : ℂ)) = (r⁻¹ : ℂ) := by
    calc
      Complex.exp (-(Real.log r : ℂ)) =
          Complex.exp ((-Real.log r : ℝ) : ℂ) := by norm_num
      _ = (Real.exp (-Real.log r) : ℂ) := by rw [Complex.ofReal_exp]
      _ = (r⁻¹ : ℂ) := by rw [Real.exp_neg, Real.exp_log hr]; simp
  rw [hfirst]

/- The reciprocal flat pole coordinate is the exact complex factor carried by a simple-pole
normal form.  It is a named flat model only; no geometric end coordinate is inferred. -/
def cylinderPoleCoord (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))

/-- The inverse leading pole factor in the flat cylinder coordinate is exactly
`exp (t + i theta)`.  This is a complex-plane identity only, not a coordinate identity on a
geometric end. -/
theorem zpow_neg_one_cylinderPunctureCoord (t θ : ℝ) :
    cylinderPunctureCoord t θ ^ (-1 : ℤ) =
      Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) := by
  rw [zpow_neg_one]
  change (Complex.exp (-((t : ℂ) + Complex.I * (θ : ℂ))))⁻¹ =
    Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem cylinderPoleCoord_eq_zpow_neg_one (t θ : ℝ) :
    cylinderPoleCoord t θ = cylinderPunctureCoord t θ ^ (-1 : ℤ) := by
  exact (zpow_neg_one_cylinderPunctureCoord t θ).symm

theorem norm_cylinderPoleCoord (t θ : ℝ) :
    ‖cylinderPoleCoord t θ‖ = Real.exp t := by
  simp [cylinderPoleCoord, Complex.norm_exp]

theorem cylinderPunctureCoord_mul_cylinderPoleCoord (t θ : ℝ) :
    cylinderPunctureCoord t θ * cylinderPoleCoord t θ = 1 := by
  rw [cylinderPoleCoord_eq_zpow_neg_one, zpow_neg_one]
  exact mul_inv_cancel₀ (cylinderPunctureCoord_ne_zero t θ)

/- The named pole coordinate has the same angular deck periodicity as the puncture coordinate. -/
theorem cylinderPoleCoord_add_two_pi (t θ : ℝ) :
    cylinderPoleCoord t (θ + 2 * Real.pi) = cylinderPoleCoord t θ := by
  let z : ℂ := (t : ℂ) + Complex.I * (θ : ℂ)
  have hperiod := Complex.exp_periodic z
  change Complex.exp ((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
    Complex.exp z
  rw [show (t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      z + 2 * Real.pi * Complex.I by
    dsimp [z]
    push_cast
    ring]
  exact hperiod

theorem periodic_cylinderPoleCoord (t : ℝ) :
    Function.Periodic (cylinderPoleCoord t) (2 * Real.pi) := by
  intro θ
  exact cylinderPoleCoord_add_two_pi t θ

/- The pole coordinate therefore descends to the same actual angular circle as the puncture map. -/
noncomputable def cylinderPoleCoordCircle (t : ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  (periodic_cylinderPoleCoord t).lift

theorem continuous_cylinderPoleCoord (t : ℝ) :
    Continuous (cylinderPoleCoord t) := by
  unfold cylinderPoleCoord
  fun_prop

theorem continuous_cylinderPoleCoordCircle (t : ℝ) :
    Continuous (cylinderPoleCoordCircle t) := by
  unfold cylinderPoleCoordCircle Function.Periodic.lift
  exact (continuous_cylinderPoleCoord t).quotient_liftOn' _

theorem cylinderPoleCoordCircle_coe (t θ : ℝ) :
    cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi)) = cylinderPoleCoord t θ :=
  (periodic_cylinderPoleCoord t).lift_coe θ

theorem norm_cylinderPoleCoordCircle (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖cylinderPoleCoordCircle t θ‖ = Real.exp t := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change ‖cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi))‖ = Real.exp t
  rw [cylinderPoleCoordCircle_coe, norm_cylinderPoleCoord]

/-- The coordinate has the expected positive radius. -/
theorem norm_cylinderPunctureCoord_pos (t θ : ℝ) :
    0 < ‖cylinderPunctureCoord t θ‖ := by
  rw [norm_cylinderPunctureCoord]
  exact Real.exp_pos _

/-- Advancing the angular coordinate by one full turn leaves the punctured-disk coordinate fixed. -/
theorem cylinderPunctureCoord_add_two_pi (t θ : ℝ) :
    cylinderPunctureCoord t (θ + 2 * Real.pi) = cylinderPunctureCoord t θ := by
  let z : ℂ := -((t : ℂ) + Complex.I * (θ : ℂ))
  have hperiod := Complex.exp_periodic (z - 2 * Real.pi * Complex.I)
  change Complex.exp (-((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ))) =
    Complex.exp z
  rw [show -((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      z - 2 * Real.pi * Complex.I by
    dsimp [z]
    push_cast
    ring]
  simpa using hperiod.symm

/-- The puncture coordinate is genuinely periodic in the angular cover variable.  This is the
elementary descent datum from the real angular cover to the actual `AddCircle (2π)` factor; it
does not produce a conformal chart of a geometric end. -/
theorem periodic_cylinderPunctureCoord (t : ℝ) :
    Function.Periodic (cylinderPunctureCoord t) (2 * Real.pi) := by
  intro θ
  exact cylinderPunctureCoord_add_two_pi t θ

/-- At fixed longitudinal coordinate, the puncture coordinate is continuous in its angular lift. -/
theorem continuous_cylinderPunctureCoord (t : ℝ) :
    Continuous (cylinderPunctureCoord t) := by
  unfold cylinderPunctureCoord
  fun_prop

/-- The standard puncture coordinate, descended from the angular cover to the circle quotient.
This is only the flat quotient-coordinate map; no end is identified with its domain. -/
noncomputable def cylinderPunctureCoordCircle (t : ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  (periodic_cylinderPunctureCoord t).lift

/-- The descended puncture coordinate is continuous on the actual angular circle.  This descends
only the elementary flat map through its periodic quotient; it does not assert continuity of a
chart on a geometric end. -/
theorem continuous_cylinderPunctureCoordCircle (t : ℝ) :
    Continuous (cylinderPunctureCoordCircle t) := by
  unfold cylinderPunctureCoordCircle Function.Periodic.lift
  exact (continuous_cylinderPunctureCoord t).quotient_liftOn' _

/-- The descended circle coordinate agrees with its real angular lift. -/
theorem cylinderPunctureCoordCircle_coe (t θ : ℝ) :
    cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) =
      cylinderPunctureCoord t θ :=
  (periodic_cylinderPunctureCoord t).lift_coe θ

/-- The descended puncture coordinate remains away from the puncture at every circle point. -/
theorem cylinderPunctureCoordCircle_ne_zero (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ ≠ 0 := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) ≠ 0
  rw [cylinderPunctureCoordCircle_coe]
  exact cylinderPunctureCoord_ne_zero t θ

/-- The descended puncture coordinate has the exact circle-uniform radius `exp (-t)`. -/
theorem norm_cylinderPunctureCoordCircle (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖cylinderPunctureCoordCircle t θ‖ = Real.exp (-t) := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change ‖cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi))‖ = Real.exp (-t)
  rw [cylinderPunctureCoordCircle_coe]
  exact norm_cylinderPunctureCoord t θ

theorem cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ * cylinderPoleCoordCircle t θ = 1 := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) *
      cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi)) = 1
  rw [cylinderPunctureCoordCircle_coe, cylinderPoleCoordCircle_coe,
    cylinderPunctureCoord_mul_cylinderPoleCoord]

/-- On each fixed longitudinal slice, the descended puncture coordinate is the nonzero radial
factor `exp(-t)` times the standard additive-circle character with reversed orientation.  This
is a flat quotient-coordinate identity only, not a geometric conformal chart. -/
theorem cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ =
      (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-θ)).1 := by
  obtain ⟨φ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (φ : AddCircle (2 * Real.pi)) =
    (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-((φ : ℝ) : AddCircle (2 * Real.pi)))).1
  rw [cylinderPunctureCoordCircle_coe]
  change Complex.exp (-((t : ℂ) + Complex.I * (φ : ℂ))) =
    (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-((φ : ℝ) : AddCircle (2 * Real.pi)))).1
  rw [show -((φ : ℝ) : AddCircle (2 * Real.pi)) = ((-φ : ℝ) : AddCircle (2 * Real.pi)) by rfl,
    AddCircle.toCircle_apply_mk, Circle.coe_exp,
    show 2 * Real.pi / (2 * Real.pi) = 1 by field_simp [ne_of_gt (show 0 < 2 * Real.pi by positivity)],
    one_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Each fixed-radius descended puncture coordinate is injective on the actual angular quotient.
Together with its already-proved continuity, this is an elementary flat embedded-circle carrier;
it neither uniformizes nor embeds a geometric end. -/
theorem injective_cylinderPunctureCoordCircle (t : ℝ) :
    Function.Injective (cylinderPunctureCoordCircle t) := by
  intro θ₁ θ₂ hθ
  rw [cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle,
    cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle] at hθ
  have hrad : (Real.exp (-t) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero (-t)
  have hcircle_coe : (AddCircle.toCircle (-θ₁)).1 = (AddCircle.toCircle (-θ₂)).1 :=
    mul_left_cancel₀ hrad hθ
  have hcircle : AddCircle.toCircle (-θ₁) = AddCircle.toCircle (-θ₂) :=
    Subtype.ext hcircle_coe
  exact neg_injective (AddCircle.injective_toCircle
    (ne_of_gt (show 0 < 2 * Real.pi by positivity)) hcircle)

/-- Each fixed-radius flat puncture slice is a closed embedding of the actual additive-circle
quotient into the punctured complex plane.  This packages only the flat compact carrier; it does
not identify any geometric end with that circle or supply Huber uniformization. -/
theorem isClosedEmbedding_cylinderPunctureCoordCircle (t : ℝ) :
    Topology.IsClosedEmbedding (cylinderPunctureCoordCircle t) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact (continuous_cylinderPunctureCoordCircle t).isClosedEmbedding
    (injective_cylinderPunctureCoordCircle t)

/-- The flat puncture coordinate on the actual cylinder quotient, before any identification with
a geometric end. -/
noncomputable def cylinderPunctureCoordCircleUncurried :
    ℝ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPunctureCoordCircle p.1 p.2

/- Joint continuity follows from the quotient map in the angular variable and the continuous
lift on the real angular cover.  This is still a flat carrier statement, not continuity of a
geometric-end chart. -/
theorem continuous_cylinderPunctureCoordCircleUncurried :
    Continuous cylinderPunctureCoordCircleUncurried := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2)
  unfold cylinderPunctureCoord
  fun_prop

/- The reciprocal flat pole map on the full quotient cylinder and on a strict tail, before any
   identification with a geometric end. -/
noncomputable def cylinderPoleCoordCircleUncurried :
    ℝ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPoleCoordCircle p.1 p.2

/-- The full reciprocal pole coordinate is jointly continuous on the quotient cylinder.  This is
only continuity of the explicit flat carrier; it does not attach the carrier to a geometric end
or provide the missing Huber chart. -/
theorem continuous_cylinderPoleCoordCircleUncurried :
    Continuous cylinderPoleCoordCircleUncurried := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : ℝ × ℝ ↦ cylinderPoleCoord p.1 p.2)
  unfold cylinderPoleCoord
  fun_prop

noncomputable def cylinderPoleCoordCircleUncurried_Ioi (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPoleCoordCircle p.1.1 p.2

/-- The reciprocal pole coordinate is jointly continuous on the quotient cylinder tail.  This is
only continuity of the explicit flat carrier; it does not attach the carrier to a geometric end
or provide the missing Huber chart. -/
theorem continuous_cylinderPoleCoordCircleUncurried_Ioi (t₀ : ℝ) :
    Continuous (cylinderPoleCoordCircleUncurried_Ioi t₀) := by
  have h : Continuous (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      (p.1.1, p.2)) := by fun_prop
  exact continuous_cylinderPoleCoordCircleUncurried.comp h

/-- The uncurried flat cylinder quotient map is injective: its norm recovers the longitudinal
coordinate, and the proved circle embedding recovers the angular quotient.  This is a flat
model-carrier fact only. -/
theorem injective_cylinderPunctureCoordCircleUncurried :
    Function.Injective cylinderPunctureCoordCircleUncurried := by
  rintro ⟨t, θ⟩ ⟨s, φ⟩ h
  change cylinderPunctureCoordCircle t θ = cylinderPunctureCoordCircle s φ at h
  have hnorm := congrArg norm h
  change ‖cylinderPunctureCoordCircle t θ‖ = ‖cylinderPunctureCoordCircle s φ‖ at hnorm
  rw [norm_cylinderPunctureCoordCircle, norm_cylinderPunctureCoordCircle] at hnorm
  have hts : t = s := by
    apply neg_injective
    exact Real.exp_injective hnorm
  subst s
  have hθ : θ = φ := injective_cylinderPunctureCoordCircle t (by simpa using h)
  exact Prod.ext rfl hθ

/- The full quotient-cylinder pole map is likewise injective: its radius recovers the longitudinal
   coordinate, and inversion recovers the puncture coordinate before the preceding circle
   embedding is applied.  This remains an explicit flat carrier fact only. -/
theorem injective_cylinderPoleCoordCircleUncurried :
    Function.Injective cylinderPoleCoordCircleUncurried := by
  rintro ⟨t, θ⟩ ⟨s, φ⟩ h
  change cylinderPoleCoordCircle t θ = cylinderPoleCoordCircle s φ at h
  have hnorm := congrArg norm h
  change ‖cylinderPoleCoordCircle t θ‖ = ‖cylinderPoleCoordCircle s φ‖ at hnorm
  rw [norm_cylinderPoleCoordCircle, norm_cylinderPoleCoordCircle] at hnorm
  have hts : t = s := Real.exp_injective hnorm
  subst s
  have hpuncture : cylinderPunctureCoordCircle t θ =
      cylinderPunctureCoordCircle t φ := by
    have hθ' := cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle t θ
    have hφ' := cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle t φ
    rw [eq_inv_of_mul_eq_one_left hθ', eq_inv_of_mul_eq_one_left hφ', h]
  have hθ : θ = φ := injective_cylinderPunctureCoordCircle t hpuncture
  exact Prod.ext rfl hθ

/-- Along every fixed angular ray, the cylinder coordinate tends to the puncture as `t → +∞`. -/
theorem tendsto_cylinderPunctureCoord_atTop (θ : ℝ) :
    Tendsto (fun t : ℝ ↦ cylinderPunctureCoord t θ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, norm_cylinderPunctureCoord] using
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- A punctured-neighbourhood statement at the disk coordinate becomes one uniform cylinder
tail statement, simultaneously for all angular parameters.  This is only the elementary
coordinate transport: it does not construct a punctured-disk coordinate for a geometric end. -/
theorem eventually_cylinder_all_angles_of_eventually_punctured (P : ℂ → Prop)
    (hP : ∀ᶠ z in 𝓝[≠] 0, P z) :
    ∀ᶠ t in atTop, ∀ θ : ℝ, P (cylinderPunctureCoord t θ) := by
  have hP' : ∀ᶠ z in 𝓝 0, z ≠ 0 → P z := eventually_nhdsWithin_iff.mp hP
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP'
  have hexp : ∀ᶠ t : ℝ in atTop, Real.exp (-t) < ε :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (eventually_lt_nhds hε)
  filter_upwards [hexp] with t ht θ
  apply hball
  · simpa [dist_zero_right, norm_cylinderPunctureCoord] using ht
  · exact cylinderPunctureCoord_ne_zero t θ

/-- The square cylinder radius is exactly reciprocal to the model factor `exp (2t)`. -/
theorem sq_norm_cylinderPunctureCoord_mul_exp_two (t θ : ℝ) :
    ‖cylinderPunctureCoord t θ‖ ^ 2 * Real.exp (2 * t) = 1 := by
  rw [norm_cylinderPunctureCoord]
  calc
    Real.exp (-t) ^ 2 * Real.exp (2 * t) =
        (Real.exp (-t) * Real.exp (-t)) * Real.exp (2 * t) := by ring
    _ = Real.exp ((-t) + (-t)) * Real.exp (2 * t) := by rw [← Real.exp_add]
    _ = Real.exp ((-t) + (-t) + 2 * t) := by rw [← Real.exp_add]
    _ = 1 := by ring_nf; simp

/-- Every nonzero complex number has a cylinder representative.  This is a statement about the
flat punctured disk only; it does not uniformize a geometric end. -/
theorem exists_cylinderPunctureCoord_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ t θ : ℝ, cylinderPunctureCoord t θ = z := by
  refine ⟨-Real.log ‖z‖, -Complex.arg z, ?_⟩
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) =
        Complex.exp ((Real.log ‖z‖ : ℂ) + Complex.arg z * Complex.I) := by
      simp only [cylinderPunctureCoord]
      push_cast
      ring_nf
    _ = (Real.exp (Real.log ‖z‖) : ℂ) * Complex.exp (Complex.arg z * Complex.I) := by
      rw [Complex.exp_add, Complex.ofReal_exp]
    _ = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := by rw [Real.exp_log hnorm]
    _ = z := Complex.norm_mul_exp_arg_mul_I z

/-- The flat quotient-cylinder puncture map has range exactly the punctured complex plane.  It
uses no surface, finite-total-curvature, or uniformization hypothesis. -/
theorem range_cylinderPunctureCoordCircleUncurried :
    Set.range cylinderPunctureCoordCircleUncurried = {z : ℂ | z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨⟨t, θ⟩, rfl⟩
    exact cylinderPunctureCoordCircle_ne_zero t θ
  · intro hz
    obtain ⟨t, θ, hθ⟩ := exists_cylinderPunctureCoord_eq hz
    refine ⟨(t, (θ : AddCircle (2 * Real.pi))), ?_⟩
    change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) = z
    rw [cylinderPunctureCoordCircle_coe]
    exact hθ

/- The positive cylinder tail is exactly the punctured unit disk.  This is the concrete flat
coordinate domain used by a future Huber chart; the theorem still makes no identification with a
geometric end. -/
theorem range_cylinderPunctureCoordCircleUncurried_Ioi :
    Set.range (fun p : Set.Ioi (0 : ℝ) × AddCircle (2 * Real.pi) ↦
      cylinderPunctureCoordCircle p.1.1 p.2) = {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} := by
  ext z
  constructor
  · rintro ⟨⟨t, θ⟩, rfl⟩
    constructor
    · exact cylinderPunctureCoordCircle_ne_zero t.1 θ
    · rw [norm_cylinderPunctureCoordCircle]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr t.2)
  · rintro ⟨hz, hzlt⟩
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlog : Real.log ‖z‖ < 0 := Real.log_neg hnorm hzlt
    refine ⟨⟨⟨-Real.log ‖z‖, neg_pos.mpr hlog⟩,
      (-Complex.arg z : AddCircle (2 * Real.pi))⟩, ?_⟩
    change cylinderPunctureCoordCircle (-Real.log ‖z‖)
      ((-Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) = z
    rw [cylinderPunctureCoordCircle_coe]
    change cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) = z
    have hcoord : cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) = z := by
      calc
        cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) =
            Complex.exp ((Real.log ‖z‖ : ℂ) + Complex.arg z * Complex.I) := by
          simp only [cylinderPunctureCoord]
          push_cast
          ring_nf
        _ = (Real.exp (Real.log ‖z‖) : ℂ) *
            Complex.exp (Complex.arg z * Complex.I) := by
          rw [Complex.exp_add, Complex.ofReal_exp]
        _ = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := by
          rw [Real.exp_log hnorm]
        _ = z := Complex.norm_mul_exp_arg_mul_I z
    exact hcoord

/- Every translated positive cylinder tail has the corresponding punctured-disk range.  This is
still only the flat carrier statement needed to parameterize a future end tail. -/
theorem range_cylinderPunctureCoordCircleUncurried_Ioi_of (t₀ : ℝ) :
    Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      cylinderPunctureCoordCircle p.1.1 p.2) =
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  ext z
  constructor
  · rintro ⟨⟨t, θ⟩, rfl⟩
    constructor
    · exact cylinderPunctureCoordCircle_ne_zero t.1 θ
    · rw [norm_cylinderPunctureCoordCircle]
      have htp : t₀ < t.1 := t.2
      exact Real.exp_lt_exp.mpr (by linarith)
  · rintro ⟨hz, hzlt⟩
    obtain ⟨t, θ, hθ⟩ := exists_cylinderPunctureCoord_eq hz
    have hnorm : Real.exp (-t) = ‖z‖ := by
      rw [← hθ, norm_cylinderPunctureCoord]
    have hlt : Real.exp (-t) < Real.exp (-t₀) := by
      rw [hnorm]
      exact hzlt
    have ht : t₀ < t := by
      have harg := (Real.exp_lt_exp).mp hlt
      linarith
    refine ⟨⟨⟨t, ht⟩, (θ : AddCircle (2 * Real.pi))⟩, ?_⟩
    change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) = z
    rw [cylinderPunctureCoordCircle_coe]
    exact hθ

/- The explicit punctured-disk tail is an open set in the complex plane.  This is a domain fact
   for the flat carrier only; it does not say that a geometric regular end has this conformal
   type. -/
theorem isOpen_range_cylinderPunctureCoordCircleUncurried_Ioi_of (t₀ : ℝ) :
    IsOpen (Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      cylinderPunctureCoordCircle p.1.1 p.2)) := by
  rw [range_cylinderPunctureCoordCircleUncurried_Ioi_of]
  have hrepr : {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      ({0} : Set ℂ)ᶜ ∩ Metric.ball 0 (Real.exp (-t₀)) := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  rw [hrepr]
  exact isOpen_compl_singleton.inter Metric.isOpen_ball

/- The same carrier domain is measurable, as required by the equal-dimensional measure consumers.
   This is inherited from its explicit open punctured-disk description, not from any geometric
   end measure. -/
theorem measurableSet_range_cylinderPunctureCoordCircleUncurried_Ioi_of (t₀ : ℝ) :
    MeasurableSet (Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      cylinderPunctureCoordCircle p.1.1 p.2)) :=
  (isOpen_range_cylinderPunctureCoordCircleUncurried_Ioi_of t₀).measurableSet

/- The preceding range and injectivity results can be packaged as an explicit carrier
   equivalence.  This is intentionally only a bijection of the flat carriers: it is not given a
topological or conformal structure, and therefore is not a Huber uniformization theorem. -/
noncomputable def cylinderPunctureCoordTailEquiv (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃
      {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
  Equiv.ofBijective
    (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      (⟨cylinderPunctureCoordCircle p.1.1 p.2, by
        constructor
        · exact cylinderPunctureCoordCircle_ne_zero p.1.1 p.2
        · rw [norm_cylinderPunctureCoordCircle]
          exact Real.exp_lt_exp.mpr (neg_lt_neg_iff.mpr p.1.2)⟩ :
        {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}))
    (by
      constructor
      · intro p q hpq
        have hpq' :
            (cylinderPunctureCoordCircle p.1.1 p.2) =
              cylinderPunctureCoordCircle q.1.1 q.2 :=
          congrArg Subtype.val hpq
        have hpair : (p.1.1, p.2) = (q.1.1, q.2) :=
          injective_cylinderPunctureCoordCircleUncurried hpq'
        have hfirst : p.1 = q.1 := Subtype.ext
          (congrArg (fun r : ℝ × AddCircle (2 * Real.pi) ↦ r.1) hpair)
        have hsecond : p.2 = q.2 :=
          congrArg (fun r : ℝ × AddCircle (2 * Real.pi) ↦ r.2) hpair
        exact Prod.ext hfirst hsecond
      · intro z
        have hzrange : (z : ℂ) ∈ Set.range
            (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
              cylinderPunctureCoordCircle p.1.1 p.2) := by
          rw [range_cylinderPunctureCoordCircleUncurried_Ioi_of t₀]
          exact z.property
        obtain ⟨p, hp⟩ := hzrange
        refine ⟨p, ?_⟩
        exact Subtype.ext hp)

/-- The flat tail equivalence has a continuous forward map.  No continuity of its inverse is
claimed here; in particular this is not yet a homeomorphism or a Huber uniformization. -/
theorem continuous_cylinderPunctureCoordTailEquiv (t₀ : ℝ) :
    Continuous (cylinderPunctureCoordTailEquiv t₀) := by
  apply Continuous.subtype_mk
  have hbase : Continuous
      (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦ (p.1.1, p.2)) := by
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  simpa [cylinderPunctureCoordTailEquiv, cylinderPunctureCoordCircleUncurried,
    Function.comp_def] using
    continuous_cylinderPunctureCoordCircleUncurried.comp hbase

/-- The explicit inverse of the flat tail equivalence: radius gives the longitudinal coordinate
and the argument gives the angular class.  The codomain is still only the flat carrier; no
geometric end has been inserted into this definition. -/
noncomputable def cylinderPunctureCoordTailInv (t₀ : ℝ) :
    {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} →
      Set.Ioi t₀ × AddCircle (2 * Real.pi) :=
  fun z ↦
    (⟨-Real.log ‖(z : ℂ)‖, by
      have hnorm : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
      have hlog : Real.log ‖(z : ℂ)‖ < -t₀ :=
        (Real.log_lt_iff_lt_exp hnorm).mpr z.property.2
      simpa using (neg_lt_neg_iff.mpr hlog)⟩,
      (-Complex.arg (z : ℂ) : AddCircle (2 * Real.pi)))

theorem continuous_cylinderPunctureCoordTailInv (t₀ : ℝ) :
    Continuous (cylinderPunctureCoordTailInv t₀) := by
  have hnorm : Continuous
      (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
        (⟨‖(z : ℂ)‖, norm_ne_zero_iff.mpr z.property.1⟩ : {x : ℝ // x ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_norm.comp continuous_subtype_val
  have hlog : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      Real.log ‖(z : ℂ)‖) := by
    change Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      Real.log ((⟨‖(z : ℂ)‖, norm_ne_zero_iff.mpr z.property.1⟩ : {x : ℝ // x ≠ 0}) : ℝ))
    exact Real.continuous_log.comp hnorm
  have hfirst : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      (⟨-Real.log ‖(z : ℂ)‖, by
        have hnorm' : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
        have hlog' : Real.log ‖(z : ℂ)‖ < -t₀ :=
          (Real.log_lt_iff_lt_exp hnorm').mpr z.property.2
        simpa using (neg_lt_neg_iff.mpr hlog')⟩ : Set.Ioi t₀)) := by
    apply Continuous.subtype_mk
    exact continuous_neg.comp hlog
  have harg : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      (Complex.arg (z : ℂ) : AddCircle (2 * Real.pi))) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (Complex.continuousAt_arg_coe_angle z.property.1).comp continuousAt_subtype_val
  unfold cylinderPunctureCoordTailInv
  exact hfirst.prodMk (continuous_neg.comp harg)

theorem cylinderPunctureCoord_eq_of_nonzero {z : ℂ} (hz : z ≠ 0) :
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) = z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) =
        Complex.exp ((Real.log ‖z‖ : ℂ) + Complex.arg z * Complex.I) := by
      simp only [cylinderPunctureCoord]
      push_cast
      ring_nf
    _ = (Real.exp (Real.log ‖z‖) : ℂ) *
        Complex.exp (Complex.arg z * Complex.I) := by
      rw [Complex.exp_add, Complex.ofReal_exp]
    _ = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := by
      rw [Real.exp_log hnorm]
    _ = z := Complex.norm_mul_exp_arg_mul_I z

theorem cylinderPunctureCoordTailEquiv_symm_eq_inv (t₀ : ℝ)
    (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    (cylinderPunctureCoordTailEquiv t₀).symm z = cylinderPunctureCoordTailInv t₀ z := by
  apply (cylinderPunctureCoordTailEquiv t₀).injective
  rw [(cylinderPunctureCoordTailEquiv t₀).apply_symm_apply]
  apply Subtype.ext
  change (z : ℂ) = cylinderPunctureCoord (-Real.log ‖(z : ℂ)‖) (-Complex.arg (z : ℂ))
  exact (cylinderPunctureCoord_eq_of_nonzero z.property.1).symm

/- The flat carrier equivalence is a homeomorphism.  This is a genuine topological statement
about the explicit cylinder quotient and punctured disk, not a Huber uniformization theorem. -/
noncomputable def cylinderPunctureCoordTailHomeomorph (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃ₜ
      {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
  { cylinderPunctureCoordTailEquiv t₀ with
    continuous_toFun := continuous_cylinderPunctureCoordTailEquiv t₀
    continuous_invFun := by
      change Continuous (cylinderPunctureCoordTailEquiv t₀).symm
      have hEq : (cylinderPunctureCoordTailEquiv t₀).symm =
          cylinderPunctureCoordTailInv t₀ := by
        funext z
        exact cylinderPunctureCoordTailEquiv_symm_eq_inv t₀ z
      rw [hEq]
      exact continuous_cylinderPunctureCoordTailInv t₀ }

/-- A supplied topological annular chart can be transported to the explicit punctured-disk tail.
This is only the composition seam for a future Huber theorem: the hypothesis is an already
available annular chart, and no finite-total-curvature, complex structure, or conformality is
constructed here. -/
noncomputable def puncturedDiskTailHomeomorph_of_topologicalAnnularChart
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    X ≃ₜ {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
  hX.trans (cylinderPunctureCoordTailHomeomorph t₀)

/-- The transported punctured-disk chart evaluates by the supplied annular chart followed by the
explicit flat exponential coordinate. -/
theorem puncturedDiskTailHomeomorph_of_topologicalAnnularChart_apply
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X) :
    puncturedDiskTailHomeomorph_of_topologicalAnnularChart t₀ hX x =
      cylinderPunctureCoordTailHomeomorph t₀ (hX x) := rfl

/- The typed flat tail carrier is path connected.  This uses the genuine homeomorphism above and
   the convex half-line times the path-connected angular quotient; it is still only a flat carrier
   fact and does not identify a geometric end with this model. -/
theorem isPathConnected_puncturedDiskTailSubtype (t₀ : ℝ) :
    IsPathConnected (Set.univ : Set {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) := by
  have hIoi : IsPathConnected (Set.Ioi t₀) :=
    (convex_Ioi t₀).isPathConnected ⟨t₀ + 1, by simp⟩
  letI : PathConnectedSpace (Set.Ioi t₀) :=
    (isPathConnected_iff_pathConnectedSpace).mp hIoi
  letI : PathConnectedSpace (Set.Ioi t₀ × AddCircle (2 * Real.pi)) := inferInstance
  letI : PathConnectedSpace {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
    (cylinderPunctureCoordTailHomeomorph t₀).pathConnectedSpace
  exact isPathConnected_univ

/- The inversion map turns the punctured-disk tail into the corresponding exterior pole tail.
   This is a topological flat-carrier construction only; it is not a geometric end chart. -/
noncomputable def puncturedDiskTailToPoleExteriorHomeomorph (t₀ : ℝ) :
    {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ≃ₜ
      {z : ℂ // Real.exp t₀ < ‖z‖} := by
  let X := {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}
  let Y := {z : ℂ // Real.exp t₀ < ‖z‖}
  have hto : Continuous (fun z : X ↦ ((z : ℂ)⁻¹)) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (continuousAt_inv₀ z.property.1).comp continuousAt_subtype_val
  have hinv : Continuous (fun z : Y ↦ ((z : ℂ)⁻¹)) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (continuousAt_inv₀ (norm_pos_iff.mp (lt_trans (Real.exp_pos _) z.property))).comp
      continuousAt_subtype_val
  exact
    { toFun := fun z ↦ ⟨(z : ℂ)⁻¹, by
        rw [norm_inv]
        have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
        have ht : 0 < Real.exp (-t₀) := Real.exp_pos _
        have hlt : (Real.exp (-t₀))⁻¹ < ‖(z : ℂ)‖⁻¹ :=
          (inv_lt_inv₀ ht hz).2 z.property.2
        calc
          Real.exp t₀ = (Real.exp (-t₀))⁻¹ := by
            rw [← Real.exp_neg]
            congr 1
            ring
          _ < ‖(z : ℂ)‖⁻¹ := hlt⟩
      invFun := fun z ↦ ⟨(z : ℂ)⁻¹, by
        constructor
        · exact inv_ne_zero (norm_pos_iff.mp (lt_trans (Real.exp_pos _) z.property))
        · rw [norm_inv]
          have hz : 0 < ‖(z : ℂ)‖ := lt_trans (Real.exp_pos _) z.property
          have ht : 0 < Real.exp t₀ := Real.exp_pos _
          have hlt : ‖(z : ℂ)‖⁻¹ < (Real.exp t₀)⁻¹ :=
            (inv_lt_inv₀ hz ht).2 z.property
          calc
            ‖(z : ℂ)‖⁻¹ < (Real.exp t₀)⁻¹ := hlt
            _ = Real.exp (-t₀) := (Real.exp_neg t₀).symm⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hto
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact hinv }

/- The flat pole tail is the puncture tail homeomorphism followed by complex inversion. -/
noncomputable def cylinderPoleCoordTailHomeomorph (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃ₜ
      {z : ℂ // Real.exp t₀ < ‖z‖} :=
  (cylinderPunctureCoordTailHomeomorph t₀).trans
    (puncturedDiskTailToPoleExteriorHomeomorph t₀)

theorem cylinderPoleCoordTailHomeomorph_apply (t₀ : ℝ)
    (p : Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    (cylinderPoleCoordTailHomeomorph t₀ p : ℂ) =
      cylinderPoleCoordCircle p.1.1 p.2 := by
  change (cylinderPunctureCoordCircle p.1.1 p.2)⁻¹ = _
  exact inv_eq_of_mul_eq_one_right
    (cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle p.1.1 p.2)

/- A supplied topological annular chart can likewise be transported to the explicit exterior-pole
   tail.  This is the pole-coordinate continuation of the preceding composition seam; it still
   assumes the annular chart and does not prove that a geometric end has this topology. -/
noncomputable def poleExteriorTailHomeomorph_of_topologicalAnnularChart
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    X ≃ₜ {z : ℂ // Real.exp t₀ < ‖z‖} :=
  hX.trans (cylinderPoleCoordTailHomeomorph t₀)

theorem poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X) :
    poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x =
      cylinderPoleCoordTailHomeomorph t₀ (hX x) := rfl

theorem norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X) :
    ‖(poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ)‖ =
      Real.exp ((hX x).1.1) := by
  rw [poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply,
    cylinderPoleCoordTailHomeomorph_apply, norm_cylinderPoleCoordCircle]

theorem log_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X) :
    Real.log ‖(poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ)‖ =
      (hX x).1.1 := by
  rw [norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply, Real.log_exp]

theorem le_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply_iff
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) (x : X)
    {R : ℝ} (hR : 0 < R) :
    R ≤ ‖(poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ)‖ ↔
      Real.log R ≤ (hX x).1.1 := by
  rw [norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply]
  exact (Real.log_le_iff_le_exp hR).symm

/- The supplied annular chart therefore has the expected end direction for both flat carriers when
   its longitudinal coordinate is used to define the filter.  This records only the exact model
   radial behavior; it is not a compactification or a geometric-end convergence theorem. -/
theorem tendsto_topologicalAnnularChart_puncture_and_pole_norm
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    Tendsto
        (fun x : X ↦ ‖cylinderPunctureCoordCircle ((hX x).1.1) ((hX x).2)‖)
        (comap (fun x : X ↦ (hX x).1.1) atTop) (𝓝 0) ∧
      Tendsto
        (fun x : X ↦
          ‖(poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ)‖)
        (comap (fun x : X ↦ (hX x).1.1) atTop) atTop := by
  have ht : Tendsto (fun x : X ↦ (hX x).1.1)
      (comap (fun x : X ↦ (hX x).1.1) atTop) atTop := tendsto_comap
  constructor
  · simpa only [norm_cylinderPunctureCoordCircle, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  · simpa only [norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply,
      Function.comp_def] using
      (Real.tendsto_exp_atTop.comp ht)

/- The puncture coordinate itself converges to the puncture point in the complex plane along the
   induced chart end filter.  This is the typed coordinate form of the preceding norm statement;
   it still uses only the supplied topological carrier. -/
theorem tendsto_topologicalAnnularChart_puncture_coordinate_nhds_zero
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    Tendsto
        (fun x : X ↦
          (puncturedDiskTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ))
        (comap (fun x : X ↦ (hX x).1.1) atTop) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto
    (fun x : X ↦ ‖cylinderPunctureCoordCircle ((hX x).1.1) ((hX x).2)‖)
    (comap (fun x : X ↦ (hX x).1.1) atTop) (𝓝 0)
  simpa only [norm_cylinderPunctureCoordCircle] using
    (tendsto_topologicalAnnularChart_puncture_and_pole_norm t₀ hX).1

/- The pole coordinate itself leaves every compact subset of the complex plane along the same
   chart end filter.  This is the proper-at-infinity formulation of the preceding radial fact; it
   still concerns only the supplied topological carrier. -/
theorem tendsto_topologicalAnnularChart_pole_coordinate_cocompact
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    Tendsto
        (fun x : X ↦
          (poleExteriorTailHomeomorph_of_topologicalAnnularChart t₀ hX x : ℂ))
        (comap (fun x : X ↦ (hX x).1.1) atTop) (cocompact ℂ) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
  simpa only [dist_zero_right] using
    (tendsto_topologicalAnnularChart_puncture_and_pole_norm t₀ hX).2

/- The explicit pole tail is injective because it is the evaluation of the already packaged
   flat tail homeomorphism.  This is a carrier theorem only; it does not identify the tail with a
   geometric end or prove Huber uniformization. -/
theorem injective_cylinderPoleCoordCircleUncurried_Ioi (t₀ : ℝ) :
    Function.Injective (cylinderPoleCoordCircleUncurried_Ioi t₀) := by
  intro p q hpq
  apply (cylinderPoleCoordTailHomeomorph t₀).injective
  apply Subtype.ext
  change (cylinderPoleCoordTailHomeomorph t₀ p : ℂ) =
    (cylinderPoleCoordTailHomeomorph t₀ q : ℂ)
  rw [cylinderPoleCoordTailHomeomorph_apply, cylinderPoleCoordTailHomeomorph_apply]
  exact hpq

/- Complex inversion is conformal away from its pole.  This is the local flat-map fact behind the
   exterior pole carrier; it is not a conformal chart theorem for a geometric end. -/
theorem conformalAt_reciprocal (z : ℂ) (hz : z ≠ 0) :
    ConformalAt (fun w : ℂ ↦ w⁻¹) z := by
  apply (hasDerivAt_inv hz).differentiableAt.conformalAt
  simp [hz]

/- Both flat tail carriers are open subsets of the complex plane.  This makes their local chart
   status explicit, while the missing identification with a geometric end remains untouched. -/
theorem isOpen_puncturedDiskTail (t₀ : ℝ) :
    IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  exact isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_poleExteriorTail (t₀ : ℝ) :
    IsOpen {z : ℂ | Real.exp t₀ < ‖z‖} := by
  exact isOpen_lt continuous_const continuous_norm

/- The reciprocal map can also be bundled as an open partial homeomorphism on the punctured
   complex plane.  This is a genuine flat chart object; it is deliberately not a chart on an end. -/
noncomputable def reciprocalOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z ↦ z⁻¹
  invFun := fun z ↦ z⁻¹
  source := {z : ℂ | z ≠ 0}
  target := {z : ℂ | z ≠ 0}
  map_source' := by
    intro z hz
    exact inv_ne_zero hz
  map_target' := by
    intro z hz
    exact inv_ne_zero hz
  left_inv' := by
    intro z hz
    simp [hz]
  right_inv' := by
    intro z hz
    simp [hz]
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := by
    intro z hz
    exact (continuousAt_inv₀ hz).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (continuousAt_inv₀ hz).continuousWithinAt

theorem reciprocalOpenPartialHomeomorph_apply (z : ℂ) :
    reciprocalOpenPartialHomeomorph z = z⁻¹ := rfl

theorem conformalAt_reciprocalOpenPartialHomeomorph {z : ℂ}
    (hz : z ∈ reciprocalOpenPartialHomeomorph.source) :
    ConformalAt reciprocalOpenPartialHomeomorph z := by
  change ConformalAt (fun w : ℂ ↦ w⁻¹) z
  exact conformalAt_reciprocal z hz

/- The bundled inversion has the exact flat conformal scale |z|⁻².  This is a chart-level
   differential fact and is not an induced-metric or geometric-end theorem. -/
theorem norm_deriv_reciprocalOpenPartialHomeomorph {z : ℂ}
    (hz : z ∈ reciprocalOpenPartialHomeomorph.source) :
    ‖deriv reciprocalOpenPartialHomeomorph z‖ = (‖z‖⁻¹) ^ 2 := by
  change ‖deriv (fun w : ℂ ↦ w⁻¹) z‖ = (‖z‖⁻¹) ^ 2
  rw [(hasDerivAt_inv hz).deriv, norm_neg, norm_inv, norm_pow, inv_pow]

theorem norm_deriv_reciprocalOpenPartialHomeomorph_at_punctureCoord (t θ : ℝ) :
    ‖deriv reciprocalOpenPartialHomeomorph (cylinderPunctureCoord t θ)‖ = Real.exp (2 * t) := by
  have hz : cylinderPunctureCoord t θ ∈ reciprocalOpenPartialHomeomorph.source := by
    exact cylinderPunctureCoord_ne_zero t θ
  rw [norm_deriv_reciprocalOpenPartialHomeomorph hz]
  rw [norm_cylinderPunctureCoord]
  have hexp : (Real.exp (-t))⁻¹ = Real.exp t := by
    rw [Real.exp_neg]
    simp
  calc
    ((Real.exp (-t))⁻¹) ^ 2 = (Real.exp t) ^ 2 := by rw [hexp]
    _ = Real.exp t * Real.exp t := by ring
    _ = Real.exp (t + t) := by rw [← Real.exp_add]
    _ = Real.exp (2 * t) := by congr 1 <;> ring

/- The bundled reciprocal chart maps every strict punctured-disk tail onto the corresponding
   exterior pole tail.  This is the set-level connection between the open partial chart and the
   previously constructed flat tail carriers; it still contains no geometric-end assertion. -/
theorem reciprocalOpenPartialHomeomorph_image_puncturedDiskTail (t₀ : ℝ) :
    reciprocalOpenPartialHomeomorph ''
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      {z : ℂ | Real.exp t₀ < ‖z‖} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Real.exp t₀ < ‖w⁻¹‖
    rw [norm_inv]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
    have hexp : 0 < Real.exp (-t₀) := Real.exp_pos _
    have hinv : (Real.exp (-t₀))⁻¹ < ‖w‖⁻¹ :=
      (inv_lt_inv₀ hexp hwpos).2 hw.2
    simpa [← Real.exp_neg] using hinv
  · intro hz
    have hz0 : z ≠ 0 := by
      intro hz0
      subst z
      have hz' : Real.exp t₀ < 0 := by simpa using hz
      exact (not_lt_of_ge (Real.exp_pos t₀).le) hz'
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hinv : ‖z⁻¹‖ < Real.exp (-t₀) := by
      rw [norm_inv]
      have hdiv := one_div_lt_one_div_of_lt (Real.exp_pos t₀) hz
      simpa [one_div, ← Real.exp_neg] using hdiv
    refine ⟨z⁻¹, ⟨inv_ne_zero hz0, hinv⟩, ?_⟩
    change (z⁻¹)⁻¹ = z
    simp [hz0]

/-- The explicit flat tail equivalence evaluates to the descended puncture coordinate. -/
theorem cylinderPunctureCoordTailEquiv_apply (t₀ : ℝ)
    (p : Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    (cylinderPunctureCoordTailEquiv t₀ p : ℂ) =
      cylinderPunctureCoordCircle p.1.1 p.2 := by
  rfl

/-- The inverse of the flat tail equivalence recovers the longitudinal coordinate from the
punctured-disk radius.  This is an exact carrier formula, with no geometric-end interpretation. -/
theorem cylinderPunctureCoordTailEquiv_symm_fst_val (t₀ : ℝ)
    (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    ((cylinderPunctureCoordTailEquiv t₀).symm z).1.1 = -Real.log ‖(z : ℂ)‖ := by
  have hmap : cylinderPunctureCoordTailEquiv t₀
      ((cylinderPunctureCoordTailEquiv t₀).symm z) = z :=
    (cylinderPunctureCoordTailEquiv t₀).apply_symm_apply z
  have hnorm := congrArg
    (fun w : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦ ‖(w : ℂ)‖) hmap
  change ‖cylinderPunctureCoordCircle
      ((cylinderPunctureCoordTailEquiv t₀).symm z).1.1
      ((cylinderPunctureCoordTailEquiv t₀).symm z).2‖ = ‖(z : ℂ)‖ at hnorm
  rw [norm_cylinderPunctureCoordCircle] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_exp] at hlog
  linarith

/- The corresponding pole map parametrizes exactly the exterior of the radius exp(t₀) circle.
This is an exact flat carrier theorem, not the Huber theorem for a geometric end. -/
theorem range_cylinderPoleCoordCircleUncurried_Ioi_of (t₀ : ℝ) :
    Set.range (cylinderPoleCoordCircleUncurried_Ioi t₀) =
      {z : ℂ | Real.exp t₀ < ‖z‖} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    change Real.exp t₀ < ‖cylinderPoleCoordCircle p.1.1 p.2‖
    rw [norm_cylinderPoleCoordCircle]
    exact Real.exp_lt_exp.mpr p.1.2
  · intro hz
    have hz0 : z ≠ 0 := by
      intro hz0
      subst z
      have hz' : Real.exp t₀ < 0 := by simpa using hz
      exact (not_lt_of_ge (Real.exp_pos t₀).le) hz'
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hinv : ‖z⁻¹‖ < Real.exp (-t₀) := by
      rw [norm_inv]
      have hdiv := one_div_lt_one_div_of_lt (Real.exp_pos t₀) hz
      simpa [one_div, ← Real.exp_neg] using hdiv
    have hinv_mem : z⁻¹ ∈ Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
        cylinderPunctureCoordCircle p.1.1 p.2) := by
      rw [range_cylinderPunctureCoordCircleUncurried_Ioi_of]
      exact ⟨inv_ne_zero hz0, hinv⟩
    obtain ⟨p, hp⟩ := hinv_mem
    refine ⟨p, ?_⟩
    change cylinderPoleCoordCircle p.1.1 p.2 = z
    have hprod : z⁻¹ * cylinderPoleCoordCircle p.1.1 p.2 = 1 := by
      simpa [hp] using cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle p.1.1 p.2
    calc
      cylinderPoleCoordCircle p.1.1 p.2 = 1 * cylinderPoleCoordCircle p.1.1 p.2 := by simp
      _ = (z * z⁻¹) * cylinderPoleCoordCircle p.1.1 p.2 := by
        rw [mul_inv_cancel₀ hz0]
      _ = z * (z⁻¹ * cylinderPoleCoordCircle p.1.1 p.2) := by ring
      _ = z * 1 := by rw [hprod]
      _ = z := by simp

/- The holomorphic puncture map on the right half-plane has the same punctured-disk range.  This
is the complex-plane chart counterpart of the quotient-cylinder range theorem above; it remains a
flat model statement and supplies no geometric-end uniformization. -/
theorem range_punctureExp_re_pos :
    Set.range (fun w : {w : ℂ // 0 < w.re} ↦ punctureExp w) =
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · exact Complex.exp_ne_zero _
    · simp only [punctureExp, Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr w.2)
  · rintro ⟨hz, hzlt⟩
    obtain ⟨t, θ, hθ⟩ := exists_cylinderPunctureCoord_eq hz
    have hnorm : Real.exp (-t) = ‖z‖ := by
      rw [← hθ, norm_cylinderPunctureCoord]
    have hexp : Real.exp (-t) < 1 := by
      rw [hnorm]
      exact hzlt
    have ht : 0 < t := by
      have hneg : -t < 0 := (Real.exp_lt_one_iff).mp hexp
      linarith
    refine ⟨⟨(t : ℂ) + Complex.I * (θ : ℂ), ?_⟩, ?_⟩
    · simpa using ht
    · exact (cylinderPunctureCoord_eq_punctureExp t θ).symm.trans hθ

/- The complex half-plane range has the same translated-tail form as the quotient-cylinder
carrier. This is still an elementary flat model identity, not Huber uniformization. -/
theorem range_punctureExp_re_gt (t₀ : ℝ) :
    Set.range (fun w : {w : ℂ // t₀ < w.re} ↦ punctureExp w) =
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · exact Complex.exp_ne_zero _
    · simp only [punctureExp, Complex.norm_exp]
      have hw : -w.1.re < -t₀ := by linarith [w.2]
      exact Real.exp_lt_exp.mpr (by simpa using hw)
  · rintro ⟨hz, hzlt⟩
    obtain ⟨t, θ, hθ⟩ := exists_cylinderPunctureCoord_eq hz
    have hnorm : Real.exp (-t) = ‖z‖ := by
      rw [← hθ, norm_cylinderPunctureCoord]
    have hlt : Real.exp (-t) < Real.exp (-t₀) := by
      rw [hnorm]
      exact hzlt
    have ht : t₀ < t := by
      have harg := (Real.exp_lt_exp).mp hlt
      linarith
    refine ⟨⟨(t : ℂ) + Complex.I * (θ : ℂ), ?_⟩, ?_⟩
    · simpa using ht
    · exact (cylinderPunctureCoord_eq_punctureExp t θ).symm.trans hθ

/- The flat punctured-disk tail is path connected: it is the image of a convex half-plane under
   the continuous exponential carrier.  This supplies only a topological annular carrier fact,
   not the geometric finite-curvature hypothesis or Huber uniformization. -/
theorem isPathConnected_puncturedDiskTail (t₀ : ℝ) :
    IsPathConnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  let S : Set ℂ := {w : ℂ | t₀ < w.re}
  have hconv : Convex ℝ S := by
    dsimp [S]
    exact convex_halfSpace_re_gt t₀
  have hne : S.Nonempty := by
    refine ⟨(t₀ + 1 : ℂ), ?_⟩
    dsimp [S]
    change t₀ < t₀ + 1
    linarith
  have hpath : IsPathConnected S := hconv.isPathConnected hne
  have hcont : ContinuousOn punctureExp S := by
    change ContinuousOn (fun w : ℂ ↦ Complex.exp (-w)) S
    exact (Complex.continuous_exp.comp continuous_neg).continuousOn
  have hrange : Set.range (fun w : S ↦ punctureExp w) = punctureExp '' S := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have himage : IsPathConnected (punctureExp '' S) := hpath.image' hcont
  have hrange_path : IsPathConnected (Set.range (fun w : S ↦ punctureExp w)) := by
    rw [hrange]
    exact himage
  rw [← range_punctureExp_re_gt t₀]
  exact hrange_path

/- Inversion carries the path-connected punctured-disk tail to the path-connected exterior tail.
   This remains a statement about explicit flat carriers, not about a geometric end. -/
theorem isPathConnected_poleExteriorTail (t₀ : ℝ) :
    IsPathConnected {z : ℂ | Real.exp t₀ < ‖z‖} := by
  have himage := isPathConnected_puncturedDiskTail t₀
  have hcont : ContinuousOn (fun z : ℂ ↦ z⁻¹)
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
    intro z hz
    exact (continuousAt_inv₀ hz.1).continuousWithinAt
  have hinv := himage.image' hcont
  have hrange : (fun z : ℂ ↦ z⁻¹) ''
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      {z : ℂ | Real.exp t₀ < ‖z‖} := by
    change reciprocalOpenPartialHomeomorph ''
        {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} =
      {z : ℂ | Real.exp t₀ < ‖z‖}
    exact reciprocalOpenPartialHomeomorph_image_puncturedDiskTail t₀
  rw [← hrange]
  exact hinv

/- The complex puncture map has the deck-periodicity that permits passage from the cover to the
quotient angular coordinate. This is still a flat carrier identity, not a geometric-end chart. -/
theorem punctureExp_add_two_pi_mul_I (w : ℂ) :
    punctureExp (w + 2 * Real.pi * Complex.I) = punctureExp w := by
  let z : ℂ := -w
  have hperiod := Complex.exp_periodic (z - 2 * Real.pi * Complex.I)
  change Complex.exp (-(w + 2 * Real.pi * Complex.I)) = Complex.exp z
  rw [show -(w + 2 * Real.pi * Complex.I) = z - 2 * Real.pi * Complex.I by
    dsimp [z]
    ring]
  simpa using hperiod.symm

/- The two flat tail carriers have the same exact image. This identifies the complex half-plane
model with the angular quotient model at the level of sets, without identifying either with a
geometric end. -/
theorem range_punctureExp_re_gt_eq_range_cylinderPunctureCoordCircleUncurried_Ioi_of
    (t₀ : ℝ) :
    Set.range (fun w : {w : ℂ // t₀ < w.re} ↦ punctureExp w) =
      Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
        cylinderPunctureCoordCircle p.1.1 p.2) := by
  rw [range_punctureExp_re_gt,
    range_cylinderPunctureCoordCircleUncurried_Ioi_of]

/- The longitudinal real derivative of the flat puncture coordinate is its negative. This is
the elementary differential identity behind the flat conformal pullback metric. -/
theorem hasDerivAt_cylinderPunctureCoord_fst (t θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cylinderPunctureCoord s θ)
      (-cylinderPunctureCoord t θ) t := by
  have hinner : HasDerivAt
      (fun s : ℝ ↦ -((s : ℂ) + Complex.I * (θ : ℂ))) (-1) t := by
    have hraw : HasDerivAt
        (fun s : ℝ ↦ (s : ℂ) + Complex.I * (θ : ℂ)) (1 : ℂ) t := by
      exact ((hasDerivAt_id t).ofReal_comp).add_const _
    change HasDerivAt
      (-(fun s : ℝ ↦ (s : ℂ) + Complex.I * (θ : ℂ))) (-1) t
    exact hraw.neg
  simpa [cylinderPunctureCoord] using hinner.cexp

/- The angular real derivative is multiplication by `-i` on the flat puncture coordinate. -/
theorem hasDerivAt_cylinderPunctureCoord_snd (t θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cylinderPunctureCoord t s)
      (cylinderPunctureCoord t θ * (-Complex.I)) θ := by
  have hinner : HasDerivAt
      (fun s : ℝ ↦ -((t : ℂ) + Complex.I * (s : ℂ))) (-Complex.I) θ := by
    have hraw : HasDerivAt
        (fun s : ℝ ↦ (t : ℂ) + Complex.I * (s : ℂ)) Complex.I θ := by
      have hraw0 := (hasDerivAt_const θ (t : ℂ)).add
        (((hasDerivAt_id θ).ofReal_comp).const_mul Complex.I)
      simp only [id_eq] at hraw0
      have hfun :
          (fun _ : ℝ ↦ (t : ℂ)) + (fun s : ℝ ↦ Complex.I * (s : ℂ)) =
            (fun s : ℝ ↦ (t : ℂ) + Complex.I * (s : ℂ)) := by
        funext s
        rfl
      rw [hfun] at hraw0
      simpa only [zero_add, Complex.ofReal_one, mul_one] using hraw0
    change HasDerivAt
      (-(fun s : ℝ ↦ (t : ℂ) + Complex.I * (s : ℂ))) (-Complex.I) θ
    exact hraw.neg
  simpa [cylinderPunctureCoord] using hinner.cexp

/- The two flat derivative directions are orthogonal in the real inner product on `ℂ`. -/
theorem real_inner_cylinderPunctureCoord_fst_snd (t θ : ℝ) :
    ⟪(-cylinderPunctureCoord t θ), cylinderPunctureCoord t θ * (-Complex.I)⟫_ℝ = 0 := by
  rw [show cylinderPunctureCoord t θ * (-Complex.I) =
      (-Complex.I) • cylinderPunctureCoord t θ by
    simp [smul_eq_mul, mul_comm]]
  rw [show (-Complex.I) • cylinderPunctureCoord t θ =
      -(Complex.I • cylinderPunctureCoord t θ) by
    simp [smul_eq_mul]]
  rw [inner_neg_left, inner_neg_right]
  simpa using real_inner_I_smul_self ℂ (cylinderPunctureCoord t θ)

/- Both flat tangent directions have the same exact norm, namely the puncture radius. -/
theorem norm_cylinderPunctureCoord_deriv_fst_snd (t θ : ℝ) :
    ‖-cylinderPunctureCoord t θ‖ = Real.exp (-t) ∧
      ‖cylinderPunctureCoord t θ * (-Complex.I)‖ = Real.exp (-t) := by
  constructor
  · rw [norm_neg, norm_cylinderPunctureCoord]
  · rw [norm_mul, norm_neg, Complex.norm_I, norm_cylinderPunctureCoord]
    simp

/- The diagonal entries of the flat pullback Gram matrix are the squared puncture radius. -/
theorem real_inner_cylinderPunctureCoord_deriv_fst_self (t θ : ℝ) :
    ⟪(-cylinderPunctureCoord t θ), -cylinderPunctureCoord t θ⟫_ℝ = Real.exp (-2 * t) := by
  rw [real_inner_self_eq_norm_sq, norm_neg, norm_cylinderPunctureCoord]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem real_inner_cylinderPunctureCoord_deriv_snd_self (t θ : ℝ) :
    ⟪cylinderPunctureCoord t θ * (-Complex.I), cylinderPunctureCoord t θ * (-Complex.I)⟫_ℝ =
      Real.exp (-2 * t) := by
  rw [real_inner_self_eq_norm_sq]
  rw [norm_cylinderPunctureCoord_deriv_fst_snd t θ |>.2]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/- The whole flat puncture differential scales the Euclidean real inner product by exp(-2t). -/
theorem real_inner_cylinderPunctureCoord_deriv_linear_combo (t θ a b c d : ℝ) :
    ⟪a • (-cylinderPunctureCoord t θ) + b • (cylinderPunctureCoord t θ * (-Complex.I)),
      c • (-cylinderPunctureCoord t θ) + d • (cylinderPunctureCoord t θ * (-Complex.I))⟫_ℝ =
      Real.exp (-2 * t) * (a * c + b * d) := by
  have hcross := real_inner_cylinderPunctureCoord_fst_snd t θ
  have hcross' :
      ⟪cylinderPunctureCoord t θ * (-Complex.I), -cylinderPunctureCoord t θ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hcross
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_cylinderPunctureCoord_deriv_fst_self t θ, hcross, hcross',
    real_inner_cylinderPunctureCoord_deriv_snd_self t θ]
  ring

/- The reciprocal flat factor restores the Euclidean cylinder inner product. -/
theorem exp_two_mul_real_inner_cylinderPunctureCoord_deriv_linear_combo
    (t θ a b c d : ℝ) :
    Real.exp (2 * t) *
        ⟪a • (-cylinderPunctureCoord t θ) + b • (cylinderPunctureCoord t θ * (-Complex.I)),
          c • (-cylinderPunctureCoord t θ) + d • (cylinderPunctureCoord t θ * (-Complex.I))⟫_ℝ =
      a * c + b * d := by
  rw [real_inner_cylinderPunctureCoord_deriv_linear_combo]
  calc
    Real.exp (2 * t) * (Real.exp (-2 * t) * (a * c + b * d)) =
        (Real.exp (2 * t) * Real.exp (-2 * t)) * (a * c + b * d) := by ring
    _ = a * c + b * d := by
      rw [← Real.exp_add]
      have h : 2 * t + -2 * t = 0 := by ring
      rw [h]
      simp

/- The two real derivatives of the flat puncture coordinate have the exact conformal Gram
matrix `exp (-2t) * I₂`.  This is a genuine flat pullback calculation, but it is deliberately
not an induced metric statement for a geometric end. -/
theorem cylinderPunctureCoord_deriv_gram_eq_exp_neg_two_mul_identity
    (t θ : ℝ) :
    (fun i j : Fin 2 ↦
      ⟪![(-cylinderPunctureCoord t θ),
        cylinderPunctureCoord t θ * (-Complex.I)] i,
        ![(-cylinderPunctureCoord t θ),
          cylinderPunctureCoord t θ * (-Complex.I)] j⟫_ℝ) =
      (fun i j : Fin 2 ↦ if i = j then Real.exp (-2 * t) else 0) := by
  funext i j
  fin_cases i <;> fin_cases j
  · change ⟪-cylinderPunctureCoord t θ, -cylinderPunctureCoord t θ⟫_ℝ =
      Real.exp (-2 * t)
    exact real_inner_cylinderPunctureCoord_deriv_fst_self t θ
  · change ⟪-cylinderPunctureCoord t θ,
      cylinderPunctureCoord t θ * (-Complex.I)⟫_ℝ = 0
    exact real_inner_cylinderPunctureCoord_fst_snd t θ
  · rw [real_inner_comm]
    change ⟪-cylinderPunctureCoord t θ,
      cylinderPunctureCoord t θ * (-Complex.I)⟫_ℝ = 0
    exact real_inner_cylinderPunctureCoord_fst_snd t θ
  · change ⟪cylinderPunctureCoord t θ * (-Complex.I),
      cylinderPunctureCoord t θ * (-Complex.I)⟫_ℝ = Real.exp (-2 * t)
    exact real_inner_cylinderPunctureCoord_deriv_snd_self t θ

/- The puncture coordinate, viewed as a map from the real cylinder cover, has an explicit real
Frechet derivative.  This is the differential of the flat coordinate model only; it is not the
differential of a chart supplied by a geometric end. -/
def cylinderPunctureCoordUncurried : ℝ × ℝ → ℂ :=
  fun p ↦ cylinderPunctureCoord p.1 p.2

/- The flat cylinder-to-puncture map is smooth in both real coordinates.  This is still only a
model-coordinate fact; it does not make the map a chart of a geometric end. -/
theorem contDiff_cylinderPunctureCoordUncurried :
    ContDiff ℝ ∞ cylinderPunctureCoordUncurried := by
  unfold cylinderPunctureCoordUncurried cylinderPunctureCoord
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hI : ContDiff ℝ ∞ (fun _ : ℝ × ℝ ↦ (Complex.I : ℂ)) := contDiff_const
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
    ht.add (hI.mul hθ)
  exact harg.neg.cexp

def cylinderPunctureCoordUncurriedFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  ((-cylinderPunctureCoord p.1 p.2) • (1 : ℂ →L[ℝ] ℂ)).comp
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem hasFDerivAt_cylinderPunctureCoordUncurried (p : ℝ × ℝ) :
    HasFDerivAt cylinderPunctureCoordUncurried
      (cylinderPunctureCoordUncurriedFDeriv p) p := by
  have hreal := HasDerivAt.complexToReal_fderiv
    (hasDerivAt_punctureExp (Complex.equivRealProdCLM.symm p))
  have h := hreal.comp p Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
  have hfun : cylinderPunctureCoordUncurried =
      punctureExp ∘ Complex.equivRealProdCLM.symm := by
    funext q
    simp [cylinderPunctureCoordUncurried, cylinderPunctureCoord, punctureExp,
      Complex.equivRealProdCLM_symm_apply, mul_comm]
  have hderiv : cylinderPunctureCoordUncurriedFDeriv p =
      ((-punctureExp (Complex.equivRealProdCLM.symm p) • (1 : ℂ →L[ℝ] ℂ)).comp
        Complex.equivRealProdCLM.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [cylinderPunctureCoordUncurriedFDeriv, cylinderPunctureCoord, punctureExp,
      Complex.equivRealProdCLM_symm_apply, ContinuousLinearMap.comp_apply,
      mul_comm]
  rw [hfun, hderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp] using h

/- The real coordinate differential is nondegenerate everywhere.  The proof uses only the
nonvanishing exponential factor and the linear equivalence between `ℂ` and `ℝ × ℝ`. -/
theorem cylinderPunctureCoordUncurriedFDeriv_injective (p : ℝ × ℝ) :
    Function.Injective (cylinderPunctureCoordUncurriedFDeriv p) := by
  intro v w h
  have hzero : cylinderPunctureCoordUncurriedFDeriv p (v - w) = 0 := by
    rw [map_sub, h, sub_self]
  have hscaled : (-cylinderPunctureCoord p.1 p.2) •
      (Complex.equivRealProdCLM.symm (v - w)) = 0 := by
    simpa [cylinderPunctureCoordUncurriedFDeriv] using hzero
  have hfactor : (-cylinderPunctureCoord p.1 p.2) ≠ 0 := by
    exact neg_ne_zero.mpr (cylinderPunctureCoord_ne_zero p.1 p.2)
  have hcoord : Complex.equivRealProdCLM.symm (v - w) = 0 :=
    (smul_eq_zero.mp hscaled).resolve_left hfactor
  have hvw : v - w = 0 := by
    apply Complex.equivRealProdCLM.symm.injective
    simpa using hcoord
  exact sub_eq_zero.mp hvw

/- The preceding two component calculations combine into the full pullback Gram identity.  This
is the precise flat conformality statement for arbitrary real cylinder directions, still without
any claim that the coordinate is attached to a geometric end. -/
theorem real_inner_cylinderPunctureCoordUncurriedFDeriv_apply (p v w : ℝ × ℝ) :
    ⟪cylinderPunctureCoordUncurriedFDeriv p v,
      cylinderPunctureCoordUncurriedFDeriv p w⟫_ℝ =
      Real.exp (-2 * p.1) * (v.1 * w.1 + v.2 * w.2) := by
  have hv : cylinderPunctureCoordUncurriedFDeriv p v =
      v.1 • (-cylinderPunctureCoord p.1 p.2) +
        v.2 • (cylinderPunctureCoord p.1 p.2 * (-Complex.I)) := by
    simp [cylinderPunctureCoordUncurriedFDeriv,
      Complex.equivRealProdCLM_symm_apply, smul_eq_mul]
    ring
  have hw : cylinderPunctureCoordUncurriedFDeriv p w =
      w.1 • (-cylinderPunctureCoord p.1 p.2) +
        w.2 • (cylinderPunctureCoord p.1 p.2 * (-Complex.I)) := by
    simp [cylinderPunctureCoordUncurriedFDeriv,
      Complex.equivRealProdCLM_symm_apply, smul_eq_mul]
    ring
  rw [hv, hw]
  exact real_inner_cylinderPunctureCoord_deriv_linear_combo p.1 p.2 v.1 v.2 w.1 w.2

theorem exp_two_mul_real_inner_cylinderPunctureCoordUncurriedFDeriv_apply
    (p v w : ℝ × ℝ) :
    Real.exp (2 * p.1) *
        ⟪cylinderPunctureCoordUncurriedFDeriv p v,
          cylinderPunctureCoordUncurriedFDeriv p w⟫_ℝ =
      v.1 * w.1 + v.2 * w.2 := by
  rw [real_inner_cylinderPunctureCoordUncurriedFDeriv_apply]
  calc
    Real.exp (2 * p.1) *
        (Real.exp (-2 * p.1) * (v.1 * w.1 + v.2 * w.2)) =
        (Real.exp (2 * p.1) * Real.exp (-2 * p.1)) *
          (v.1 * w.1 + v.2 * w.2) := by ring
    _ = v.1 * w.1 + v.2 * w.2 := by
      rw [← Real.exp_add]
      have h : 2 * p.1 + -2 * p.1 = 0 := by ring
      rw [h]
      simp

/- The reciprocal pole coordinate is the explicit flat model whose pullback metric has the
   paper's growing factor `exp (2t)`.  This is still a model map on the cylinder cover: no
   geometric end chart or induced metric is being constructed here. -/

def cylinderPoleCoordUncurried : ℝ × ℝ → ℂ :=
  fun p ↦ cylinderPoleCoord p.1 p.2

def cylinderPoleCoordUncurriedFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (cylinderPoleCoord p.1 p.2 • (1 : ℂ →L[ℝ] ℂ)).comp
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem contDiff_cylinderPoleCoordUncurried :
    ContDiff ℝ ∞ cylinderPoleCoordUncurried := by
  unfold cylinderPoleCoordUncurried cylinderPoleCoord
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hI : ContDiff ℝ ∞ (fun _ : ℝ × ℝ ↦ (Complex.I : ℂ)) := contDiff_const
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
    ht.add (hI.mul hθ)
  exact harg.cexp

theorem hasFDerivAt_cylinderPoleCoordUncurried (p : ℝ × ℝ) :
    HasFDerivAt cylinderPoleCoordUncurried
      (cylinderPoleCoordUncurriedFDeriv p) p := by
  have hreal := HasDerivAt.complexToReal_fderiv
    (Complex.hasDerivAt_exp (Complex.equivRealProdCLM.symm p))
  have h := hreal.comp p Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
  have hfun : cylinderPoleCoordUncurried =
      Complex.exp ∘ Complex.equivRealProdCLM.symm := by
    funext q
    simp only [cylinderPoleCoordUncurried, Function.comp_apply, cylinderPoleCoord,
      Complex.equivRealProdCLM_symm_apply]
    congr 1
    ring
  have hderiv : cylinderPoleCoordUncurriedFDeriv p =
      ((Complex.exp (Complex.equivRealProdCLM.symm p) • (1 : ℂ →L[ℝ] ℂ)).comp
        Complex.equivRealProdCLM.symm.toContinuousLinearMap) := by
    have hcoord : cylinderPoleCoord p.1 p.2 =
        Complex.exp (Complex.equivRealProdCLM.symm p) := by
      simp only [cylinderPoleCoord, Complex.equivRealProdCLM_symm_apply]
      congr 1
      ring
    unfold cylinderPoleCoordUncurriedFDeriv
    change ((cylinderPoleCoord p.1 p.2 • (1 : ℂ →L[ℝ] ℂ)).comp
      Complex.equivRealProdCLM.symm.toContinuousLinearMap) =
      ((Complex.exp (Complex.equivRealProdCLM.symm p) • (1 : ℂ →L[ℝ] ℂ)).comp
        Complex.equivRealProdCLM.symm.toContinuousLinearMap)
    rw [hcoord]
  rw [hfun, hderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp] using h

theorem real_inner_cylinderPoleCoordUncurriedFDeriv_apply (p v w : ℝ × ℝ) :
    ⟪cylinderPoleCoordUncurriedFDeriv p v,
      cylinderPoleCoordUncurriedFDeriv p w⟫_ℝ =
      Real.exp (2 * p.1) * (v.1 * w.1 + v.2 * w.2) := by
  have hv : cylinderPoleCoordUncurriedFDeriv p v =
      v.1 • cylinderPoleCoord p.1 p.2 +
        v.2 • (cylinderPoleCoord p.1 p.2 * Complex.I) := by
    simp [cylinderPoleCoordUncurriedFDeriv,
      Complex.equivRealProdCLM_symm_apply, smul_eq_mul]
    ring
  have hw : cylinderPoleCoordUncurriedFDeriv p w =
      w.1 • cylinderPoleCoord p.1 p.2 +
        w.2 • (cylinderPoleCoord p.1 p.2 * Complex.I) := by
    simp [cylinderPoleCoordUncurriedFDeriv,
      Complex.equivRealProdCLM_symm_apply, smul_eq_mul]
    ring
  have hcross :
      ⟪cylinderPoleCoord p.1 p.2, cylinderPoleCoord p.1 p.2 * Complex.I⟫_ℝ = 0 := by
    rw [show cylinderPoleCoord p.1 p.2 * Complex.I =
        Complex.I • cylinderPoleCoord p.1 p.2 by simp [smul_eq_mul, mul_comm]]
    exact real_inner_I_smul_self ℂ _
  have hcross' :
      ⟪cylinderPoleCoord p.1 p.2 * Complex.I, cylinderPoleCoord p.1 p.2⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hcross
  have hdiag :
      ⟪cylinderPoleCoord p.1 p.2, cylinderPoleCoord p.1 p.2⟫_ℝ = Real.exp (2 * p.1) := by
    rw [real_inner_self_eq_norm_sq, norm_cylinderPoleCoord]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hdiag' :
      ⟪cylinderPoleCoord p.1 p.2 * Complex.I,
        cylinderPoleCoord p.1 p.2 * Complex.I⟫_ℝ = Real.exp (2 * p.1) := by
    rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, norm_cylinderPoleCoord]
    simp only [mul_one]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hv, hw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hdiag, hcross, hcross', hdiag']
  ring

theorem cylinderPoleCoordUncurried_pullback_metric_eq_exp_two_mul_euclidean
    (p v w : ℝ × ℝ) :
    ⟪cylinderPoleCoordUncurriedFDeriv p v,
      cylinderPoleCoordUncurriedFDeriv p w⟫_ℝ =
      Real.exp (2 * p.1) * (v.1 * w.1 + v.2 * w.2) :=
  real_inner_cylinderPoleCoordUncurriedFDeriv_apply p v w

/-- info: 'SteklovLean.HuberOssermanBridge.injective_cylinderPoleCoordCircleUncurried_Ioi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.injective_cylinderPoleCoordCircleUncurried_Ioi

end SteklovLean.HuberOssermanBridge

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart_apply

/-- info: 'SteklovLean.HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply

/-- info: 'SteklovLean.HuberOssermanBridge.norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply

/-- info: 'SteklovLean.HuberOssermanBridge.log_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.log_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply

/-- info: 'SteklovLean.HuberOssermanBridge.le_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.le_norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply_iff

/-- info: 'SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_puncture_and_pole_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_puncture_and_pole_norm

/-- info: 'SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_puncture_coordinate_nhds_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_puncture_coordinate_nhds_zero

/-- info: 'SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_pole_coordinate_cocompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.tendsto_topologicalAnnularChart_pole_coordinate_cocompact

/-- info: 'SteklovLean.HuberOssermanBridge.conformalAt_punctureExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.conformalAt_punctureExp

/-- info: 'SteklovLean.HuberOssermanBridge.norm_deriv_punctureExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_deriv_punctureExp

/-- info: 'SteklovLean.HuberOssermanBridge.sq_norm_deriv_punctureExp_mul_exp_two_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.sq_norm_deriv_punctureExp_mul_exp_two_re

/-- info: 'SteklovLean.HuberOssermanBridge.punctureOpenPartialHomeomorph_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.punctureOpenPartialHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanBridge.punctureOpenPartialHomeomorph_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.punctureOpenPartialHomeomorph_symm_apply

/-- info: 'SteklovLean.HuberOssermanBridge.punctureExp_punctureLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.punctureExp_punctureLog

/-- info: 'SteklovLean.HuberOssermanBridge.punctureLog_punctureExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.punctureLog_punctureExp

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_eq_punctureExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_eq_punctureExp

/-- info: 'SteklovLean.HuberOssermanBridge.hasDerivAt_punctureExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.hasDerivAt_punctureExp

/-- info: 'SteklovLean.HuberOssermanBridge.deriv_punctureExp_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.deriv_punctureExp_ne_zero

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_ne_zero

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_log_eq_inv_mul_exp_neg_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_log_eq_inv_mul_exp_neg_I

/-- info: 'SteklovLean.HuberOssermanBridge.zpow_neg_one_cylinderPunctureCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.zpow_neg_one_cylinderPunctureCoord

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoord_eq_zpow_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoord_eq_zpow_neg_one

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPoleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPoleCoord

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_mul_cylinderPoleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_mul_cylinderPoleCoord

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoord_add_two_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoord_add_two_pi

/-- info: 'SteklovLean.HuberOssermanBridge.periodic_cylinderPoleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.periodic_cylinderPoleCoord

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoordCircle_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoordCircle_coe

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPoleCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPoleCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoord

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord_pos

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_add_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_add_two_pi

/-- info: 'SteklovLean.HuberOssermanBridge.periodic_cylinderPunctureCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.periodic_cylinderPunctureCoord

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoord

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_coe

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_ne_zero

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle

/-- info: 'SteklovLean.HuberOssermanBridge.injective_cylinderPunctureCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.injective_cylinderPunctureCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.isClosedEmbedding_cylinderPunctureCoordCircle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isClosedEmbedding_cylinderPunctureCoordCircle

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordCircleUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.injective_cylinderPunctureCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.injective_cylinderPunctureCoordCircleUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried_Ioi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried_Ioi

/-- info: 'SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried_Ioi_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_cylinderPunctureCoordCircleUncurried_Ioi_of

/-- info: 'SteklovLean.HuberOssermanBridge.isOpen_range_cylinderPunctureCoordCircleUncurried_Ioi_of'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isOpen_range_cylinderPunctureCoordCircleUncurried_Ioi_of

/-- info: 'SteklovLean.HuberOssermanBridge.measurableSet_range_cylinderPunctureCoordCircleUncurried_Ioi_of'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.measurableSet_range_cylinderPunctureCoordCircleUncurried_Ioi_of

/-- info: 'SteklovLean.HuberOssermanBridge.range_cylinderPoleCoordCircleUncurried_Ioi_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_cylinderPoleCoordCircleUncurried_Ioi_of

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircleUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircleUncurried_Ioi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPoleCoordCircleUncurried_Ioi

/-- info: 'SteklovLean.HuberOssermanBridge.range_punctureExp_re_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_punctureExp_re_pos

/-- info: 'SteklovLean.HuberOssermanBridge.range_punctureExp_re_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_punctureExp_re_gt

/-- info: 'SteklovLean.HuberOssermanBridge.punctureExp_add_two_pi_mul_I' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.punctureExp_add_two_pi_mul_I

/-- info: 'SteklovLean.HuberOssermanBridge.range_punctureExp_re_gt_eq_range_cylinderPunctureCoordCircleUncurried_Ioi_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.range_punctureExp_re_gt_eq_range_cylinderPunctureCoordCircleUncurried_Ioi_of

/-- info: 'SteklovLean.HuberOssermanBridge.hasDerivAt_cylinderPunctureCoord_fst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.hasDerivAt_cylinderPunctureCoord_fst

/-- info: 'SteklovLean.HuberOssermanBridge.hasDerivAt_cylinderPunctureCoord_snd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.hasDerivAt_cylinderPunctureCoord_snd

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_fst_snd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_fst_snd

/-- info: 'SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord_deriv_fst_snd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_cylinderPunctureCoord_deriv_fst_snd

/-! The flat puncture differential has the exact diagonal Gram entries. -/

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_fst_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_fst_self

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_snd_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_snd_self

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_linear_combo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoord_deriv_linear_combo

/-- info: 'SteklovLean.HuberOssermanBridge.exp_two_mul_real_inner_cylinderPunctureCoord_deriv_linear_combo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.exp_two_mul_real_inner_cylinderPunctureCoord_deriv_linear_combo

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_deriv_gram_eq_exp_neg_two_mul_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_deriv_gram_eq_exp_neg_two_mul_identity

/-- info: 'SteklovLean.HuberOssermanBridge.hasFDerivAt_cylinderPunctureCoordUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.hasFDerivAt_cylinderPunctureCoordUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.contDiff_cylinderPunctureCoordUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.contDiff_cylinderPunctureCoordUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordUncurriedFDeriv_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordUncurriedFDeriv_injective

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoordUncurriedFDeriv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPunctureCoordUncurriedFDeriv_apply

/-- info: 'SteklovLean.HuberOssermanBridge.exp_two_mul_real_inner_cylinderPunctureCoordUncurriedFDeriv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.exp_two_mul_real_inner_cylinderPunctureCoordUncurriedFDeriv_apply

/-- info: 'SteklovLean.HuberOssermanBridge.tendsto_cylinderPunctureCoord_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.tendsto_cylinderPunctureCoord_atTop

/-- info: 'SteklovLean.HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured

/-- info: 'SteklovLean.HuberOssermanBridge.sq_norm_cylinderPunctureCoord_mul_exp_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.sq_norm_cylinderPunctureCoord_mul_exp_two

/-- info: 'SteklovLean.HuberOssermanBridge.exists_cylinderPunctureCoord_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.exists_cylinderPunctureCoord_eq

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv_symm_fst_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv_symm_fst_val

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordCircleUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordTailEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordTailEquiv

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailInv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailInv

/-- info: 'SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordTailInv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.continuous_cylinderPunctureCoordTailInv

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_eq_of_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoord_eq_of_nonzero

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv_symm_eq_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailEquiv_symm_eq_inv

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPunctureCoordTailHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.puncturedDiskTailToPoleExteriorHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.puncturedDiskTailToPoleExteriorHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoordTailHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoordTailHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoordTailHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoordTailHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanBridge.conformalAt_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.conformalAt_reciprocal

/-- info: 'SteklovLean.HuberOssermanBridge.isOpen_puncturedDiskTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isOpen_puncturedDiskTail

/-- info: 'SteklovLean.HuberOssermanBridge.isOpen_poleExteriorTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isOpen_poleExteriorTail

/-- info: 'SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanBridge.conformalAt_reciprocalOpenPartialHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.conformalAt_reciprocalOpenPartialHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph_image_puncturedDiskTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.reciprocalOpenPartialHomeomorph_image_puncturedDiskTail

/-- info: 'SteklovLean.HuberOssermanBridge.norm_deriv_reciprocalOpenPartialHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_deriv_reciprocalOpenPartialHomeomorph

/-- info: 'SteklovLean.HuberOssermanBridge.norm_deriv_reciprocalOpenPartialHomeomorph_at_punctureCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.norm_deriv_reciprocalOpenPartialHomeomorph_at_punctureCoord

/-- info: 'SteklovLean.HuberOssermanBridge.isPathConnected_puncturedDiskTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isPathConnected_puncturedDiskTail

/-- info: 'SteklovLean.HuberOssermanBridge.isPathConnected_puncturedDiskTailSubtype' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isPathConnected_puncturedDiskTailSubtype

/-- info: 'SteklovLean.HuberOssermanBridge.isPathConnected_poleExteriorTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.isPathConnected_poleExteriorTail

/- The reciprocal pole-coordinate model is audited separately from the puncture-coordinate model:
its derivative and pullback Gram identity are ordinary theorem dependencies only. -/
/-- info: 'SteklovLean.HuberOssermanBridge.contDiff_cylinderPoleCoordUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.contDiff_cylinderPoleCoordUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.hasFDerivAt_cylinderPoleCoordUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.hasFDerivAt_cylinderPoleCoordUncurried

/-- info: 'SteklovLean.HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.real_inner_cylinderPoleCoordUncurriedFDeriv_apply

/-- info: 'SteklovLean.HuberOssermanBridge.cylinderPoleCoordUncurried_pullback_metric_eq_exp_two_mul_euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.cylinderPoleCoordUncurried_pullback_metric_eq_exp_two_mul_euclidean

/-- info: 'SteklovLean.HuberOssermanBridge.injective_cylinderPoleCoordCircleUncurried' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanBridge.injective_cylinderPoleCoordCircleUncurried

end AxiomCheck
