module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Group.Lemmas
public import SteklovLean.HuberOssermanBridge

@[expose] public section

/-!
# Meromorphic simple-pole prerequisites for the Huber--Osserman route

This module isolates a standard complex-analysis consequence usable *after* an Osserman-type
argument has established meromorphicity and a simple pole.  It does not prove that a geometric
minimal end has either property, and it does not construct a Weierstrass representation.
-/

noncomputable section

open scoped Topology ComplexConjugate
open Filter

namespace SteklovLean.HuberOssermanMeromorphic

/- The explicit reciprocal coordinate is a genuine simple-pole model in Mathlib's meromorphic
   API.  This is a standard flat model witness only; it is not the meromorphic coordinate of a
   geometric end and does not supply the missing Osserman implication. -/
theorem meromorphicAt_reciprocal_model : MeromorphicAt (fun z : ℂ ↦ z⁻¹) 0 := by
  fun_prop

theorem meromorphicOrderAt_reciprocal_model :
    meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) 0 = (-1 : ℤ) := by
  have h := meromorphicOrderAt_inv (f := (id : ℂ → ℂ)) (x := (0 : ℂ))
  change meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) 0 = -meromorphicOrderAt id 0 at h
  simpa using h

theorem meromorphicTrailingCoeffAt_reciprocal_model :
    meromorphicTrailingCoeffAt (fun z : ℂ ↦ z⁻¹) 0 = 1 := by
  have h := meromorphicTrailingCoeffAt_fun_inv (f := (id : ℂ → ℂ)) (x := (0 : ℂ))
  change meromorphicTrailingCoeffAt (fun z : ℂ ↦ z⁻¹) 0 =
    (meromorphicTrailingCoeffAt id 0)⁻¹ at h
  have hid : meromorphicTrailingCoeffAt (id : ℂ → ℂ) 0 = 1 := by
    convert (meromorphicTrailingCoeffAt_id_sub_const (𝕜 := ℂ) (x := (0 : ℂ)) (y := 0)) using 1
    · congr 1
      funext z
      simp
    · simp
  rw [hid] at h
  simpa using h

/-- A meromorphic complex function of order `-1` has an analytic nonvanishing simple-pole factor.
This is the standard local normal form behind the leading coefficient in the Osserman stage. -/
theorem exists_analytic_simplePole_factor {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (horder : meromorphicOrderAt f z₀ = (-1 : ℤ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] z₀, f z = (z - z₀) ^ (-1 : ℤ) • g z := by
  exact (meromorphicOrderAt_eq_int_iff hf).mp horder

/-- A supplied meromorphic simple pole at zero has the local Laurent normal form
`f(zeta) = zeta⁻¹ (c + zeta h(zeta))`, where `c` is its actual trailing coefficient and `h` is
analytic.  This is the standard complex-analysis part of a possible Osserman normal form only;
it does not establish a meromorphic coordinate function from a geometric end. -/
theorem exists_analytic_laurent_remainder_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ᶠ z in 𝓝[≠] 0,
        f z = z ^ (-1 : ℤ) • (meromorphicTrailingCoeffAt f 0 + z • h z) := by
  obtain ⟨g, hg, hg_ne, hfg⟩ := exists_analytic_simplePole_factor hf horder
  obtain ⟨h, hh, hgh⟩ := hg.exists_eq_sum_add_pow_mul 1
  have hcoeff : meromorphicTrailingCoeffAt f 0 = g 0 :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne hfg
  refine ⟨h, hh, ?_⟩
  filter_upwards [hfg] with z hfgz
  rw [hfgz, hgh z]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, one_smul, iteratedDeriv_zero, pow_one]
  rw [← hcoeff]
  simp

/-- The holomorphic branch of a supplied simple pole has the full one-pole Laurent form
`c₋₁/zeta + c₀ + zeta h(zeta)` near the puncture.  This is a standard analytic component of
the desired Osserman normal form, but it neither constructs the meromorphic planar coordinate
nor supplies its independent conjugate-holomorphic branch from a geometric minimal end. -/
theorem exists_analytic_holomorphic_onePole_normalForm_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    ∃ c₀ : ℂ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ᶠ z in 𝓝[≠] 0,
        f z = z ^ (-1 : ℤ) • meromorphicTrailingCoeffAt f 0 + c₀ + z • h z := by
  obtain ⟨g, hg, hg_ne, hfg⟩ := exists_analytic_simplePole_factor hf horder
  obtain ⟨h, hh, hgh⟩ := hg.exists_eq_sum_add_pow_mul 2
  have hcoeff : meromorphicTrailingCoeffAt f 0 = g 0 :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne hfg
  refine ⟨iteratedDeriv 1 g 0, h, hh, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with z hfgz hz
  change z ≠ 0 at hz
  rw [hfgz, hgh z]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_one, Nat.cast_one,
    pow_one, smul_add, smul_smul, pow_two]
  rw [← hcoeff]
  simp only [sub_zero, zpow_neg_one, smul_eq_mul]
  field_simp [hz]
  ring_nf

/- A third-order Taylor expansion of the analytic pole factor exposes the first decaying
   cylindrical mode and leaves an explicit quadratic puncture remainder.  This is the local
   complex-analysis statement needed before an `O(r⁻²)` estimate can even be formulated; it still
   starts from a supplied meromorphic simple pole and is not an Osserman theorem. -/
theorem exists_analytic_holomorphic_onePole_normalForm_with_quadratic_remainder
    {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    ∃ c₀ c₁ : ℂ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ᶠ z in 𝓝[≠] 0,
        f z = z ^ (-1 : ℤ) • meromorphicTrailingCoeffAt f 0 + c₀ + z • c₁ + z ^ 2 • h z := by
  obtain ⟨g, hg, hg_ne, hfg⟩ := exists_analytic_simplePole_factor hf horder
  obtain ⟨h, hh, hgh⟩ := hg.exists_eq_sum_add_pow_mul 3
  have hcoeff : meromorphicTrailingCoeffAt f 0 = g 0 :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne hfg
  refine ⟨iteratedDeriv 1 g 0, iteratedDeriv 2 g 0 / 2, h, hh, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin] with z hfgz hz
  change z ≠ 0 at hz
  rw [hfgz, hgh z]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, pow_two,
    smul_add, smul_smul]
  rw [← hcoeff]
  simp only [sub_zero, zpow_neg_one, smul_eq_mul]
  field_simp [hz]
  ring_nf

/-- Combining a supplied holomorphic simple-pole branch with a supplied analytic branch that
vanishes at the puncture gives the formal shape
`c₋₁/zeta + c₀ + zeta h₁(zeta) + conjugate(zeta h₂(zeta))`.  This is a conditional
complex-analysis assembly only: it does not obtain either branch from Weierstrass data or from
the embedded graphical geometry of a paper end. -/
theorem exists_analytic_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ z in 𝓝[≠] 0,
        f z + conj (g z) =
          z ^ (-1 : ℤ) • meromorphicTrailingCoeffAt f 0 + c₀ + z • h₁ z +
            conj (z • h₂ z) := by
  obtain ⟨c₀, h₁, hh₁, hfshape⟩ :=
    exists_analytic_holomorphic_onePole_normalForm_of_meromorphicOrder_eq_neg_one hf horder
  obtain ⟨h₂, hh₂, hgshape⟩ := hg.exists_eq_sum_add_pow_mul 1
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hfshape] with z hfz
  rw [hfz, hgshape z]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, one_smul, iteratedDeriv_zero, pow_one, hg_zero, zero_add]

/- Applying the same Taylor bookkeeping one order further isolates the two root-one terms and
   leaves quadratic remainders in both analytic branches.  This is still a supplied local
   complex-analysis normal form; the geometric Weierstrass/Osserman implication is absent. -/
theorem exists_analytic_onePole_plus_conj_normalForm_with_quadratic_remainder
    {f g : ℂ → ℂ} (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ z in 𝓝[≠] 0,
        f z + conj (g z) =
          z ^ (-1 : ℤ) • meromorphicTrailingCoeffAt f 0 + c₀ + z • c₁ + conj (z • c₂) +
            z ^ 2 • h₁ z + conj (z ^ 2 • h₂ z) := by
  obtain ⟨c₀, c₁, h₁, hh₁, hfshape⟩ :=
    exists_analytic_holomorphic_onePole_normalForm_with_quadratic_remainder hf horder
  obtain ⟨h₂, hh₂, hgshape⟩ := hg.exists_eq_sum_add_pow_mul 2
  refine ⟨c₀, c₁, iteratedDeriv 1 g 0, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hfshape, self_mem_nhdsWithin] with z hfz hz
  change z ≠ 0 at hz
  have hgz := hgshape z
  rw [hfz, hgz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, pow_two, hg_zero, zero_add, map_add, map_smul,
    map_pow]
  ring

/-- The explicitly conditional one-pole-plus-conjugate normal form has a compiled flat-cylinder
consumer: its pole term becomes `exp (t+i theta) c₋₁` under `zeta = exp (-(t+i theta))`.
This transfers only an existing complex-plane normal form to the flat coordinate; it does not
uniformize a geometric end or transfer the paper's harmonic equation. -/
theorem exists_cylinder_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ} (θ : ℝ)
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop,
        f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) =
          Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_analytic_onePole_plus_conj_normalForm hf horder hg hg_zero
  have hcoord : Tendsto (fun t ↦ HuberOssermanBridge.cylinderPunctureCoord t θ)
      atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (HuberOssermanBridge.tendsto_cylinderPunctureCoord_atTop θ) (by
        filter_upwards with t
        change HuberOssermanBridge.cylinderPunctureCoord t θ ≠ 0
        exact HuberOssermanBridge.cylinderPunctureCoord_ne_zero t θ)
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hcoord.eventually hform] with t ht
  rw [ht, HuberOssermanBridge.zpow_neg_one_cylinderPunctureCoord]
  simp only [smul_eq_mul]

/-- The conditional one-pole-plus-conjugate form is eventually valid on one whole cylinder
tail, uniformly in the angular coordinate.  This is the precise local-to-cylinder transport
needed by a later genuine Osserman input; it still neither supplies that input nor identifies a
geometric end with this cylinder. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) =
          Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_analytic_onePole_plus_conj_normalForm hf horder hg hg_zero
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured
      _ hform] with t ht θ
  rw [ht θ, HuberOssermanBridge.zpow_neg_one_cylinderPunctureCoord]
  simp only [smul_eq_mul]

/- The quadratic puncture remainder survives the same flat-cylinder substitution.  This is the
   exact conditional analytic shape behind an `O(exp(-2t))` remainder; no bound is inferred until
   boundedness of the two analytic remainder factors is supplied or proved separately. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) =
          HuberOssermanBridge.cylinderPoleCoord t θ *
              meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂) +
            HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
                h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
              h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)) := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_analytic_onePole_plus_conj_normalForm_with_quadratic_remainder
      hf horder hg hg_zero
  refine ⟨c₀, c₁, c₂, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured
      _ hform] with t ht θ
  have h := ht θ
  rw [HuberOssermanBridge.zpow_neg_one_cylinderPunctureCoord] at h
  simpa [HuberOssermanBridge.cylinderPoleCoord, smul_eq_mul] using h

/- The same conditional all-angle normal form can use the named flat pole coordinate.  This is a
purely notationally aligned consumer of the preceding theorem, not a geometric Osserman result. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) =
          HuberOssermanBridge.cylinderPoleCoord t θ *
              meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm hf horder hg hg_zero
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hform] with t ht θ
  simpa [HuberOssermanBridge.cylinderPoleCoord] using ht θ

/- The named pole form also descends to the actual angular circle used by the Fourier carriers. -/
theorem exists_circle_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : AddCircle (2 * Real.pi),
        f (HuberOssermanBridge.cylinderPunctureCoordCircle t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoordCircle t θ)) =
          HuberOssermanBridge.cylinderPoleCoordCircle t θ *
              meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoordCircle t θ *
              h₁ (HuberOssermanBridge.cylinderPunctureCoordCircle t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoordCircle t θ *
              h₂ (HuberOssermanBridge.cylinderPunctureCoordCircle t θ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord
      hf horder hg hg_zero
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hform] with t ht θ
  obtain ⟨φ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  simpa [HuberOssermanBridge.cylinderPunctureCoordCircle_coe,
    HuberOssermanBridge.cylinderPoleCoordCircle_coe] using ht φ

/-- A supplied annular chart pulls the conditional circle normal form back to its own points.
The radial threshold is made explicit, and the pole term is expressed through the transported
exterior-pole carrier.  This is a chart-consumption theorem only: it does not produce the annular
chart, meromorphic Weierstrass data, or the embedded-end multiplicity-one implication. -/
theorem exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_named_poleCoord
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi))
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∃ T : ℝ, ∀ x : X, T ≤ (hX x).1.1 →
        f (HuberOssermanBridge.cylinderPunctureCoordCircle
            (hX x).1.1 (hX x).2) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoordCircle
              (hX x).1.1 (hX x).2)) =
          (HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart
              t₀ hX x : ℂ) * meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoordCircle
                (hX x).1.1 (hX x).2 *
              h₁ (HuberOssermanBridge.cylinderPunctureCoordCircle
                (hX x).1.1 (hX x).2) +
            conj (HuberOssermanBridge.cylinderPunctureCoordCircle
              (hX x).1.1 (hX x).2 *
              h₂ (HuberOssermanBridge.cylinderPunctureCoordCircle
                (hX x).1.1 (hX x).2)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_circle_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord
      hf horder hg hg_zero
  rw [Filter.eventually_atTop] at hform
  obtain ⟨T, hT⟩ := hform
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, T, ?_⟩
  intro x hx
  have h := hT (hX x).1.1 hx (hX x).2
  simpa [HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply,
    HuberOssermanBridge.cylinderPoleCoordTailHomeomorph_apply] using h

/- The same conditional normal form can expose both transported chart maps explicitly.  This is
   an interface-alignment theorem only: the annular chart and the meromorphic data remain supplied
   hypotheses, so no Huber or Osserman implication is being asserted. -/
theorem exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_transported_coordinates
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi))
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∃ T : ℝ, ∀ x : X, T ≤ (hX x).1.1 →
        f (HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
            t₀ hX x : ℂ) +
            conj (g (HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
              t₀ hX x : ℂ)) =
          (HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart
              t₀ hX x : ℂ) * meromorphicTrailingCoeffAt f 0 + c₀ +
            (HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
                t₀ hX x : ℂ) *
              h₁ (HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
                t₀ hX x : ℂ) +
            conj ((HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
              t₀ hX x : ℂ) *
              h₂ (HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart
                t₀ hX x : ℂ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, T, hT⟩ :=
    exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_named_poleCoord
      t₀ hX hf horder hg hg_zero
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, T, ?_⟩
  intro x hx
  have h := hT x hx
  simpa [HuberOssermanBridge.puncturedDiskTailHomeomorph_of_topologicalAnnularChart_apply,
    HuberOssermanBridge.cylinderPunctureCoordTailHomeomorph,
    HuberOssermanBridge.cylinderPunctureCoordTailEquiv_apply] using h

/-- The leading pole term has the exact real two-mode decomposition used by the polar graph
coefficient interface.  This is an elementary consequence of the complex exponential formula;
it does not identify the coefficient with a geometric end coefficient or prove the Osserman
normal form. -/
theorem realPart_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin
    (t θ : ℝ) (c : ℂ) :
    (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c).re =
      Real.exp t * (c.re * Real.cos θ - c.im * Real.sin θ) := by
  have hθ : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have hcos : (Complex.cos (θ : ℂ)).re = Real.cos θ := by
    rw [← Complex.ofReal_cos]
    rfl
  have hsin : (Complex.sin (θ : ℂ)).re = Real.sin θ := by
    rw [← Complex.ofReal_sin]
    rfl
  rw [Complex.exp_add, hθ, Complex.exp_mul_I]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, hcos, hsin]
  ring

/-- The imaginary component of the same pole term supplies the companion two-mode formula.
This is still only a flat complex-analysis consumer; the geometric Weierstrass bridge remains
an explicit missing hypothesis. -/
theorem im_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin
    (t θ : ℝ) (c : ℂ) :
    (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c).im =
      Real.exp t * (c.re * Real.sin θ + c.im * Real.cos θ) := by
  have hθ : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have hcos : (Complex.cos (θ : ℂ)).re = Real.cos θ := by
    rw [← Complex.ofReal_cos]
    rfl
  have hsin : (Complex.sin (θ : ℂ)).re = Real.sin θ := by
    rw [← Complex.ofReal_sin]
    rfl
  rw [Complex.exp_add, hθ, Complex.exp_mul_I]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, hcos, hsin]
  ring

/-- Taking real parts of the conditional one-pole normal form exposes the exact real dipole
coefficient and leaves the analytic remainder explicit.  This is a coefficient-level consumer of
the supplied meromorphic normal form; it does not identify the coefficient with a geometric end
or prove the Osserman implication. -/
theorem exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        (f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))).re =
          Real.exp t *
              (meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
            Real.exp t *
              (meromorphicTrailingCoeffAt f 0).im * Real.sin θ +
            c₀.re +
            (HuberOssermanBridge.cylinderPunctureCoord t θ *
                h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
                h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))).re := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm hf horder hg hg_zero
  refine ⟨c₀, h₁, h₂, hh₁, hh₂, ?_⟩
  filter_upwards [hform] with t ht θ
  have hre := congrArg Complex.re (ht θ)
  simp only [Complex.add_re, realPart_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin] at hre
  simp only [Complex.add_re]
  convert hre using 1 <;> ring

/-- The leading coefficient of a finite-order meromorphic simple pole is nonzero. -/
theorem meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (horder : meromorphicOrderAt f z₀ = (-1 : ℤ)) :
    meromorphicTrailingCoeffAt f z₀ ≠ 0 := by
  apply hf.meromorphicTrailingCoeffAt_ne_zero
  rw [horder]
  simp

/-- Multiplying a meromorphic simple pole by its local coordinate converges to its nonzero
trailing coefficient. -/
theorem tendsto_coordinate_mul_of_meromorphicOrder_eq_neg_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (horder : meromorphicOrderAt f z₀ = (-1 : ℤ)) :
    Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (meromorphicTrailingCoeffAt f z₀)) := by
  change Tendsto ((fun z : ℂ ↦ z - z₀) * f) (𝓝[≠] z₀) (𝓝 (meromorphicTrailingCoeffAt f z₀))
  have h := hf.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [horder] at h
  simpa [Pi.smul_apply] using h

/-- A meromorphic simple pole at the puncture has its leading coefficient as a cylinder-end
limit after the *flat* coordinate `zeta = exp (-(t+i theta))`.  This transports an existing
complex-analysis limit only; it does not identify this coordinate with a geometric end or supply
a Weierstrass function for the paper surface. -/
theorem tendsto_cylinder_coordinate_mul_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ} (θ : ℝ)
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    Tendsto
      (fun t ↦ HuberOssermanBridge.cylinderPunctureCoord t θ *
        f (HuberOssermanBridge.cylinderPunctureCoord t θ))
      atTop (𝓝 (meromorphicTrailingCoeffAt f 0)) := by
  have hlimit := tendsto_coordinate_mul_of_meromorphicOrder_eq_neg_one hf horder
  convert hlimit.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (HuberOssermanBridge.tendsto_cylinderPunctureCoord_atTop θ) (by
      filter_upwards with t
      change HuberOssermanBridge.cylinderPunctureCoord t θ ≠ 0
      exact HuberOssermanBridge.cylinderPunctureCoord_ne_zero t θ)) using 1
  simp [Function.comp_def]

/-- Along a fixed-angle flat cylinder ray, a meromorphic simple pole has exactly exponential
leading norm growth.  This is still only the complex-plane consequence of a supplied simple
pole; it does not identify the function with a geometric coordinate of the paper end. -/
theorem tendsto_exp_neg_mul_norm_cylinder_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ} (θ : ℝ)
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    Tendsto
      (fun t ↦ Real.exp (-t) * ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ)‖)
      atTop (𝓝 ‖meromorphicTrailingCoeffAt f 0‖) := by
  simpa [norm_mul, HuberOssermanBridge.norm_cylinderPunctureCoord] using
    (tendsto_cylinder_coordinate_mul_of_meromorphicOrder_eq_neg_one θ hf horder).norm

/-- The nonzero leading coefficient of a supplied meromorphic simple pole gives an eventual
two-sided exponential amplitude estimate on every fixed-angle flat cylinder ray.  This is not
an Osserman multiplicity-one result: meromorphicity and pole order remain explicit inputs. -/
theorem eventually_cylinder_norm_between_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ} (θ : ℝ)
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    ∀ᶠ t in atTop,
      ‖meromorphicTrailingCoeffAt f 0‖ / 2 ≤
        Real.exp (-t) * ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ∧
      Real.exp (-t) * ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ≤
        3 * ‖meromorphicTrailingCoeffAt f 0‖ / 2 := by
  have hcoeff : 0 < ‖meromorphicTrailingCoeffAt f 0‖ :=
    norm_pos_iff.mpr (meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one hf horder)
  have hlimit := tendsto_exp_neg_mul_norm_cylinder_of_meromorphicOrder_eq_neg_one θ hf horder
  have hlow : ‖meromorphicTrailingCoeffAt f 0‖ / 2 < ‖meromorphicTrailingCoeffAt f 0‖ := by
    linarith
  have hupp : ‖meromorphicTrailingCoeffAt f 0‖ <
      3 * ‖meromorphicTrailingCoeffAt f 0‖ / 2 := by
    linarith
  filter_upwards [hlimit.eventually_const_le hlow, hlimit.eventually_le_const hupp] with t hlow hupp
  exact ⟨hlow, hupp⟩

/-- A supplied meromorphic simple pole has one eventual two-sided normalized amplitude bound
simultaneously on every cylinder angle.  The uniformity comes only from a punctured
neighbourhood statement in the complex plane; it does not derive the pole or a geometric end. -/
theorem eventually_cylinder_all_angles_norm_between_of_meromorphicOrder_eq_neg_one
    {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ)) :
    ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖meromorphicTrailingCoeffAt f 0‖ / 2 ≤
        Real.exp (-t) * ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ∧
      Real.exp (-t) * ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ≤
        3 * ‖meromorphicTrailingCoeffAt f 0‖ / 2 := by
  have hcoeff : 0 < ‖meromorphicTrailingCoeffAt f 0‖ :=
    norm_pos_iff.mpr (meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one hf horder)
  have hlimit := tendsto_coordinate_mul_of_meromorphicOrder_eq_neg_one hf horder
  have hnlimit : Tendsto (fun z : ℂ ↦ ‖z * f z‖) (𝓝[≠] 0)
      (𝓝 ‖meromorphicTrailingCoeffAt f 0‖) := by
    simpa [sub_zero] using hlimit.norm
  have hlow : ‖meromorphicTrailingCoeffAt f 0‖ / 2 < ‖meromorphicTrailingCoeffAt f 0‖ := by
    linarith
  have hupp : ‖meromorphicTrailingCoeffAt f 0‖ <
      3 * ‖meromorphicTrailingCoeffAt f 0‖ / 2 := by
    linarith
  have hlocal : ∀ᶠ z in 𝓝[≠] 0,
      ‖meromorphicTrailingCoeffAt f 0‖ / 2 ≤ ‖z * f z‖ ∧
      ‖z * f z‖ ≤ 3 * ‖meromorphicTrailingCoeffAt f 0‖ / 2 := by
    filter_upwards [hnlimit.eventually_const_le hlow, hnlimit.eventually_le_const hupp] with z hzlo hzhi
    exact ⟨hzlo, hzhi⟩
  filter_upwards [HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured
      _ hlocal] with t ht θ
  simpa [norm_mul, HuberOssermanBridge.norm_cylinderPunctureCoord] using ht θ

/-- An analytic disk remainder is uniformly `O(exp(-t))` after multiplication by the flat
cylinder coordinate.  This is an elementary complex-analysis estimate for a *supplied*
analytic remainder; it does not derive the remainder, a conformal coordinate, or a geometric
end from the hypotheses of Paper 1. -/
theorem exists_cylinder_all_angles_norm_coordinate_mul_analytic_le
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖HuberOssermanBridge.cylinderPunctureCoord t θ *
        h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ≤ C * Real.exp (-t) := by
  refine ⟨‖h 0‖ + 1, by positivity, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 0, ‖h z - h 0‖ < 1 := by
    simpa using hh.continuousAt.tendsto.eventually (eventually_norm_sub_lt (h 0) one_pos)
  have hlocal : ∀ᶠ z in 𝓝[≠] 0, ‖h z‖ ≤ ‖h 0‖ + 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear] with z hz hz_ne
    calc
      ‖h z‖ = ‖(h z - h 0) + h 0‖ := by ring_nf
      _ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_add_le _ _
      _ ≤ ‖h 0‖ + 1 := by linarith
  filter_upwards [HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured
      _ hlocal] with t ht θ
  rw [norm_mul, HuberOssermanBridge.norm_cylinderPunctureCoord]
  calc
    Real.exp (-t) * ‖h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ =
        ‖h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ * Real.exp (-t) := by ring
    _ ≤ (‖h 0‖ + 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (ht θ) (Real.exp_nonneg _)

/- The same compactness-at-the-puncture argument gives one extra coordinate factor.  This is a
   genuine quadratic remainder estimate for the flat model, with the constant still extracted
   from the supplied analytic germ rather than from a geometric end. -/
theorem exists_cylinder_all_angles_norm_coordinate_sq_mul_analytic_le
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
        h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ≤ C * Real.exp (-2 * t) := by
  refine ⟨‖h 0‖ + 1, by positivity, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 0, ‖h z - h 0‖ < 1 := by
    simpa using hh.continuousAt.tendsto.eventually (eventually_norm_sub_lt (h 0) one_pos)
  have hlocal : ∀ᶠ z in 𝓝[≠] 0, ‖h z‖ ≤ ‖h 0‖ + 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear] with z hz hz_ne
    calc
      ‖h z‖ = ‖(h z - h 0) + h 0‖ := by ring_nf
      _ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_add_le _ _
      _ ≤ ‖h 0‖ + 1 := by linarith
  filter_upwards [HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured
      _ hlocal] with t ht θ
  rw [norm_mul, norm_pow, HuberOssermanBridge.norm_cylinderPunctureCoord]
  calc
    Real.exp (-t) ^ 2 * ‖h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ ≤
        Real.exp (-t) ^ 2 * (‖h 0‖ + 1) :=
      mul_le_mul_of_nonneg_left (ht θ) (sq_nonneg _)
    _ = (‖h 0‖ + 1) * Real.exp (-2 * t) := by
      rw [pow_two]
      rw [← Real.exp_add]
      ring_nf

/- The longitudinal derivative of the quadratic flat remainder is recorded explicitly.  The
   premise is local analyticity at the sampled puncture point; the theorem is a calculus identity
   and does not infer differentiability of a geometric end or a differentiated paper remainder. -/
theorem hasDerivAt_cylinder_quadratic_remainder
    {h : ℂ → ℂ} (t θ : ℝ) (hh : AnalyticAt ℂ h
      (HuberOssermanBridge.cylinderPunctureCoord t θ)) :
    HasDerivAt
      (fun s : ℝ ↦
        HuberOssermanBridge.cylinderPunctureCoord s θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord s θ))
      (-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ))) t := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ 2)
      (2 * HuberOssermanBridge.cylinderPunctureCoord t θ)
      (HuberOssermanBridge.cylinderPunctureCoord t θ) := by
    simpa using
      (hasDerivAt_pow 2 (HuberOssermanBridge.cylinderPunctureCoord t θ))
  have hprod := hpow.mul (hh.differentiableAt.hasDerivAt)
  have hcomp := hprod.comp_hasFDerivAt t
    (HuberOssermanBridge.hasDerivAt_cylinderPunctureCoord_fst t θ).hasFDerivAt
  have hcomp' := hcomp.hasDerivAt
  convert hcomp' using 1 <;> try rfl
  · simp [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
    ring

/- The same quadratic remainder can be pulled back to the positive radial variable by the
   logarithmic coordinate.  This is the exact chain rule at `r > 0`; the local analyticity
   premise is deliberately retained, so this theorem is not a geometric regular-end claim. -/
theorem hasDerivAt_radial_quadratic_remainder
    {h : ℂ → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hh : AnalyticAt ℂ h
      (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) :
    HasDerivAt
      (fun s : ℝ ↦
        HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ))
      ((-(2 * HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ) +
        HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) *
        (r : ℂ)⁻¹)) r := by
  have hq := hasDerivAt_cylinder_quadratic_remainder (Real.log r) θ hh
  have hlog := Real.hasDerivAt_log (ne_of_gt hr)
  have hcomp := hq.scomp r hlog
  convert hcomp using 1 <;> try rfl
  · simp [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
    ring

/- Conjugation is real-linear, so the same longitudinal chain rule applies to the conjugate
   quadratic remainder.  This is an exact flat calculus identity, not a holomorphic derivative
   assertion for the conjugate branch. -/
theorem hasDerivAt_cylinder_conj_quadratic_remainder
    {h : ℂ → ℂ} (t θ : ℝ) (hh : AnalyticAt ℂ h
      (HuberOssermanBridge.cylinderPunctureCoord t θ)) :
    HasDerivAt
      (fun s : ℝ ↦ conj (HuberOssermanBridge.cylinderPunctureCoord s θ ^ 2 *
        h (HuberOssermanBridge.cylinderPunctureCoord s θ)))
      (conj (-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ)))) t := by
  have hq := hasDerivAt_cylinder_quadratic_remainder t θ hh
  have hconj := Complex.conjCLE.hasFDerivAt.comp t hq.hasFDerivAt
  have hconj' := hconj.hasDerivAt
  convert hconj' using 1 <;> try rfl
  simp [Function.comp_def, smul_apply, ContinuousLinearMap.toSpanSingleton_apply]

/- Continuity of an analytic germ at the puncture also bounds the exact derivative identity on a
   sufficiently far flat cylinder.  The resulting estimate is still a supplied-germ statement;
   it does not assert that a geometric regular-end remainder has this derivative. -/
theorem exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ ≤
        C * Real.exp (-2 * t) := by
  let C₀ : ℝ := ‖h 0‖ + 1
  let C₁ : ℝ := ‖deriv h 0‖ + 1
  have hnear₀ : ∀ᶠ z in 𝓝 0, ‖h z - h 0‖ < 1 := by
    simpa using hh.continuousAt.tendsto.eventually (eventually_norm_sub_lt (h 0) one_pos)
  have hlocal₀ : ∀ᶠ z in 𝓝[≠] 0, ‖h z‖ ≤ C₀ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear₀] with z hz hz_ne
    dsimp [C₀]
    calc
      ‖h z‖ = ‖(h z - h 0) + h 0‖ := by ring_nf
      _ ≤ ‖h z - h 0‖ + ‖h 0‖ := norm_add_le _ _
      _ ≤ ‖h 0‖ + 1 := by linarith
  have hderiv_analytic : AnalyticAt ℂ (deriv h) 0 := hh.deriv
  have hnear₁ : ∀ᶠ z in 𝓝 0, ‖deriv h z - deriv h 0‖ < 1 := by
    simpa using hderiv_analytic.continuousAt.tendsto.eventually
      (eventually_norm_sub_lt (deriv h 0) one_pos)
  have hlocal₁ : ∀ᶠ z in 𝓝[≠] 0, ‖deriv h z‖ ≤ C₁ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hnear₁] with z hz hz_ne
    dsimp [C₁]
    calc
      ‖deriv h z‖ = ‖(deriv h z - deriv h 0) + deriv h 0‖ := by ring_nf
      _ ≤ ‖deriv h z - deriv h 0‖ + ‖deriv h 0‖ := norm_add_le _ _
      _ ≤ ‖deriv h 0‖ + 1 := by linarith
  have h₀t :=
    HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured _ hlocal₀
  have h₁t :=
    HuberOssermanBridge.eventually_cylinder_all_angles_of_eventually_punctured _ hlocal₁
  refine ⟨2 * C₀ + C₁, by dsimp [C₀, C₁]; positivity, ?_⟩
  filter_upwards [h₀t, h₁t, eventually_ge_atTop (0 : ℝ)] with t ht₀ ht₁ ht θ
  have hE₂ : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hbase : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE₃ : Real.exp (-t) ^ 3 ≤ Real.exp (-2 * t) := by
    calc
      Real.exp (-t) ^ 3 = Real.exp (-t) ^ 2 * Real.exp (-t) := by ring
      _ ≤ Real.exp (-t) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
      _ = Real.exp (-2 * t) := by rw [hE₂]; ring
  calc
    ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ =
        ‖2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
            deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ := norm_neg _
    _ ≤ ‖2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ +
          ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
            deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ := norm_add_le _ _
    _ = 2 * (Real.exp (-t) ^ 2 *
          ‖h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖) +
        Real.exp (-t) ^ 3 *
          ‖deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ := by
      simp [norm_mul, norm_pow, HuberOssermanBridge.norm_cylinderPunctureCoord]
      ring
    _ ≤ 2 * (Real.exp (-t) ^ 2 * C₀) + Real.exp (-t) ^ 3 * C₁ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ht₀ θ) (sq_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_left (ht₁ θ) (by positivity))
    _ ≤ 2 * (Real.exp (-2 * t) * C₀) + Real.exp (-2 * t) * C₁ := by
      exact add_le_add
        (by rw [hE₂])
        (mul_le_mul_of_nonneg_right hE₃ (by dsimp [C₁]; positivity))
    _ = (2 * C₀ + C₁) * Real.exp (-2 * t) := by ring

/- The flat longitudinal estimate has the corresponding inverse-cubic radial rate.  The
   conversion uses only `r = exp (log r)` on the positive tail; it is still a supplied-germ
   statement and is not a derivative estimate for a regular-end graph. -/
theorem exists_cylinder_all_angles_norm_radial_derivative_quadratic_remainder_le
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
      ‖(-(2 * HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ) +
        HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) *
        (r : ℂ)⁻¹)‖ ≤ C / r ^ 3 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le hh
  refine ⟨C, hC, ?_⟩
  have hlogbound := Real.tendsto_log_atTop.eventually hbound
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop (0 : ℝ)
  filter_upwards [hlogbound, hpos] with r hrlog hr θ
  have hexp : Real.exp (-2 * Real.log r) = (r ^ 2)⁻¹ := by
    rw [show -2 * Real.log r = -(Real.log r + Real.log r) by ring,
      Real.exp_neg, Real.exp_add]
    simp [Real.exp_log hr, pow_two]
  calc
    ‖(-(2 * HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ) +
        HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) *
        (r : ℂ)⁻¹)‖ =
        ‖(-(2 * HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 2 *
          h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ) +
        HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ ^ 3 *
          deriv h (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)))‖ * r⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    _ ≤ (C * Real.exp (-2 * Real.log r)) * r⁻¹ := by
      exact mul_le_mul_of_nonneg_right (hrlog θ) (le_of_lt (inv_pos.mpr hr))
    _ = C / r ^ 3 := by
      rw [hexp]
      field_simp [hr.ne']

/- The two independently supplied analytic branches can now be combined at the differentiated
   flat level.  The conjugate branch is handled by the norm-preserving conjugation identity; no
   geometric coefficient identification is hidden in this estimate. -/
theorem exists_cylinder_all_angles_norm_two_branch_derivative_quadratic_remainder_le
    {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0) (hh₂ : AnalyticAt ℂ h₂ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)) +
        conj (-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
            deriv h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)))‖ ≤
        C * Real.exp (-2 * t) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ :=
    exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le hh₁
  obtain ⟨C₂, hC₂, hbound₂⟩ :=
    exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le hh₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hbound₁, hbound₂] with t ht₁ ht₂ θ
  calc
    ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)) +
        conj (-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
            deriv h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)))‖ ≤
        ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ +
        ‖conj (-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
            deriv h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)))‖ := norm_add_le _ _
    _ = ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ +
        ‖-(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
          deriv h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := by
      rw [Complex.norm_conj]
    _ ≤ C₁ * Real.exp (-2 * t) + C₂ * Real.exp (-2 * t) :=
      add_le_add (ht₁ θ) (ht₂ θ)
    _ = (C₁ + C₂) * Real.exp (-2 * t) := by ring

/- A short name keeps the paired radial consumer readable while expanding to the exact
   longitudinal derivative expression used by the preceding bound. -/
def cylinderQuadraticDerivative (h : ℂ → ℂ) (t θ : ℝ) : ℂ :=
  -(2 * HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
      h (HuberOssermanBridge.cylinderPunctureCoord t θ) +
    HuberOssermanBridge.cylinderPunctureCoord t θ ^ 3 *
      deriv h (HuberOssermanBridge.cylinderPunctureCoord t θ))

/- The same differentiated remainder written in the explicit positive-radius polar coordinate. -/
def explicitPolarQuadraticDerivative (h : ℂ → ℂ) (r θ : ℝ) : ℂ :=
  let z := (r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ));
  -(2 * z ^ 2 * h z + z ^ 3 * deriv h z)

/- The conjugate branch has the corresponding exact positive-radius chain rule. -/
theorem hasDerivAt_radial_conj_quadratic_remainder
    {h : ℂ → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hh : AnalyticAt ℂ h
      (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) :
    HasDerivAt
      (fun s : ℝ ↦ conj (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ ^ 2 *
        h (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ)))
      (conj (cylinderQuadraticDerivative h (Real.log r) θ) * (r : ℂ)⁻¹) r := by
  have hq := hasDerivAt_cylinder_conj_quadratic_remainder (Real.log r) θ hh
  have hlog := Real.hasDerivAt_log (ne_of_gt hr)
  have hcomp := hq.scomp r hlog
  convert hcomp using 1 <;> try rfl
  · simp [cylinderQuadraticDerivative, Function.comp_def, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring

/- The two radial branches therefore have one exact real-radial derivative formula.  This is a
   pointwise chain-rule statement with explicit local analytic premises, not a regular-end claim. -/
theorem hasDerivAt_radial_two_branch_quadratic_remainder
    {h₁ h₂ : ℂ → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hh₁ : AnalyticAt ℂ h₁
      (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ))
    (hh₂ : AnalyticAt ℂ h₂
      (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ)) :
    HasDerivAt
      (fun s : ℝ ↦
        HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ ^ 2 *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ) +
          conj (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord (Real.log s) θ)))
      ((cylinderQuadraticDerivative h₁ (Real.log r) θ +
          conj (cylinderQuadraticDerivative h₂ (Real.log r) θ)) * (r : ℂ)⁻¹) r := by
  have h₁rad := hasDerivAt_radial_quadratic_remainder hr hh₁
  have h₂rad := hasDerivAt_radial_conj_quadratic_remainder hr hh₂
  have hsum := h₁rad.add h₂rad
  convert hsum using 1 <;> try rfl
  · simp [cylinderQuadraticDerivative, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring

/- The paired differentiated flat remainder has the same inverse-cubic rate after radial
   pullback.  Conjugation is compatible with the real scalar chain factor, so the estimate is
   assembled before any geometric coefficient identification is attempted. -/
theorem exists_cylinder_all_angles_norm_radial_two_branch_derivative_quadratic_remainder_le
    {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0) (hh₂ : AnalyticAt ℂ h₂ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
      ‖cylinderQuadraticDerivative h₁ (Real.log r) θ +
        conj (cylinderQuadraticDerivative h₂ (Real.log r) θ)‖ * r⁻¹ ≤ C / r ^ 3 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_cylinder_all_angles_norm_two_branch_derivative_quadratic_remainder_le hh₁ hh₂
  refine ⟨C, hC, ?_⟩
  have hlogbound := Real.tendsto_log_atTop.eventually hbound
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop (0 : ℝ)
  filter_upwards [hlogbound, hpos] with r hrlog hr θ
  have hexp : Real.exp (-2 * Real.log r) = (r ^ 2)⁻¹ := by
    rw [show -2 * Real.log r = -(Real.log r + Real.log r) by ring,
      Real.exp_neg, Real.exp_add]
    simp [Real.exp_log hr, pow_two]
  change ‖cylinderQuadraticDerivative h₁ (Real.log r) θ +
      conj (cylinderQuadraticDerivative h₂ (Real.log r) θ)‖ * r⁻¹ ≤ C / r ^ 3
  calc
    ‖cylinderQuadraticDerivative h₁ (Real.log r) θ +
        conj (cylinderQuadraticDerivative h₂ (Real.log r) θ)‖ * r⁻¹ ≤
        (C * Real.exp (-2 * Real.log r)) * r⁻¹ := by
      exact mul_le_mul_of_nonneg_right (by simpa [cylinderQuadraticDerivative] using hrlog θ)
        (le_of_lt (inv_pos.mpr hr))
    _ = C / r ^ 3 := by
      rw [hexp]
      field_simp [hr.ne']

/- The inverse-cubic radial bound is now exported with the explicit polar puncture coordinate in
   the differentiated remainder itself.  This is a flat analytic rewrite, not a graph-end
   derivative estimate. -/
theorem exists_radial_all_angles_norm_explicit_polar_two_branch_derivative_quadratic_remainder_le
    {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0) (hh₂ : AnalyticAt ℂ h₂ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
      ‖explicitPolarQuadraticDerivative h₁ r θ +
        conj (explicitPolarQuadraticDerivative h₂ r θ)‖ * r⁻¹ ≤ C / r ^ 3 := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_cylinder_all_angles_norm_radial_two_branch_derivative_quadratic_remainder_le hh₁ hh₂
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with r hr hpos θ
  simpa only [explicitPolarQuadraticDerivative, cylinderQuadraticDerivative,
    HuberOssermanBridge.cylinderPunctureCoord_log_eq_inv_mul_exp_neg_I hpos θ] using
    hr θ

/-- The conditional one-pole-plus-conjugate normal form has a uniform all-angle exponentially
decaying remainder on the flat cylinder.  This consumes only the supplied meromorphic and
analytic hypotheses; it does not supply the Huber conformal type, the Osserman Weierstrass data,
or the identification of this coordinate with an intrinsic regular end. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) -
          (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀)‖ ≤
            C * Real.exp (-t) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm hf horder hg hg_zero
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_cylinder_all_angles_norm_coordinate_mul_analytic_le hh₁
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_cylinder_all_angles_norm_coordinate_mul_analytic_le hh₂
  refine ⟨c₀, h₁, h₂, C₁ + C₂, hh₁, hh₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hform, hbound₁, hbound₂] with t ht h₁t h₂t θ
  rw [ht θ]
  calc
    ‖(Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀ +
          HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀)‖ =
        ‖HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := by
          congr 1
          ring
    _ ≤ ‖HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ +
          ‖conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := norm_add_le _ _
    _ = ‖HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ +
          ‖HuberOssermanBridge.cylinderPunctureCoord t θ *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ := by simp
    _ ≤ C₁ * Real.exp (-t) + C₂ * Real.exp (-t) := add_le_add (h₁t θ) (h₂t θ)
    _ = (C₁ + C₂) * Real.exp (-t) := by ring

/- The quadratic normal form and the squared-coordinate bounds combine into the flat endpoint
   with the paper's `r⁻²` rate.  All analytic inputs remain explicit, so this theorem is still
   deliberately below the missing geometric regular-end/Osserman implication. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) -
          (HuberOssermanBridge.cylinderPoleCoord t θ *
              meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂))‖ ≤
            C * Real.exp (-2 * t) := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder
      hf horder hg hg_zero
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_cylinder_all_angles_norm_coordinate_sq_mul_analytic_le hh₁
  obtain ⟨C₂, hC₂, hbound₂⟩ := exists_cylinder_all_angles_norm_coordinate_sq_mul_analytic_le hh₂
  refine ⟨c₀, c₁, c₂, h₁, h₂, C₁ + C₂, hh₁, hh₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hform, hbound₁, hbound₂] with t ht h₁t h₂t θ
  rw [ht θ]
  calc
    ‖(HuberOssermanBridge.cylinderPoleCoord t θ *
          meromorphicTrailingCoeffAt f 0 + c₀ +
        HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
        conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂) +
        HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        conj (HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
          h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (HuberOssermanBridge.cylinderPoleCoord t θ *
          meromorphicTrailingCoeffAt f 0 + c₀ +
        HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
        conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂))‖ =
        ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := by
          congr 1
          ring
    _ ≤ ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ +
          ‖conj (HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := norm_add_le _ _
    _ = ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ +
          ‖HuberOssermanBridge.cylinderPunctureCoord t θ ^ 2 *
            h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)‖ := by simp
    _ ≤ C₁ * Real.exp (-2 * t) + C₂ * Real.exp (-2 * t) :=
      add_le_add (h₁t θ) (h₂t θ)
    _ = (C₁ + C₂) * Real.exp (-2 * t) := by ring

/- Taking real parts of the quadratic flat endpoint exposes the exact real dipole head and keeps
   the same O(exp(-2t)) remainder.  This is the coefficient-level shape consumed by a later
   graph-polar comparison; the meromorphic/analytic hypotheses are still explicit. -/
theorem exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        |(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))).re -
          (Real.exp t *
              ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
                (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) +
            c₀.re +
            (HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
              conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂)).re)| ≤
          C * Real.exp (-2 * t) := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, hbound⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
      hf horder hg hg_zero
  refine ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, ?_⟩
  filter_upwards [hbound] with t ht θ
  have hpole :
      (HuberOssermanBridge.cylinderPoleCoord t θ *
        meromorphicTrailingCoeffAt f 0).re =
        Real.exp t *
          ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
            (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) := by
    simpa [HuberOssermanBridge.cylinderPoleCoord] using
      (realPart_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin t θ
        (meromorphicTrailingCoeffAt f 0))
  calc
    |(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))).re -
        (Real.exp t *
            ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
              (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) +
          c₀.re +
          (HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂)).re)| =
        |((f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (HuberOssermanBridge.cylinderPoleCoord t θ *
            meromorphicTrailingCoeffAt f 0 + c₀ +
          HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
          conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂))).re| := by
            simp only [Complex.sub_re, Complex.add_re]
            rw [hpole]
            ring_nf
    _ ≤ ‖(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (HuberOssermanBridge.cylinderPoleCoord t θ *
            meromorphicTrailingCoeffAt f 0 + c₀ +
          HuberOssermanBridge.cylinderPunctureCoord t θ * c₁ +
          conj (HuberOssermanBridge.cylinderPunctureCoord t θ * c₂))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ C * Real.exp (-2 * t) := ht θ

/- The same real endpoint in the positive radial variable has the paper-shaped O(r⁻²) rate.
   This is only the logarithmic reparametrization of the conditional flat result; the conversion
   to the graph-polar coordinate of a geometric end remains a separate missing bridge. -/
theorem exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
        |(f (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ))).re -
          (r *
              ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
                (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) +
            c₀.re +
            (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ * c₁ +
              conj (HuberOssermanBridge.cylinderPunctureCoord (Real.log r) θ * c₂)).re)| ≤
          C / r ^ 2 := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, hform⟩ :=
    exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
      hf horder hg hg_zero
  refine ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, ?_⟩
  have hlogform := Real.tendsto_log_atTop.eventually hform
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop (0 : ℝ)
  filter_upwards [hlogform, hpos] with r hrlog hr θ
  have hexp : Real.exp (-(2 * Real.log r)) = (r ^ 2)⁻¹ := by
    rw [show -(2 * Real.log r) = -(Real.log r + Real.log r) by ring,
      Real.exp_neg, Real.exp_add]
    simp [Real.exp_log hr, pow_two]
  have hrlog' := hrlog θ
  rw [show -2 * Real.log r = -(2 * Real.log r) by ring, hexp] at hrlog'
  simpa [Real.exp_log hr, div_eq_mul_inv] using hrlog'

/- The radial endpoint can now be stated with the explicit polar puncture coordinate.  This is
   only a rewrite of the flat cylinder dictionary; it does not identify this coordinate with the
   graph-polar coordinate of a geometric regular end. -/
theorem exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
        |(f ((r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) +
            conj (g ((r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))))).re -
          (r *
              ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
                (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) +
            c₀.re +
            (((r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) * c₁ +
              conj (((r⁻¹ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) * c₂)).re)| ≤
          C / r ^ 2 := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, hform⟩ :=
    exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound
      hf horder hg hg_zero
  refine ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, ?_⟩
  filter_upwards [hform, eventually_gt_atTop (0 : ℝ)] with r hr hpos θ
  simpa only [HuberOssermanBridge.cylinderPunctureCoord_log_eq_inv_mul_exp_neg_I hpos θ] using
    hr θ

/-- The explicit radial endpoint can be consumed on a supplied annular chart whenever the real
angle is a lift of the chart point's angular quotient.  The chart radius is read as `exp t`, so
the paper-shaped `O(r⁻²)` rate and the six real polar coefficient slots remain visible.  This is
still a conditional flat meromorphic consumer; it does not construct the chart or identify it
with a geometric regular end. -/
theorem exists_topologicalAnnularChart_radial_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi))
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ c₁ c₂ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, ∃ C R : ℝ,
      AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧ 0 ≤ C ∧
      ∀ x : X, ∀ θ : ℝ,
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) θ = (hX x).2 →
        R ≤ Real.exp ((hX x).1.1) →
          |(f (((Real.exp ((hX x).1.1))⁻¹ : ℂ) *
                Complex.exp (-Complex.I * (θ : ℂ))) +
              conj (g (((Real.exp ((hX x).1.1))⁻¹ : ℂ) *
                Complex.exp (-Complex.I * (θ : ℂ))))).re -
            (Real.exp ((hX x).1.1) *
                ((meromorphicTrailingCoeffAt f 0).re * Real.cos θ -
                  (meromorphicTrailingCoeffAt f 0).im * Real.sin θ) +
              c₀.re +
              (((Real.exp ((hX x).1.1))⁻¹ : ℂ) *
                  Complex.exp (-Complex.I * (θ : ℂ)) * c₁ +
                conj (((Real.exp ((hX x).1.1))⁻¹ : ℂ) *
                  Complex.exp (-Complex.I * (θ : ℂ)) * c₂)).re)| ≤
            C / (Real.exp ((hX x).1.1)) ^ 2 := by
  obtain ⟨c₀, c₁, c₂, h₁, h₂, C, hh₁, hh₂, hC, hform⟩ :=
    exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate
      hf horder hg hg_zero
  rw [Filter.eventually_atTop] at hform
  obtain ⟨R, hR⟩ := hform
  refine ⟨c₀, c₁, c₂, h₁, h₂, C, R, hh₁, hh₂, hC, ?_⟩
  intro x θ _hangle hr
  exact hR (Real.exp ((hX x).1.1)) hr θ

/-- The supplied one-pole normal form gives the corresponding uniform exponential growth bound
for its real part on the flat cylinder.  This is the analytic consumer of the normal-form stage;
it does not derive meromorphicity, the pole order, or the cylinder from a geometric end. -/
theorem exists_cylinder_all_angles_realPart_le_of_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        |(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))).re| ≤
          C * Real.exp t := by
  obtain ⟨c₀, h₁, h₂, C, hh₁, hh₂, hC, hbound⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound
      hf horder hg hg_zero
  let Ctot : ℝ := ‖meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖ + C
  refine ⟨Ctot, by dsimp [Ctot]; positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0 θ
  have hexp : Real.exp (-t) ≤ Real.exp t := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hone : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hconst : ‖c₀‖ ≤ ‖c₀‖ * Real.exp t := by
    calc
      ‖c₀‖ = ‖c₀‖ * 1 := by ring
      _ ≤ ‖c₀‖ * Real.exp t :=
        mul_le_mul_of_nonneg_left hone (norm_nonneg _)
  have hCexp : C * Real.exp (-t) ≤ C * Real.exp t :=
    mul_le_mul_of_nonneg_left hexp hC
  calc
    |(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))).re| ≤
      ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ :=
      Complex.abs_re_le_norm _
    _ = ‖(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0 + c₀) +
        (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0 + c₀)‖ := by
      congr 1
      ring

    _ ≤ ‖(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
        (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0 + c₀)‖ +
        ‖Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0 + c₀‖ := norm_add_le _ _
    _ ≤ C * Real.exp (-t) +
        (‖Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖) := by
      exact add_le_add (ht θ) (norm_add_le _ _)
    _ = C * Real.exp (-t) +
        (Real.exp t * ‖meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖) := by
      simp [norm_mul, Complex.norm_exp]
    _ ≤ C * Real.exp t +
        (Real.exp t * ‖meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖) :=
      by
        simpa [add_assoc] using add_le_add_left hCexp
          (Real.exp t * ‖meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖)
    _ ≤ C * Real.exp t +
        (Real.exp t * ‖meromorphicTrailingCoeffAt f 0‖ + ‖c₀‖ * Real.exp t) :=
      by
        simpa [add_assoc] using add_le_add_left hconst
          (C * Real.exp t + Real.exp t * ‖meromorphicTrailingCoeffAt f 0‖)
    _ = Ctot * Real.exp t := by
      dsimp [Ctot]
      ring

/- The conditional normal form also has the radial size comparison needed before a genuine
   graph-coordinate comparison can be attempted.  The proof uses only the nonzero pole
   coefficient and the already explicit flat remainder bound; it does not identify this radius
   with the ambient radius of a regular end. -/
theorem eventually_cylinder_all_angles_norm_between_of_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        A * Real.exp t ≤
            ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ ∧
          ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ ≤ B * Real.exp t := by
  obtain ⟨c₀, h₁, h₂, C, hh₁, hh₂, hC, hbound⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound
      hf horder hg hg_zero
  let c : ℂ := meromorphicTrailingCoeffAt f 0
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr
    (meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one hf horder)
  let A : ℝ := ‖c‖ / 2
  let B : ℝ := 3 * ‖c‖ / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hexp_neg : ∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
    intro a ha
    have hlinear : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinear).congr
      (fun t ↦ by simp [Function.comp_def])
  have hsmall_lim : Tendsto
      (fun t : ℝ ↦ ‖c₀‖ * Real.exp (-t) + C * Real.exp (-2 * t))
      atTop (𝓝 0) := by
    have h₁lim : Tendsto (fun t : ℝ ↦ ‖c₀‖ * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (hexp_neg 1 (by norm_num)))
    have h₂lim : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (hexp_neg 2 (by norm_num)))
    simpa only [add_zero] using h₁lim.add h₂lim
  have hsmall : ∀ᶠ t in atTop,
      ‖c₀‖ * Real.exp (-t) + C * Real.exp (-2 * t) < ‖c‖ / 2 := by
    exact hsmall_lim.eventually (Iio_mem_nhds (by linarith))
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hbound, hsmall] with t ht hsmall θ
  let x : ℂ := f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
    conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))
  let pole : ℂ := Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c
  have herror : ‖x - pole‖ ≤ C * Real.exp (-t) + ‖c₀‖ := by
    dsimp [x, pole, c]
    calc
      ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) -
          Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0‖ =
        ‖(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) -
          (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0 + c₀)) + c₀‖ := by
              congr 1
              ring
      _ ≤ ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) -
            (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
              meromorphicTrailingCoeffAt f 0 + c₀)‖ + ‖c₀‖ := norm_add_le _ _
      _ ≤ C * Real.exp (-t) + ‖c₀‖ := add_le_add (ht θ) le_rfl
  have hscaled : ‖c₀‖ + C * Real.exp (-t) < Real.exp t * (‖c‖ / 2) := by
    have hmul := mul_lt_mul_of_pos_left hsmall (Real.exp_pos t)
    have hexp1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hexp2 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hscaleeq : Real.exp t *
        (‖c₀‖ * Real.exp (-t) + C * Real.exp (-2 * t)) =
        ‖c₀‖ + C * Real.exp (-t) := by
      rw [mul_add]
      calc
        Real.exp t * (‖c₀‖ * Real.exp (-t)) +
            Real.exp t * (C * Real.exp (-2 * t)) =
            ‖c₀‖ * (Real.exp t * Real.exp (-t)) +
              C * (Real.exp t * Real.exp (-2 * t)) := by ring
        _ = ‖c₀‖ * 1 + C * Real.exp (-t) := by rw [hexp1, hexp2]
        _ = ‖c₀‖ + C * Real.exp (-t) := by ring
    calc
      ‖c₀‖ + C * Real.exp (-t) = Real.exp t *
          (‖c₀‖ * Real.exp (-t) + C * Real.exp (-2 * t)) := hscaleeq.symm
      _ < Real.exp t * (‖c‖ / 2) := hmul
  have hpole : ‖pole‖ = Real.exp t * ‖c‖ := by
    dsimp [pole]
    simp [Complex.norm_exp]
  have hdiff : ‖pole‖ - ‖x‖ ≤ C * Real.exp (-t) + ‖c₀‖ := by
    calc
      ‖pole‖ - ‖x‖ ≤ ‖pole - x‖ := norm_sub_norm_le _ _
      _ = ‖x - pole‖ := by rw [norm_sub_rev]
      _ ≤ C * Real.exp (-t) + ‖c₀‖ := herror
  have hupper : ‖x‖ ≤ B * Real.exp t := by
    have htriangle : ‖x‖ ≤ ‖x - pole‖ + ‖pole‖ := by
      calc
        ‖x‖ = ‖(x - pole) + pole‖ := by congr 1; ring
        _ ≤ ‖x - pole‖ + ‖pole‖ := norm_add_le _ _
    dsimp [B]
    calc
      ‖x‖ ≤ (C * Real.exp (-t) + ‖c₀‖) + ‖pole‖ := by
        exact htriangle.trans (by
          simpa [add_comm, add_left_comm, add_assoc] using
            (add_le_add_left herror ‖pole‖))
      _ ≤ (Real.exp t * (‖c‖ / 2)) + ‖pole‖ := by
        rw [hpole]
        linarith [hscaled]
      _ = (3 * ‖c‖ / 2) * Real.exp t := by
        rw [hpole]
        ring
  have hlower : A * Real.exp t ≤ ‖x‖ := by
    rw [hpole] at hdiff
    dsimp [A]
    have herr : C * Real.exp (-t) + ‖c₀‖ ≤ Real.exp t * (‖c‖ / 2) := by
      linarith [hscaled]
    linarith [hdiff, herr]
  exact ⟨by simpa [x] using hlower, by simpa [x] using hupper⟩

/- The flat two-sided radial comparison also pulls back to a supplied annular chart.  The angle
   lift condition keeps the statement tied to the chart point, while the pole norm gives the
   exact chart-side radial scale.  This remains a conditional meromorphic carrier result and is
   not an ambient-radius theorem for a geometric end. -/
theorem eventually_topologicalAnnularChart_norm_between_of_onePole_plus_conj_normalForm
    {X : Type*} [TopologicalSpace X] (t₀ : ℝ)
    (hX : X ≃ₜ Set.Ioi t₀ × AddCircle (2 * Real.pi))
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ A B T : ℝ, 0 < A ∧ 0 < B ∧
      ∀ x : X, ∀ θ : ℝ,
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) θ = (hX x).2 →
        T ≤ (hX x).1.1 →
          A * ‖(HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart
              t₀ hX x : ℂ)‖ ≤
              ‖f (HuberOssermanBridge.cylinderPunctureCoord ((hX x).1.1) θ) +
                conj (g (HuberOssermanBridge.cylinderPunctureCoord ((hX x).1.1) θ))‖ ∧
            ‖f (HuberOssermanBridge.cylinderPunctureCoord ((hX x).1.1) θ) +
                conj (g (HuberOssermanBridge.cylinderPunctureCoord ((hX x).1.1) θ))‖ ≤
              B * ‖(HuberOssermanBridge.poleExteriorTailHomeomorph_of_topologicalAnnularChart
                t₀ hX x : ℂ)‖ := by
  obtain ⟨A, B, hA, hB, hbounds⟩ :=
    eventually_cylinder_all_angles_norm_between_of_onePole_plus_conj_normalForm
      hf horder hg hg_zero
  rw [Filter.eventually_atTop] at hbounds
  obtain ⟨T, hT⟩ := hbounds
  refine ⟨A, B, T, hA, hB, ?_⟩
  intro x θ _hangle hx
  have h := hT (hX x).1.1 hx θ
  rw [HuberOssermanBridge.norm_poleExteriorTailHomeomorph_of_topologicalAnnularChart_apply]
  exact h

/- Taking logarithms of the preceding positive radius comparison exposes the weaker but exact
   logarithmic-coordinate control available from the flat normal form alone. -/
theorem eventually_cylinder_all_angles_log_norm_between_of_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        Real.log A + t ≤
            Real.log ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ ∧
          Real.log ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ ≤ Real.log B + t := by
  obtain ⟨A, B, hA, hB, hbounds⟩ :=
    eventually_cylinder_all_angles_norm_between_of_onePole_plus_conj_normalForm
      hf horder hg hg_zero
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hbounds] with t ht θ
  have hnorm_pos : 0 <
      ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
        conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ := by
    exact lt_of_lt_of_le (mul_pos hA (Real.exp_pos t)) (ht θ).1
  have hlog_lower := Real.log_le_log (mul_pos hA (Real.exp_pos t)) (ht θ).1
  have hlog_upper := Real.log_le_log hnorm_pos (ht θ).2
  constructor
  · rw [Real.log_mul (ne_of_gt hA) (ne_of_gt (Real.exp_pos t)), Real.log_exp] at hlog_lower
    simpa [add_comm] using hlog_lower
  · rw [Real.log_mul (ne_of_gt hB) (ne_of_gt (Real.exp_pos t)), Real.log_exp] at hlog_upper
    simpa [add_comm] using hlog_upper

/- The same supplied normal form has a genuine normalized-radius limit on each fixed angular
   ray.  This is the sharp flat consumer behind the preceding two-sided estimate; it still does
   not identify the flat radius with an ambient or intrinsic radius of a geometric end. -/
theorem tendsto_cylinder_all_angles_normalized_norm_of_onePole_plus_conj_normalForm
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∀ θ : ℝ, Tendsto
      (fun t : ℝ ↦ Real.exp (-t) *
        ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
          conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖)
      atTop (𝓝 ‖meromorphicTrailingCoeffAt f 0‖) := by
  obtain ⟨c₀, h₁, h₂, C, hh₁, hh₂, hC, hbound⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound
      hf horder hg hg_zero
  intro θ
  let c : ℂ := meromorphicTrailingCoeffAt f 0
  let x : ℝ → ℂ := fun t ↦
    f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
      conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))
  let lead : ℝ → ℂ := fun t ↦
    Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c + c₀
  have hrem : Tendsto (fun t ↦ x t - lead t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun t : ℝ ↦ C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero' (Filter.Eventually.of_forall
      (fun t ↦ norm_nonneg (x t - lead t))) ?_ hzero
    filter_upwards [hbound] with t ht
    simpa [x, lead, c] using ht θ
  have hscale : Tendsto (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using hreal
  have hrem_scaled : Tendsto
      (fun t ↦ (Real.exp (-t) : ℂ) * (x t - lead t)) atTop (𝓝 0) := by
    simpa using hscale.mul hrem
  have hc₀_scaled : Tendsto
      (fun t ↦ (Real.exp (-t) : ℂ) * c₀) atTop (𝓝 0) := by
    simpa [smul_eq_mul] using hscale.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c₀) atTop (𝓝 c₀))
  have hnormalized : Tendsto
      (fun t ↦ (Real.exp (-t) : ℂ) * x t) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ)) * c)) := by
    have hmain : ∀ t : ℝ,
        (Real.exp (-t) : ℂ) * (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c) =
          Complex.exp (Complex.I * (θ : ℂ)) * c := by
      intro t
      rw [Complex.ofReal_exp]
      calc
        Complex.exp ((-t : ℝ) : ℂ) *
            (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c) =
          (Complex.exp ((-t : ℝ) : ℂ) *
            Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))) * c := by ring
        _ = Complex.exp (((-t : ℝ) : ℂ) +
            ((t : ℂ) + Complex.I * (θ : ℂ))) * c := by
          rw [← Complex.exp_add]
        _ = Complex.exp (Complex.I * (θ : ℂ)) * c := by
          congr 2
          push_cast
          ring
    have hsum : Tendsto
        (fun t ↦ (Real.exp (-t) : ℂ) * (x t - lead t) +
          (Real.exp (-t) : ℂ) * c₀) atTop (𝓝 0) :=
      by simpa only [add_zero] using hrem_scaled.add hc₀_scaled
    have hrewrite : (fun t ↦ (Real.exp (-t) : ℂ) * x t) =
        (fun t ↦ (Real.exp (-t) : ℂ) * (x t - lead t) +
          (Real.exp (-t) : ℂ) * c₀ + Complex.exp (Complex.I * (θ : ℂ)) * c) := by
      funext t
      dsimp [lead]
      calc
        (Real.exp (-t) : ℂ) * x t =
            (Real.exp (-t) : ℂ) *
              (x t - (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c + c₀)) +
              (Real.exp (-t) : ℂ) * c₀ +
              (Real.exp (-t) : ℂ) *
                (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c) := by ring
        _ = (Real.exp (-t) : ℂ) *
              (x t - (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * c + c₀)) +
              (Real.exp (-t) : ℂ) * c₀ + Complex.exp (Complex.I * (θ : ℂ)) * c := by
          rw [hmain t]
    rw [hrewrite]
    simpa [add_zero] using hsum.add tendsto_const_nhds
  have hnormed : Tendsto
      (fun t ↦ ‖(Real.exp (-t) : ℂ) * x t‖) atTop
        (𝓝 ‖Complex.exp (Complex.I * (θ : ℂ)) * c‖) :=
    continuous_norm.tendsto _ |>.comp hnormalized
  have htarget : ‖Complex.exp (Complex.I * (θ : ℂ)) * c‖ = ‖c‖ := by
    rw [norm_mul, Complex.norm_exp]
    have him : (Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [him, Real.exp_zero, one_mul]
  rw [htarget] at hnormed
  simpa [x, c, norm_mul, Complex.norm_exp] using hnormed

/- The normalized complex field itself has an explicit uniform all-angle error bound.  This is a
   quantitative flat consumer of the supplied normal form, not a geometric radius comparison. -/
theorem eventually_cylinder_all_angles_normalized_complex_sub_pole_le
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        ‖(Real.exp (-t) : ℂ) *
            (f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
          Complex.exp (Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0‖ ≤
          C * Real.exp (-t) ^ 2 + ‖c₀‖ * Real.exp (-t) := by
  obtain ⟨c₀, h₁, h₂, C, hh₁, hh₂, hC, hbound⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound
      hf horder hg hg_zero
  refine ⟨c₀, C, hC, ?_⟩
  have hmain : ∀ t θ : ℝ,
      (Real.exp (-t) : ℂ) *
          (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0) =
        Complex.exp (Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 := by
    intro t θ
    rw [Complex.ofReal_exp]
    calc
      Complex.exp ((-t : ℝ) : ℂ) *
          (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
            meromorphicTrailingCoeffAt f 0) =
        (Complex.exp ((-t : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))) *
            meromorphicTrailingCoeffAt f 0 := by ring
      _ = Complex.exp (((-t : ℝ) : ℂ) +
          ((t : ℂ) + Complex.I * (θ : ℂ))) *
            meromorphicTrailingCoeffAt f 0 := by
        rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * (θ : ℂ)) *
          meromorphicTrailingCoeffAt f 0 := by
        congr 2
        push_cast
        ring
  filter_upwards [hbound] with t ht θ
  have hdecomp :
      (Real.exp (-t) : ℂ) *
          (f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
          Complex.exp (Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 =
        (Real.exp (-t) : ℂ) *
            ((f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
                conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
              (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
                meromorphicTrailingCoeffAt f 0 + c₀)) +
          (Real.exp (-t) : ℂ) * c₀ := by
    rw [← hmain t θ]
    ring
  rw [hdecomp]
  calc
    ‖(Real.exp (-t) : ℂ) *
          ((f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
            (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
              meromorphicTrailingCoeffAt f 0 + c₀)) +
        (Real.exp (-t) : ℂ) * c₀‖ ≤
      ‖(Real.exp (-t) : ℂ) *
          ((f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
            (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
              meromorphicTrailingCoeffAt f 0 + c₀))‖ +
        ‖(Real.exp (-t) : ℂ) * c₀‖ := norm_add_le _ _
    _ = Real.exp (-t) *
          ‖(f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
              conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
            (Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) *
              meromorphicTrailingCoeffAt f 0 + c₀)‖ +
        Real.exp (-t) * ‖c₀‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-t) * (C * Real.exp (-t)) +
        Real.exp (-t) * ‖c₀‖ := by
      gcongr
      exact ht θ
    _ = C * Real.exp (-t) ^ 2 + ‖c₀‖ * Real.exp (-t) := by ring

/- The complex estimate implies a genuine all-angle scalar norm convergence statement.  It is still
   conditional on the flat meromorphic normal form and is not an intrinsic-end theorem. -/
theorem eventually_cylinder_all_angles_normalized_norm_sub_coefficient_lt
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ θ : ℝ,
      |Real.exp (-t) *
          ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ -
        ‖meromorphicTrailingCoeffAt f 0‖| < ε := by
  intro ε hε
  obtain ⟨c₀, C, hC, hbound⟩ :=
    eventually_cylinder_all_angles_normalized_complex_sub_pole_le
      hf horder hg hg_zero
  have hbase : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have herror : Tendsto
      (fun t : ℝ ↦ C * Real.exp (-t) ^ 2 + ‖c₀‖ * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hbase.pow 2)).add
      (tendsto_const_nhds.mul hbase)
  have hevent : ∀ᶠ t in atTop,
      C * Real.exp (-t) ^ 2 + ‖c₀‖ * Real.exp (-t) < ε :=
    herror (Iio_mem_nhds hε)
  filter_upwards [hbound, hevent] with t ht hsmall θ
  have hphase : ‖Complex.exp (Complex.I * (θ : ℂ)) *
      meromorphicTrailingCoeffAt f 0‖ = ‖meromorphicTrailingCoeffAt f 0‖ := by
    rw [norm_mul, Complex.norm_exp]
    have him : (Complex.I * (θ : ℂ)).re = 0 := by simp
    rw [him, Real.exp_zero, one_mul]
  calc
    |Real.exp (-t) *
          ‖f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))‖ -
        ‖meromorphicTrailingCoeffAt f 0‖| =
      |‖(Real.exp (-t) : ℂ) *
          (f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)))‖ -
        ‖Complex.exp (Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0‖| := by
          simp [norm_mul, Complex.norm_exp, hphase]
    _ ≤ ‖(Real.exp (-t) : ℂ) *
          (f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ))) -
          Complex.exp (Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0‖ :=
      abs_norm_sub_norm_le _ _
    _ ≤ C * Real.exp (-t) ^ 2 + ‖c₀‖ * Real.exp (-t) := ht θ
    _ < ε := hsmall

/-- The conditional uniform cylinder normal form can retain the nonvanishing leading pole
coefficient explicitly.  This is the exact analytic output available from a supplied meromorphic
simple pole and a supplied vanishing analytic branch; it does not prove either input for a
geometric end. -/
theorem exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_nonzero_leading_coefficient
    {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (horder : meromorphicOrderAt f 0 = (-1 : ℤ))
    (hg : AnalyticAt ℂ g 0) (hg_zero : g 0 = 0) :
    ∃ c₀ : ℂ, ∃ h₁ h₂ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ AnalyticAt ℂ h₂ 0 ∧
      meromorphicTrailingCoeffAt f 0 ≠ 0 ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ,
        f (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (g (HuberOssermanBridge.cylinderPunctureCoord t θ)) =
          Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) * meromorphicTrailingCoeffAt f 0 + c₀ +
            HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₁ (HuberOssermanBridge.cylinderPunctureCoord t θ) +
            conj (HuberOssermanBridge.cylinderPunctureCoord t θ *
              h₂ (HuberOssermanBridge.cylinderPunctureCoord t θ)) := by
  obtain ⟨c₀, h₁, h₂, hh₁, hh₂, hform⟩ :=
    exists_cylinder_all_angles_onePole_plus_conj_normalForm hf horder hg hg_zero
  exact ⟨c₀, h₁, h₂, hh₁, hh₂,
    meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one hf horder, hform⟩

/-- The logarithmic derivative of a meromorphic function with nonzero finite order has the
standard analytic simple-pole factor.  This is an analytic prerequisite only; it says nothing
about a Gauss map or Weierstrass data of the paper end. -/
theorem exists_analytic_simplePole_factor_logDeriv {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (horder_ne_zero : meromorphicOrderAt f z₀ ≠ 0)
    (horder_finite : meromorphicOrderAt f z₀ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] z₀, logDeriv f z = (z - z₀) ^ (-1 : ℤ) • g z := by
  have hsimple : meromorphicOrderAt (logDeriv f) z₀ = (-1 : ℤ) :=
    meromorphicOrderAt_logDeriv_eq_neg_one hf horder_ne_zero horder_finite
  exact exists_analytic_simplePole_factor
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hsimple]; norm_num)) hsimple

end SteklovLean.HuberOssermanMeromorphic

section AxiomCheck

/- The reciprocal model checks are kept separate so their standard Meromorphic dependencies remain
   machine-auditable; they are not promoted to the geometric Osserman status. -/
/-- info: 'SteklovLean.HuberOssermanMeromorphic.meromorphicAt_reciprocal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.meromorphicAt_reciprocal_model

/-- info: 'SteklovLean.HuberOssermanMeromorphic.meromorphicOrderAt_reciprocal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.meromorphicOrderAt_reciprocal_model

/-- info: 'SteklovLean.HuberOssermanMeromorphic.meromorphicTrailingCoeffAt_reciprocal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.meromorphicTrailingCoeffAt_reciprocal_model

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_simplePole_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_simplePole_factor

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_laurent_remainder_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_laurent_remainder_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_holomorphic_onePole_normalForm_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_holomorphic_onePole_normalForm_of_meromorphicOrder_eq_neg_one

/- The quadratic-remainder refinement uses only the same standard complex-analysis dependencies. -/
/- The logarithmic radial pullback is a standard chain-rule consumer of the same flat data. -/
/-- info: 'SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.hasDerivAt_cylinder_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.hasDerivAt_cylinder_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.hasDerivAt_cylinder_conj_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.hasDerivAt_cylinder_conj_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_derivative_quadratic_remainder_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_radial_derivative_quadratic_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_radial_derivative_quadratic_remainder_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_conj_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_conj_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_two_branch_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.hasDerivAt_radial_two_branch_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_two_branch_derivative_quadratic_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_two_branch_derivative_quadratic_remainder_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_radial_two_branch_derivative_quadratic_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_radial_two_branch_derivative_quadratic_remainder_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_norm_explicit_polar_two_branch_derivative_quadratic_remainder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_norm_explicit_polar_two_branch_derivative_quadratic_remainder_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_holomorphic_onePole_normalForm_with_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_holomorphic_onePole_normalForm_with_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_onePole_plus_conj_normalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_onePole_plus_conj_normalForm_with_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_onePole_plus_conj_normalForm_with_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_onePole_plus_conj_normalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_circle_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_circle_all_angles_onePole_plus_conj_normalForm_with_named_poleCoord

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_named_poleCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_named_poleCoord

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_transported_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_onePole_plus_conj_normalForm_with_transported_coordinates

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_radial_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_topologicalAnnularChart_radial_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_topologicalAnnularChart_norm_between_of_onePole_plus_conj_normalForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_topologicalAnnularChart_norm_between_of_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.realPart_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.realPart_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin

/-- info: 'SteklovLean.HuberOssermanMeromorphic.im_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.im_exp_cylinderPoleCoord_mul_eq_exp_mul_cos_sin

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_norm_between_of_onePole_plus_conj_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_norm_between_of_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_log_norm_between_of_onePole_plus_conj_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_log_norm_between_of_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.tendsto_cylinder_all_angles_normalized_norm_of_onePole_plus_conj_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.tendsto_cylinder_all_angles_normalized_norm_of_onePole_plus_conj_normalForm

/- The explicit normalized complex error estimate is guarded independently from its norm limit. -/
/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_normalized_complex_sub_pole_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_normalized_complex_sub_pole_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_normalized_norm_sub_coefficient_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_normalized_norm_sub_coefficient_lt

/-- info: 'SteklovLean.HuberOssermanMeromorphic.meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.meromorphicTrailingCoeffAt_ne_zero_of_order_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.tendsto_coordinate_mul_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.tendsto_coordinate_mul_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.tendsto_cylinder_coordinate_mul_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.tendsto_cylinder_coordinate_mul_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.tendsto_exp_neg_mul_norm_cylinder_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.tendsto_exp_neg_mul_norm_cylinder_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_norm_between_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_norm_between_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_norm_between_of_meromorphicOrder_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.eventually_cylinder_all_angles_norm_between_of_meromorphicOrder_eq_neg_one

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_coordinate_mul_analytic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_coordinate_mul_analytic_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_coordinate_sq_mul_analytic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_norm_coordinate_sq_mul_analytic_le

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_remainder_bound

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_quadratic_remainder_bound

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_quadratic_remainder_bound

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_radial_all_angles_realPart_onePole_plus_conj_normalForm_with_explicit_polar_coordinate

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_le_of_onePole_plus_conj_normalForm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_realPart_le_of_onePole_plus_conj_normalForm

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_nonzero_leading_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_cylinder_all_angles_onePole_plus_conj_normalForm_with_nonzero_leading_coefficient

/-- info: 'SteklovLean.HuberOssermanMeromorphic.exists_analytic_simplePole_factor_logDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanMeromorphic.exists_analytic_simplePole_factor_logDeriv

end AxiomCheck
