module

public import SteklovLean.ConformalCoordinateLaurent

@[expose] public section

/-!
# Germ-level coordinate invariance at conformal punctures

Round disks are not preserved exactly by nonlinear biholomorphic germs.  The
correct coordinate-independent object is therefore the bounded-remainder
germ: the estimate holds on some positive disk at every end.  This module
replaces the overly rigid two-sided disk interface by independent one-way
shrinking in the two coordinate directions.
-/

noncomputable section

open Metric Set
open scoped ComplexConjugate

namespace SteklovLean.ConformalPunctureCoordinateGerms

open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open ConformalPunctureCoordinateInvariance
open ConformalCoordinateLaurent

variable {J : Type*} [Fintype J]

/-- Bounded-remainder admissibility as a germ at every puncture. -/
def HasCoefficientsGerm (order : J → ℕ) (u : J → ℂ → ℝ)
    (c : Coefficients J order) : Prop :=
  ∃ R : J → ℝ, (∀ l, 0 < R l) ∧ HasCoefficients order R u c

/-- Existence of some coefficient vector for the admissible germ. -/
def AdmissibleGerm (order : J → ℕ) (u : J → ℂ → ℝ) : Prop :=
  ∃ c, HasCoefficientsGerm order u c

/-- The regularity input needed to enlarge a puncture germ to a chosen chart
disk: every principal-part remainder is bounded on each closed-away-from-zero
annulus inside that disk. -/
def AnnularRemaindersBounded (order : J → ℕ) (R : J → ℝ)
    (u : J → ℂ → ℝ) : Prop :=
  ∀ c : Coefficients J order, ∀ l (r : ℝ), 0 < r → r < R l →
    ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) (R l) \ ball (0 : ℂ) r,
      |u l z - HigherOrderPuncturePrincipalParts.principalPart
        (order l) (c l) z| ≤ C

omit [Fintype J] in
/-- Continuity of the actual reading on every closed annulus supplies the
annular boundedness used by the fixed-radius/germ bridge. -/
theorem annularRemaindersBounded_of_continuousOn
    (order : J → ℕ) (R : J → ℝ) (u : J → ℂ → ℝ)
    (hu : ∀ l (r : ℝ), 0 < r →
      ContinuousOn (u l) (closedBall (0 : ℂ) (R l) \ ball (0 : ℂ) r)) :
    AnnularRemaindersBounded order R u := by
  intro c l r hr _hrR
  let K := closedBall (0 : ℂ) (R l) \ ball (0 : ℂ) r
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (R l)).diff isOpen_ball
  have hzero : ∀ z ∈ K, z ≠ 0 := by
    intro z hz hz0
    subst z
    exact hz.2 (by simpa using hr)
  have hprincipal : ContinuousOn
      (HigherOrderPuncturePrincipalParts.principalPart (order l) (c l)) K := by
    intro z hz
    have hz0 := hzero z hz
    exact (HigherOrderPuncturePrincipalParts.harmonicAt_principalPart
      (order l) (c l) hz0).1.continuousAt.continuousWithinAt
  have hdiff : ContinuousOn (fun z ↦ u l z -
      HigherOrderPuncturePrincipalParts.principalPart (order l) (c l) z) K :=
    (hu l r hr).sub hprincipal
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdiff
  refine ⟨C, ?_⟩
  intro z hz
  have hzK : z ∈ K :=
    ⟨mem_closedBall'.2 (mem_ball'.1 hz.1).le, hz.2⟩
  simpa [Real.norm_eq_abs] using hC z hzK

omit [Fintype J] in
/-- A bounded-remainder estimate restricts to smaller disks. -/
theorem hasCoefficients_mono_radius
    (order : J → ℕ) {R S : J → ℝ} {u : J → ℂ → ℝ}
    {c : Coefficients J order} (hSR : ∀ l, S l ≤ R l)
    (hc : HasCoefficients order R u c) :
    HasCoefficients order S u c := by
  intro l
  obtain ⟨C, hC⟩ := hc l
  exact ⟨C, fun z hz ↦ hC z
    ⟨ball_subset_ball (hSR l) hz.1, hz.2⟩⟩

/-- Equality on some punctured neighborhood preserves the admissible germ. -/
theorem hasCoefficientsGerm_congr
    (order : J → ℕ) {u v : J → ℂ → ℝ}
    (huv : ∃ T : J → ℝ, (∀ l, 0 < T l) ∧
      ∀ l, EqOn (u l) (v l) (ball (0 : ℂ) (T l) \ {0})) :
    AdmissibleGerm order u ↔ AdmissibleGerm order v := by
  obtain ⟨T, hT, huv⟩ := huv
  constructor
  · rintro ⟨c, R, hR, hc⟩
    let Q : J → ℝ := fun l ↦ min (R l) (T l)
    have hQ : ∀ l, 0 < Q l := fun l ↦ lt_min (hR l) (hT l)
    have hcQ : HasCoefficients order Q u c :=
      hasCoefficients_mono_radius order (fun l ↦ min_le_left _ _) hc
    have heq : ∀ l, EqOn (u l) (v l) (ball (0 : ℂ) (Q l) \ {0}) := by
      intro l z hz
      exact huv l ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    obtain ⟨d, hd⟩ := (hasCoefficients_congr_on order Q heq).mp ⟨c, hcQ⟩
    exact ⟨d, Q, hQ, hd⟩
  · rintro ⟨c, R, hR, hc⟩
    let Q : J → ℝ := fun l ↦ min (R l) (T l)
    have hQ : ∀ l, 0 < Q l := fun l ↦ lt_min (hR l) (hT l)
    have hcQ : HasCoefficients order Q v c :=
      hasCoefficients_mono_radius order (fun l ↦ min_le_left _ _) hc
    have heq : ∀ l, EqOn (v l) (u l) (ball (0 : ℂ) (Q l) \ {0}) := by
      intro l z hz
      exact (huv l ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩).symm
    obtain ⟨d, hd⟩ := (hasCoefficients_congr_on order Q heq).mp ⟨c, hcQ⟩
    exact ⟨d, Q, hQ, hd⟩

omit [Fintype J] in
/-- Under annular boundedness, the intrinsic germ condition is equivalent to
the article's estimate on any prescribed positive chart disk. -/
theorem hasCoefficients_fixed_iff_germ
    (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
    (u : J → ℂ → ℝ) (hann : AnnularRemaindersBounded order R u)
    (c : Coefficients J order) :
    HasCoefficients order R u c ↔ HasCoefficientsGerm order u c := by
  constructor
  · intro hc
    exact ⟨R, hR, hc⟩
  · rintro ⟨S, hS, hc⟩
    intro l
    let r : ℝ := min (S l) (R l) / 2
    have hr : 0 < r := half_pos (lt_min (hS l) (hR l))
    have hrS : r < S l :=
      (half_lt_self (lt_min (hS l) (hR l))).trans_le (min_le_left _ _)
    have hrR : r < R l :=
      (half_lt_self (lt_min (hS l) (hR l))).trans_le (min_le_right _ _)
    obtain ⟨B, hB⟩ := hc l
    obtain ⟨A, hA⟩ := hann c l r hr hrR
    refine ⟨max A B, ?_⟩
    intro z hz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · exact (hB z ⟨ball_subset_ball hrS.le hzr, hz.2⟩).trans (le_max_right _ _)
    · exact (hA z ⟨hz.1, hzr⟩).trans (le_max_left _ _)

omit [Fintype J] in
/-- Existential admissibility has the same fixed-radius/germ equivalence. -/
theorem admissible_fixed_iff_germ
    (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
    (u : J → ℂ → ℝ) (hann : AnnularRemaindersBounded order R u) :
    (∃ c, HasCoefficients order R u c) ↔ AdmissibleGerm order u := by
  constructor <;> rintro ⟨c, hc⟩
  · exact ⟨c, (hasCoefficients_fixed_iff_germ order R hR u hann c).mp hc⟩
  · exact ⟨c, (hasCoefficients_fixed_iff_germ order R hR u hann c).mpr hc⟩

/-- A coordinate change transports principal parts as germs if it can shrink
its source radii independently for every prescribed positive target family. -/
def GermTransportsPrincipalParts (order : J → ℕ)
    (change : J → ℂ → ℂ) : Prop :=
  ∀ S : J → ℝ, (∀ l, 0 < S l) →
    ∃ R : J → ℝ, (∀ l, 0 < R l) ∧
      TransportsPrincipalParts order R S change

/-- One-way germ transport preserves bounded-remainder admissibility. -/
theorem admissibleGerm_pullback
    (order : J → ℕ) (change : J → ℂ → ℂ)
    (hchange : GermTransportsPrincipalParts order change)
    {u : J → ℂ → ℝ} (hu : AdmissibleGerm order u) :
    AdmissibleGerm order (pullbackReadings change u) := by
  obtain ⟨c, S, hS, hc⟩ := hu
  obtain ⟨R, hR, htransport⟩ := hchange S hS
  obtain ⟨d, hd⟩ := hasCoefficients_pullback order R S change htransport hc
  exact ⟨d, R, hR, hd⟩

/-- Mutually inverse coordinate germs.  Each direction may shrink its source
radius independently; inverse identities are required only near the
punctures. -/
structure AdmissibleCoordinateGermEquiv (order : J → ℕ) where
  toFun : J → ℂ → ℂ
  invFun : J → ℂ → ℂ
  to_transports : GermTransportsPrincipalParts order toFun
  inv_transports : GermTransportsPrincipalParts order invFun
  left_inv : ∃ R : J → ℝ, (∀ l, 0 < R l) ∧
    ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → invFun l (toFun l z) = z
  right_inv : ∃ S : J → ℝ, (∀ l, 0 < S l) ∧
    ∀ l z, z ∈ ball (0 : ℂ) (S l) \ {0} → toFun l (invFun l z) = z

/-- Exact coordinate invariance at the germ level, without the false demand
that nonlinear transitions map one round disk bijectively onto another. -/
theorem admissibleGerm_iff_pullback
    (order : J → ℕ) (e : AdmissibleCoordinateGermEquiv order)
    (u : J → ℂ → ℝ) :
    AdmissibleGerm order u ↔
      AdmissibleGerm order (pullbackReadings e.toFun u) := by
  constructor
  · exact admissibleGerm_pullback order e.toFun e.to_transports
  · intro hu
    have hinv := admissibleGerm_pullback order e.invFun e.inv_transports hu
    apply (hasCoefficientsGerm_congr order (u :=
      pullbackReadings e.invFun (pullbackReadings e.toFun u)) (v := u) ?_).mp hinv
    obtain ⟨S, hS, hright⟩ := e.right_inv
    refine ⟨S, hS, ?_⟩
    intro l z hz
    simp only [pullbackReadings, hright l z hz]

/-- The holomorphic Laurent theorem supplies germ transport. -/
theorem holomorphic_germTransportsPrincipalParts
    (order : J → ℕ) (change : J → ℂ → ℂ)
    (hanalytic : ∀ l, AnalyticAt ℂ (change l) 0)
    (hzero : ∀ l, change l 0 = 0)
    (hderiv : ∀ l, deriv (change l) 0 ≠ 0) :
    GermTransportsPrincipalParts order change := by
  intro S hS
  exact exists_radii_transportsPrincipalParts order S hS change
    hanalytic hzero hderiv

/-- The conjugation reduction supplies antiholomorphic germ transport. -/
theorem antiholomorphic_germTransportsPrincipalParts
    (order : J → ℕ) (change : J → ℂ → ℂ)
    (hanalytic : ∀ l, AnalyticAt ℂ (fun z ↦ change l (conj z)) 0)
    (hzero : ∀ l, change l 0 = 0)
    (hderiv : ∀ l, deriv (fun z ↦ change l (conj z)) 0 ≠ 0) :
    GermTransportsPrincipalParts order change := by
  intro S hS
  exact exists_radii_antiholomorphic_transportsPrincipalParts order S hS
    change hanalytic hzero hderiv

end SteklovLean.ConformalPunctureCoordinateGerms

section AxiomCheck

open SteklovLean.ConformalPunctureCoordinateGerms

/-- info: 'SteklovLean.ConformalPunctureCoordinateGerms.admissibleGerm_iff_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissibleGerm_iff_pullback

/-- info: 'SteklovLean.ConformalPunctureCoordinateGerms.holomorphic_germTransportsPrincipalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holomorphic_germTransportsPrincipalParts

/-- info: 'SteklovLean.ConformalPunctureCoordinateGerms.antiholomorphic_germTransportsPrincipalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms antiholomorphic_germTransportsPrincipalParts

/-- info: 'SteklovLean.ConformalPunctureCoordinateGerms.annularRemaindersBounded_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms annularRemaindersBounded_of_continuousOn

/-- info: 'SteklovLean.ConformalPunctureCoordinateGerms.admissible_fixed_iff_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_fixed_iff_germ

end AxiomCheck
