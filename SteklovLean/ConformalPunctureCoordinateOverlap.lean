module

public import SteklovLean.ConformalPunctureCoordinateGerms
public import SteklovLean.ConformalTransitionOrientation

@[expose] public section

/-!
# Coordinate invariance from actual conformal overlap data

This module packages the exact local data that an overlap of conformal
puncture coordinates must provide.  Orientation may vary from end to end.
The resulting theorem is stated both for intrinsic germs and for the
fixed-radius presentation used in the article.
-/

noncomputable section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace SteklovLean.ConformalPunctureCoordinateOverlap

open ConformalVariableOrderPunctureAdmissibility
open ConformalPunctureCoordinateInvariance
open ConformalPunctureCoordinateGerms
open ConformalCoordinateLaurent
open ConformalTransitionOrientation

variable {J : Type*}

/-- A puncture-coordinate transition is either holomorphic or
antiholomorphic at zero, fixes zero, and has nonzero complex derivative in
the corresponding orientation. -/
def ConformalTransitionGerm (f : ℂ → ℂ) : Prop :=
  (AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0) ∨
    (AnalyticAt ℂ (fun z ↦ f (conj z)) 0 ∧ f 0 = 0 ∧
      deriv (fun z ↦ f (conj z)) 0 ≠ 0)

/-- A smooth plane transition that is conformal at zero and throughout a
neighborhood automatically supplies the analytic orientation certificate.
This is the local differential-geometric bridge needed for actual conformal
chart overlaps. -/
theorem conformalTransitionGerm_of_eventually_conformal
    (f : ℂ → ℂ) (hzero : f 0 = 0) (hsmooth : ContDiffAt ℝ 1 f 0)
    (hconf0 : ConformalAt f 0)
    (hconf : ∀ᶠ z in 𝓝 0, ConformalAt f z) :
    ConformalTransitionGerm f := by
  rcases analyticAt_or_analyticAt_comp_conj_of_eventually_conformal
      hsmooth hconf0 hconf with hhol | hanti
  · exact Or.inl ⟨hhol.1, hzero, hhol.2⟩
  · refine Or.inr ⟨?_, hzero, ?_⟩
    · simpa [Function.comp_def] using hanti.1
    · simpa [Function.comp_def] using hanti.2

/-- Version adapted to an end metric whose conformal factor may be singular at
the added point.  Conformality is required only on the punctured neighborhood;
`C¹` regularity makes the singularity removable, while nonzero real Jacobian
at zero supplies the nonzero complex derivative. -/
theorem conformalTransitionGerm_of_punctured_conformal
    (f : ℂ → ℂ) (hzero : f 0 = 0) (hsmooth : ContDiffAt ℝ 1 f 0)
    (hdet : (fderiv ℝ f 0).det ≠ 0)
    (hconf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ConformalAt f z) :
    ConformalTransitionGerm f := by
  rcases analyticAt_or_analyticAt_comp_conj_of_punctured_conformal
      hsmooth hdet hconf with hhol | hanti
  · exact Or.inl ⟨hhol.1, hzero, hhol.2⟩
  · refine Or.inr ⟨?_, hzero, ?_⟩
    · simpa [Function.comp_def] using hanti.1
    · simpa [Function.comp_def] using hanti.2

/-- Metric form of the local transition theorem.  Two positive Euclidean
conformal readings of one metric force the coordinate transition to be
conformal; the Jacobian-sign theorem then supplies its analytic orientation. -/
theorem conformalTransitionGerm_of_metric_pullback
    (f : ℂ → ℂ) (hzero : f 0 = 0) (hsmooth : ContDiffAt ℝ 1 f 0)
    (μ ν : ℂ → ℝ) (hμ0 : 0 < μ 0) (hν0 : 0 < ν 0)
    (hmetric0 : ∀ u v : ℂ,
      μ 0 * inner ℝ u v =
        ν 0 * inner ℝ ((fderiv ℝ f 0) u) ((fderiv ℝ f 0) v))
    (hμ : ∀ᶠ z in 𝓝 0, 0 < μ z) (hν : ∀ᶠ z in 𝓝 0, 0 < ν z)
    (hmetric : ∀ᶠ z in 𝓝 0, ∀ u v : ℂ,
      μ z * inner ℝ u v =
        ν z * inner ℝ ((fderiv ℝ f z) u) ((fderiv ℝ f z) v)) :
    ConformalTransitionGerm f := by
  have hconf0 : ConformalAt f 0 :=
    conformalAt_of_two_positive_pullback_inner hμ0 hν0 hmetric0
  have hconf : ∀ᶠ z in 𝓝 0, ConformalAt f z := by
    filter_upwards [hμ, hν, hmetric] with z hμz hνz hmetricz
    exact conformalAt_of_two_positive_pullback_inner hμz hνz hmetricz
  exact conformalTransitionGerm_of_eventually_conformal
    f hzero hsmooth hconf0 hconf

/-- Punctured metric form needed by the article.  The factors `μ` and `ν` are
never evaluated at zero, so they may have the end singularities allowed by
the standing hypotheses. -/
theorem conformalTransitionGerm_of_punctured_metric_pullback
    (f : ℂ → ℂ) (hzero : f 0 = 0) (hsmooth : ContDiffAt ℝ 1 f 0)
    (hdet : (fderiv ℝ f 0).det ≠ 0) (μ ν : ℂ → ℝ)
    (hμ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < μ z)
    (hν : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < ν z)
    (hmetric : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ u v : ℂ,
      μ z * inner ℝ u v =
        ν z * inner ℝ ((fderiv ℝ f z) u) ((fderiv ℝ f z) v)) :
    ConformalTransitionGerm f := by
  have hconf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ConformalAt f z := by
    filter_upwards [hμ, hν, hmetric] with z hμz hνz hmetricz
    exact conformalAt_of_two_positive_pullback_inner hμz hνz hmetricz
  exact conformalTransitionGerm_of_punctured_conformal
    f hzero hsmooth hdet hconf

/-- Fully local chart-transition form: smoothness of a transition and a local
left inverse gives center nondegeneracy, while the two singular conformal
metric readings are used only off the puncture. -/
theorem conformalTransitionGerm_of_punctured_metric_pullback_of_leftInverse
    (f g : ℂ → ℂ) (hzero : f 0 = 0) (hsmooth : ContDiffAt ℝ 1 f 0)
    (hginv : DifferentiableAt ℝ g (f 0))
    (hinv : g ∘ f =ᶠ[𝓝 (0 : ℂ)] id) (μ ν : ℂ → ℝ)
    (hμ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < μ z)
    (hν : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < ν z)
    (hmetric : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ u v : ℂ,
      μ z * inner ℝ u v =
        ν z * inner ℝ ((fderiv ℝ f z) u) ((fderiv ℝ f z) v)) :
    ConformalTransitionGerm f := by
  have hdet : (fderiv ℝ f 0).det ≠ 0 :=
    det_fderiv_ne_zero_of_eventually_leftInverse
      (hsmooth.differentiableAt one_ne_zero) hginv hinv
  exact conformalTransitionGerm_of_punctured_metric_pullback
    f hzero hsmooth hdet μ ν hμ hν hmetric

/-- Mixed holomorphic/antiholomorphic transitions still transport all
principal-part germs.  The orientation can be chosen independently at every
end. -/
theorem conformalTransition_germTransportsPrincipalParts
    (order : J → ℕ) (change : J → ℂ → ℂ)
    (hchange : ∀ l, ConformalTransitionGerm (change l)) :
    GermTransportsPrincipalParts order change := by
  intro S hS
  have hlocal : ∀ l : J,
      ∃ r : ℝ, 0 < r ∧
        MapsTo (change l) (ball (0 : ℂ) r \ {0})
          (ball (0 : ℂ) (S l) \ {0}) ∧
        ∀ c : Fin (2 * order l + 1) → ℝ,
          ∃ d : Fin (2 * order l + 1) → ℝ, ∃ C : ℝ,
            ∀ z ∈ ball (0 : ℂ) r \ {0},
              |HigherOrderPuncturePrincipalParts.principalPart
                  (order l) c (change l z) -
                HigherOrderPuncturePrincipalParts.principalPart
                  (order l) d z| ≤ C := by
    intro l
    rcases hchange l with hhol | hanti
    · let orderOne : Unit → ℕ := fun _ ↦ order l
      let targetOne : Unit → ℝ := fun _ ↦ S l
      let changeOne : Unit → ℂ → ℂ := fun _ ↦ change l
      obtain ⟨R, hR, ht⟩ := exists_radii_transportsPrincipalParts
        orderOne targetOne (fun _ ↦ hS l) changeOne
        (fun _ ↦ hhol.1) (fun _ ↦ hhol.2.1) (fun _ ↦ hhol.2.2)
      exact ⟨R (), hR (), ht.1 (), ht.2 ()⟩
    · let orderOne : Unit → ℕ := fun _ ↦ order l
      let targetOne : Unit → ℝ := fun _ ↦ S l
      let changeOne : Unit → ℂ → ℂ := fun _ ↦ change l
      obtain ⟨R, hR, ht⟩ :=
        exists_radii_antiholomorphic_transportsPrincipalParts
          orderOne targetOne (fun _ ↦ hS l) changeOne
          (fun _ ↦ hanti.1) (fun _ ↦ hanti.2.1) (fun _ ↦ hanti.2.2)
      exact ⟨R (), hR (), ht.1 (), ht.2 ()⟩
  choose R hR hmap hparts using hlocal
  exact ⟨R, hR, ⟨hmap, hparts⟩⟩

/-- Complete local overlap data for two choices of conformal puncture
coordinates.  Inverse identities are needed only as germs. -/
structure ConformalCoordinateGermOverlap (order : J → ℕ) where
  toFun : J → ℂ → ℂ
  invFun : J → ℂ → ℂ
  to_conformal : ∀ l, ConformalTransitionGerm (toFun l)
  inv_conformal : ∀ l, ConformalTransitionGerm (invFun l)
  left_inv : ∃ R : J → ℝ, (∀ l, 0 < R l) ∧
    ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → invFun l (toFun l z) = z
  right_inv : ∃ S : J → ℝ, (∀ l, 0 < S l) ∧
    ∀ l z, z ∈ ball (0 : ℂ) (S l) \ {0} → toFun l (invFun l z) = z

/-- Conformal overlap data instantiate the corrected germ equivalence. -/
def ConformalCoordinateGermOverlap.toAdmissibleEquiv
    {order : J → ℕ} (e : ConformalCoordinateGermOverlap order) :
    AdmissibleCoordinateGermEquiv order where
  toFun := e.toFun
  invFun := e.invFun
  to_transports := conformalTransition_germTransportsPrincipalParts
    order e.toFun e.to_conformal
  inv_transports := conformalTransition_germTransportsPrincipalParts
    order e.invFun e.inv_conformal
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Coordinate invariance for the intrinsic admissible germ under an actual
holomorphic-or-antiholomorphic overlap. -/
theorem admissibleGerm_iff_conformalOverlap
    [Fintype J] (order : J → ℕ) (e : ConformalCoordinateGermOverlap order)
    (u : J → ℂ → ℝ) :
    AdmissibleGerm order u ↔
      AdmissibleGerm order (pullbackReadings e.toFun u) :=
  admissibleGerm_iff_pullback order e.toAdmissibleEquiv u

/-- Exact fixed-radius statement used by the article.  Smoothness of the
actual readings enters only through annular boundedness, which follows from
continuity on closed annuli. -/
theorem admissible_fixed_iff_conformalOverlap
    [Fintype J] (order : J → ℕ) (e : ConformalCoordinateGermOverlap order)
    (R S : J → ℝ) (hR : ∀ l, 0 < R l) (hS : ∀ l, 0 < S l)
    (u : J → ℂ → ℝ)
    (hu : AnnularRemaindersBounded order S u)
    (hpull : AnnularRemaindersBounded order R
      (pullbackReadings e.toFun u)) :
    (∃ c, HasCoefficients order S u c) ↔
      ∃ d, HasCoefficients order R (pullbackReadings e.toFun u) d := by
  calc
    (∃ c, HasCoefficients order S u c) ↔ AdmissibleGerm order u :=
      admissible_fixed_iff_germ order S hS u hu
    _ ↔ AdmissibleGerm order (pullbackReadings e.toFun u) :=
      admissibleGerm_iff_conformalOverlap order e u
    _ ↔ ∃ d, HasCoefficients order R (pullbackReadings e.toFun u) d :=
      (admissible_fixed_iff_germ order R hR
        (pullbackReadings e.toFun u) hpull).symm

end SteklovLean.ConformalPunctureCoordinateOverlap

section AxiomCheck

open SteklovLean.ConformalPunctureCoordinateOverlap

/-- info: 'SteklovLean.ConformalPunctureCoordinateOverlap.conformalTransition_germTransportsPrincipalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalTransition_germTransportsPrincipalParts

/-- info: 'SteklovLean.ConformalPunctureCoordinateOverlap.conformalTransitionGerm_of_eventually_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalTransitionGerm_of_eventually_conformal

/-- info: 'SteklovLean.ConformalPunctureCoordinateOverlap.conformalTransitionGerm_of_metric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalTransitionGerm_of_metric_pullback

/-- info: 'SteklovLean.ConformalPunctureCoordinateOverlap.conformalTransitionGerm_of_punctured_metric_pullback_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalTransitionGerm_of_punctured_metric_pullback_of_leftInverse

/-- info: 'SteklovLean.ConformalPunctureCoordinateOverlap.admissible_fixed_iff_conformalOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_fixed_iff_conformalOverlap

end AxiomCheck
