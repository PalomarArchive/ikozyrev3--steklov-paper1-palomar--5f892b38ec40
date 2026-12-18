module

public import SteklovLean.HalfSpaceFiniteWeakGreenJet
public import SteklovLean.WeakCompactLinearExpressionWithin

@[expose] public section

/-!
# Local boundary jets produce compact upper-half-plane jets

A smooth cutoff may meet the physical boundary.  If its support inside the
open upper half-plane stays in the domain of a finite weak jet, the full
Leibniz jet of the cutoff product is a `CompactUpperWeakFiniteJet`.  This is
the interface between a local boundary elliptic bootstrap and the finite
reflection/Sobolev endpoint.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceLocalWeakFiniteJet

open WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceFiniteWeakGreenJet
open WeakCompactLinearExpression
open WeakCompactLinearExpression.CompactLinearExpr
open WeakCompactLinearExpressionWithin

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- The precise output expected from a local boundary bootstrap before
cutoff localization.  The `L²` bounds include the physical boundary, while
the weak equations are tested in the open half-plane. -/
structure LocalUpperWeakFiniteJet (depth : ℕ) (V : Set CoordinatePlane)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) where
  memLp : ∀ directions, directions.length ≤ depth →
    MemLp (jet directions) 2 ν
  weak : ∀ directions (i : Fin 2), directions.length < depth →
    HasWeakLineDerivAtOnLocallyL2 volume
      (jet directions) (jet (i :: directions)) (coordinateAxis i) V

namespace LocalUpperWeakFiniteJet

/-- Forget excess finite weak-jet depth without changing any representative
or the local domain. -/
theorem mono {depth target : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet) (h : target ≤ depth) :
    LocalUpperWeakFiniteJet target V jet where
  memLp directions hlength := data.memLp directions (hlength.trans h)
  weak directions i hlength := data.weak directions i (hlength.trans_le h)

end LocalUpperWeakFiniteJet

/-- All differentiated cutoff slots, with the newest derivative stored at
the head of the direction word. -/
def localizedJet (psi : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) :
    List (Fin 2) → CoordinatePlane → ℝ :=
  fun directions ↦
    eval jet (cutoffJetExpression psi coordinateAxis directions.reverse)

/-- Every localized jet slot has compact support, independently of the
support of the unlocalized representatives. -/
theorem localizedJet_hasCompactSupport
    (psi : CoordinatePlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) :
    HasCompactSupport (localizedJet psi jet directions) := by
  exact (coefficientsLocalized_cutoffJetExpression
    (U := Set.univ) psi hpsi hpsic (subset_univ _) coordinateAxis
      directions.reverse).eval_hasCompactSupport jet

theorem localizedJet_nil (psi : CoordinatePlane → ℝ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) :
    localizedJet psi jet [] = fun x ↦ psi x * jet [] x := rfl

/-- Relative cutoff localization packages a local finite boundary jet into
the compact jet consumed by the Green-trace and reflection machinery. -/
theorem LocalUpperWeakFiniteJet.toCompact
    {depth : ℕ} {V : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (psi : CoordinatePlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi)
    (hpsiV : tsupport psi ∩ openUpperHalfPlane ⊆ V) :
    CompactUpperWeakFiniteJet depth (localizedJet psi jet) where
  memLp directions hlength := by
    apply eval_memLp jet
      (cutoffJetExpression psi coordinateAxis directions.reverse)
      (coefficientsLocalizedWithin_cutoffJetExpression
        psi hpsi hpsic hpsiV coordinateAxis directions.reverse)
    exact (atomsSatisfy_cutoffJetExpression_order
      psi coordinateAxis directions.reverse).mono (fun atomDirections hatom ↦
        data.memLp atomDirections (by
          rw [List.length_reverse] at hatom
          exact hatom.trans hlength))
  weak directions i hlength := by
    have H := weak_cutoffJetExpression_step
      psi hpsi hpsic hpsiV jet coordinateAxis directions.reverse i
      (fun atomDirections hatom ↦ data.weak atomDirections i (by
        rw [List.length_reverse] at hatom
        exact lt_of_le_of_lt hatom hlength))
    simpa only [localizedJet, List.reverse_cons] using H.1
  compact directions _hlength := by
    let K : Set CoordinatePlane := tsupport psi ∩ upperHalfPlane
    have hK : IsCompact K := hpsic.inter_right isClosed_upper
    apply HasCompactSupport.intro hK
    intro x hxK
    by_cases hxupper : x ∈ upperHalfPlane
    · rw [indicator_of_mem hxupper]
      apply eval_eq_zero_of_not_mem
        (coefficientsLocalized_cutoffJetExpression
          psi hpsi hpsic (Subset.rfl) coordinateAxis directions.reverse)
      exact fun hxpsi ↦ hxK ⟨hxpsi, hxupper⟩
    · exact indicator_of_notMem hxupper _

end SteklovLean.HalfSpaceLocalWeakFiniteJet

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceLocalWeakFiniteJet.LocalUpperWeakFiniteJet.toCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalWeakFiniteJet.LocalUpperWeakFiniteJet.toCompact

end AxiomCheck
