module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Logic.Equiv.List
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

/-!
# Gluing a measure from compatible local pieces on a countable cover

## What was missing

Mathlib knows how to *compare* measures on a cover but not how to *build* one:

* `MeasureTheory.Measure.ext_of_iUnion_eq_univ` — two measures agreeing on each member of a
  countable cover are equal;
* `MeasureTheory.Measure.restrict_iUnion_congr` — local-to-global for equality of measures.

Both are uniqueness statements.  A search of `Mathlib/MeasureTheory/` (`grep -rn "ofCover"`,
`grep -rni "glue"`) turns up *no* constructor producing a measure out of a compatible family
of local measures; the names `Measure.ofCover`, `Measure.glue`, `Measure.ofLocal`,
`Measure.ofRestrict`, `Measure.ofAtlas` are all unknown constants.  This file supplies the
existence half, which is what one needs to define the Riemannian measure of a manifold from
its chart-by-chart pushforwards of Lebesgue measure.

## The construction

Partitions of unity are avoided entirely: we disjointify the cover with the
`GeneralizedBooleanAlgebra`-valued `disjointed` (already stated in Mathlib for an arbitrary
`[LinearOrder ι] [LocallyFiniteOrderBot ι]`) and sum:

    ofCover U μ = Measure.sum fun i => (μ i).restrict (disjointed U i).

## Main declarations

* `MeasurableSet.disjointed'` — measurability of `disjointed U i` for a general index type.
  Mathlib's `MeasurableSet.disjointed` is hard-coded to `f : ℕ → Set α` and was never
  generalised alongside `disjointed` itself; the general case is a one-liner from
  `disjointedRec`, but it is not in Mathlib.
* `MeasureTheory.Measure.ofCover` — **the constructor**.
* `MeasureTheory.Measure.ofCover_apply` — unfolding lemma.
* `MeasureTheory.Measure.ofCover_restrict` — **the characterisation**:
  `(ofCover U μ).restrict (U i) = (μ i).restrict (U i)` under pairwise compatibility.
* `MeasureTheory.Measure.ofCover_apply_of_subset` — pointwise form, the one a manifold
  construction actually calls: on a measurable set inside one chart domain the glued measure
  *is* the chart measure.
* `MeasureTheory.Measure.ofCover_const`, `eq_ofCover`, `existsUnique_of_cover` — sanity
  consequences: gluing a constant family returns it, uniqueness, and the packaged `∃!`.
* `MeasureTheory.Measure.ofCover_congr_restrict` — the values of `μ i` off `U i` are ignored,
  so any global extension of a chart-local measure may be fed in.
* `MeasureTheory.Measure.ofCover'`, `ofCover'_restrict`, `ofCover'_apply_of_subset` — the same
  for an arbitrary `Encodable` (hence arbitrary countable) index type with no order at all,
  which is the shape of a manifold atlas.
* `MeasureTheory.Measure.existsUnique_of_open_cover` — in a second-countable space an open
  cover indexed by a **completely arbitrary** type may be used: Lindelöf extracts a countable
  subcover, and the resulting measure still restricts correctly on *every* member of the
  original, uncountable, family.
* `MeasureTheory.Measure.existsUnique_of_chartAt` — the manifold-facing capstone: a compatible
  assignment of a measure to each chart domain of a second-countable charted space (in
  particular a manifold with boundary or corners, whose model spaces are made measurable by
  `SteklovLean.ManifoldMeasurable`) glues to a unique global measure.

## Deviations from the originally proposed statement

1. The hypothesis `⋃ i, U i = univ` is **not** needed for `ofCover_restrict`: the proof only
   uses `U i ⊆ ⋃ j, U j`, a tautology.  It is retained where genuinely used
   (`ofCover_const`, `eq_ofCover`, `ext_of_restrict_cover`, the `∃!` statements).
2. `ι = ℕ` is replaced by `[LinearOrder ι] [LocallyFiniteOrderBot ι]`.  `LinearOrder` rather
   than `PartialOrder` because `disjoint_disjointed` is stated only for linear orders.
3. `hUm : ∀ i, MeasurableSet (U i)` is **added** to `ofCover_restrict` and its consequences,
   where it is genuinely required — both for the measurability of `disjointed U i` and to apply
   `measure_iUnion`.  It is *not* needed for `restrict_congr_of_cover`, which is a statement
   about two arbitrary measures and follows from `restrict_iUnion_congr` alone.
4. `[Countable ι]` is needed exactly once, in `measure_iUnion`, to reassemble
   `∑' j, μ i (s ∩ U i ∩ disjointed U j)` into `μ i (s ∩ U i)`.
-/

open MeasureTheory Set Function

variable {α ι : Type*} [MeasurableSpace α]

/-- Measurability of `disjointed U i` for a general index type.  Mathlib's
`MeasurableSet.disjointed` is hard-coded to `U : ℕ → Set α` even though `disjointed` itself is
stated for any `[LinearOrder ι] [LocallyFiniteOrderBot ι]`; the honest upstream change is to
generalise that lemma in place, for which this proof term works verbatim. -/
theorem MeasurableSet.disjointed' [LinearOrder ι] [LocallyFiniteOrderBot ι] {U : ι → Set α}
    (hUm : ∀ i, MeasurableSet (U i)) (i : ι) : MeasurableSet (disjointed U i) :=
  disjointedRec (fun _ _ ht => ht.diff (hUm _)) (hUm i)

namespace MeasureTheory
namespace Measure

variable {α ι : Type*} [MeasurableSpace α]

/-! ## The constructor -/

section Order

variable [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Glue a family of measures `μ i`, each thought of as living on `U i`, into a single measure
on `α`, by summing their restrictions to the disjointification of the cover. -/
noncomputable def ofCover (U : ι → Set α) (μ : ι → Measure α) : Measure α :=
  Measure.sum fun i => (μ i).restrict (disjointed U i)

theorem ofCover_apply (U : ι → Set α) (μ : ι → Measure α) {s : Set α} (hs : MeasurableSet s) :
    ofCover U μ s = ∑' i, (μ i) (s ∩ disjointed U i) := by
  rw [ofCover, sum_apply _ hs]
  exact tsum_congr fun i => restrict_apply hs

/-- Only the restriction of `μ i` to `U i` matters: the values of `μ i` off `U i` are ignored.
Hence any global extension of a chart-local measure may be fed to `ofCover`. -/
theorem ofCover_congr_restrict (U : ι → Set α) (μ : ι → Measure α)
    (hUm : ∀ i, MeasurableSet (U i)) :
    ofCover U μ = ofCover U (fun i => (μ i).restrict (U i)) := by
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [restrict_restrict (MeasurableSet.disjointed' hUm i),
    inter_eq_left.2 (disjointed_subset U i)]

end Order

/-! ## Uniqueness helpers (no order needed) -/

section Countable

variable [Countable ι]

/-- Local-to-global for restrictions: if two measures agree on `U i ∩ V` for every member of a
countable cover, they agree on `V`. -/
theorem restrict_congr_of_cover {U : ι → Set α} (hU : (⋃ i, U i) = univ)
    {ν₁ ν₂ : Measure α} {V : Set α}
    (h : ∀ i, ν₁.restrict (U i ∩ V) = ν₂.restrict (U i ∩ V)) :
    ν₁.restrict V = ν₂.restrict V := by
  have hV : V = ⋃ i, (U i ∩ V) := by rw [← iUnion_inter, hU, univ_inter]
  rw [hV, restrict_iUnion_congr]
  exact h

end Countable

/-! ## The characterisation -/

section Main

variable [Countable ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- **Characterisation of `ofCover`.**  If the local measures agree on the overlaps, the glued
measure restricts on each `U i` to the piece it came from.

Note that no hypothesis that the `U i` cover `α` is required. -/
theorem ofCover_restrict {U : ι → Set α} {μ : ι → Measure α}
    (hUm : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : ι) : (ofCover U μ).restrict (U i) = (μ i).restrict (U i) := by
  ext s hs
  have hsU : MeasurableSet (s ∩ U i) := hs.inter (hUm i)
  rw [restrict_apply hs, restrict_apply hs, ofCover_apply U μ hsU]
  -- on each disjointified piece, compatibility lets us replace `μ j` by `μ i`
  have key : ∀ j, (μ j) (s ∩ U i ∩ disjointed U j) = (μ i) (s ∩ U i ∩ disjointed U j) := by
    intro j
    have hm : MeasurableSet (s ∩ U i ∩ disjointed U j) :=
      hsU.inter (MeasurableSet.disjointed' hUm j)
    have hsub : s ∩ U i ∩ disjointed U j ⊆ U i ∩ U j := fun x hx =>
      ⟨hx.1.2, disjointed_subset U j hx.2⟩
    have h := congrArg (fun ν : Measure α => ν (s ∩ U i ∩ disjointed U j)) (hcompat i j)
    simp only [restrict_apply hm, inter_eq_self_of_subset_left hsub] at h
    exact h.symm
  simp_rw [key]
  -- and countable additivity of the single measure `μ i` reassembles the sum
  have hdisj : Pairwise (Disjoint on fun j => s ∩ U i ∩ disjointed U j) := fun j k hjk =>
    (disjoint_disjointed U hjk).mono inter_subset_right inter_subset_right
  have hadd := measure_iUnion (μ := μ i) hdisj
    (fun j => hsU.inter (MeasurableSet.disjointed' hUm j))
  rw [← hadd, ← inter_iUnion, iUnion_disjointed]
  congr 1
  exact inter_eq_left.2 fun x hx => mem_iUnion.2 ⟨i, hx.2⟩

/-- Pointwise form of the characterisation: on a measurable set contained in a single member of
the cover, the glued measure *is* the local measure.  This is the form a manifold construction
actually calls. -/
theorem ofCover_apply_of_subset {U : ι → Set α} {μ : ι → Measure α}
    (hUm : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : ι) {s : Set α} (hs : MeasurableSet s) (hsub : s ⊆ U i) :
    ofCover U μ s = (μ i) s := by
  have h := congrArg (fun ν : Measure α => ν s) (ofCover_restrict hUm hcompat i)
  simpa only [restrict_apply hs, inter_eq_self_of_subset_left hsub] using h

/-- Sanity consequence: gluing the constant family `fun _ => ν` over a cover returns `ν`. -/
theorem ofCover_const {U : ι → Set α} (hUm : ∀ i, MeasurableSet (U i))
    (hU : (⋃ i, U i) = univ) (ν : Measure α) : ofCover U (fun _ => ν) = ν := by
  rw [ofCover, ← restrict_iUnion (disjoint_disjointed U)
    (fun i => MeasurableSet.disjointed' hUm i), iUnion_disjointed, hU, restrict_univ]

/-- Sanity consequence: `ofCover U μ` is *the* measure with the prescribed restrictions. -/
theorem eq_ofCover {U : ι → Set α} {μ : ι → Measure α} (hUm : ∀ i, MeasurableSet (U i))
    (hU : (⋃ i, U i) = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    {ν : Measure α} (hν : ∀ i, ν.restrict (U i) = (μ i).restrict (U i)) :
    ν = ofCover U μ :=
  Measure.ext_of_iUnion_eq_univ hU fun i => (hν i).trans (ofCover_restrict hUm hcompat i).symm

end Main

/-! ## Arbitrary countable index type (no order) -/

section Encodable

variable [Encodable ι]

open Encodable in
/-- `Measure.ofCover` for an arbitrary `Encodable` index type, obtained by transporting the
family to `ℕ` along `Encodable.decode`.  For a bare `[Countable ι]` use
`letI := Encodable.ofCountable ι`. -/
noncomputable def ofCover' (U : ι → Set α) (μ : ι → Measure α) : Measure α :=
  ofCover (fun n : ℕ => (decode (α := ι) n).elim ∅ U) (fun n : ℕ => (decode (α := ι) n).elim 0 μ)

open Encodable in
/-- The characterisation for an unordered countable index type. -/
theorem ofCover'_restrict {U : ι → Set α} {μ : ι → Measure α}
    (hUm : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : ι) : (ofCover' U μ).restrict (U i) = (μ i).restrict (U i) := by
  have hVm : ∀ n : ℕ, MeasurableSet ((decode (α := ι) n).elim ∅ U) := by
    intro n; cases h : decode (α := ι) n with
    | none => simp
    | some j => simpa using hUm j
  have hVc : ∀ n m : ℕ,
      ((decode (α := ι) n).elim 0 μ).restrict
          ((decode (α := ι) n).elim ∅ U ∩ (decode (α := ι) m).elim ∅ U)
        = ((decode (α := ι) m).elim 0 μ).restrict
          ((decode (α := ι) n).elim ∅ U ∩ (decode (α := ι) m).elim ∅ U) := by
    intro n m
    cases hn : decode (α := ι) n with
    | none => simp
    | some j =>
      cases hm : decode (α := ι) m with
      | none => simp
      | some k => simpa using hcompat j k
  have h := ofCover_restrict hVm hVc (Encodable.encode i)
  rwa [Encodable.encodek i] at h

/-- Pointwise form for an unordered countable index type. -/
theorem ofCover'_apply_of_subset {U : ι → Set α} {μ : ι → Measure α}
    (hUm : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : ι) {s : Set α} (hs : MeasurableSet s) (hsub : s ⊆ U i) :
    ofCover' U μ s = (μ i) s := by
  have h := congrArg (fun ν : Measure α => ν s) (ofCover'_restrict hUm hcompat i)
  simpa only [restrict_apply hs, inter_eq_self_of_subset_left hsub] using h

end Encodable

/-! ## Existence and uniqueness, packaged -/

/-- **Gluing on a countable cover.**  A compatible family of local measures on a countable
measurable cover comes from exactly one global measure. -/
theorem existsUnique_of_cover [Countable ι] {U : ι → Set α} {μ : ι → Measure α}
    (hUm : ∀ i, MeasurableSet (U i)) (hU : (⋃ i, U i) = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! ν : Measure α, ∀ i, ν.restrict (U i) = (μ i).restrict (U i) := by
  have := Encodable.ofCountable ι
  exact ⟨ofCover' U μ, fun i => ofCover'_restrict hUm hcompat i, fun ν hν =>
    Measure.ext_of_iUnion_eq_univ hU fun i => (hν i).trans (ofCover'_restrict hUm hcompat i).symm⟩

/-- **Gluing on an arbitrary open cover of a second-countable space.**  The index type is
completely unconstrained: Lindelöf extracts a countable subcover, and the glued measure still
restricts correctly on *every* member of the original family. -/
theorem existsUnique_of_open_cover {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α]
    {U : ι → Set α} {μ : ι → Measure α}
    (hUo : ∀ i, IsOpen (U i)) (hU : (⋃ i, U i) = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! ν : Measure α, ∀ i, ν.restrict (U i) = (μ i).restrict (U i) := by
  have hUm : ∀ i, MeasurableSet (U i) := fun i => (hUo i).measurableSet
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have : Countable T := hTc.to_subtype
  have hTuniv : (⋃ j : T, U (j : ι)) = univ := by
    rw [← hU, ← hTU, ← Set.biUnion_eq_iUnion T fun i _ => U i]
  have := Encodable.ofCountable T
  set ν₀ : Measure α := ofCover' (fun j : T => U (j : ι)) (fun j : T => μ (j : ι)) with hν₀def
  have hloc : ∀ j : T, ν₀.restrict (U (j : ι)) = (μ (j : ι)).restrict (U (j : ι)) :=
    ofCover'_restrict (fun j => hUm _) (fun j k => hcompat _ _)
  have main : ∀ i, ν₀.restrict (U i) = (μ i).restrict (U i) := by
    intro i
    refine restrict_congr_of_cover (U := fun j : T => U (j : ι)) hTuniv ?_
    intro j
    have hsm : MeasurableSet (U (j : ι) ∩ U i) := (hUm _).inter (hUm i)
    have h1 := congrArg (fun ρ : Measure α => ρ.restrict (U (j : ι) ∩ U i)) (hloc j)
    simp only [restrict_restrict hsm,
      inter_eq_self_of_subset_left (inter_subset_left (s := U (j : ι)) (t := U i))] at h1
    exact h1.trans (hcompat _ i)
  exact ⟨ν₀, main, fun ν hν => Measure.ext_of_iUnion_eq_univ hTuniv fun j => (hν _).trans (main _).symm⟩

/-- **Gluing over the charts of a manifold.**  If to every point `x` of a second-countable
charted space `M` we assign a measure `μ x` on `M`, and these agree on the overlaps of the
chart domains, then there is exactly one measure on `M` restricting to `μ x` on each chart
domain.  Note that the measurable structure required is one on `M`; the model space `H` is
arbitrary and needs none.  (A measurable structure on the model — which for a manifold with
boundary means `EuclideanHalfSpace n`, supplied by `SteklovLean.ManifoldMeasurable` — becomes
necessary only at the next step, when the local measures are produced by pushing Lebesgue
measure forward through the charts.) -/
theorem existsUnique_of_chartAt {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    [ChartedSpace H M] [SecondCountableTopology M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : M → Measure M}
    (hcompat : ∀ x y, (μ x).restrict ((chartAt H x).source ∩ (chartAt H y).source)
      = (μ y).restrict ((chartAt H x).source ∩ (chartAt H y).source)) :
    ∃! ν : Measure M, ∀ x, ν.restrict (chartAt H x).source
      = (μ x).restrict (chartAt H x).source :=
  existsUnique_of_open_cover (fun x => (chartAt H x).open_source)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source H x⟩) hcompat

end Measure
end MeasureTheory

section AxiomCheck

/-- info: 'MeasurableSet.disjointed'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasurableSet.disjointed'
/-- info: 'MeasureTheory.Measure.ofCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover
/-- info: 'MeasureTheory.Measure.ofCover_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover_apply
/-- info: 'MeasureTheory.Measure.ofCover_congr_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover_congr_restrict
/-- info: 'MeasureTheory.Measure.restrict_congr_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.restrict_congr_of_cover
/-- info: 'MeasureTheory.Measure.ofCover_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover_restrict
/-- info: 'MeasureTheory.Measure.ofCover_apply_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover_apply_of_subset
/-- info: 'MeasureTheory.Measure.ofCover_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover_const
/-- info: 'MeasureTheory.Measure.eq_ofCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.eq_ofCover
/-- info: 'MeasureTheory.Measure.ofCover'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover'
/-- info: 'MeasureTheory.Measure.ofCover'_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover'_restrict
/-- info: 'MeasureTheory.Measure.ofCover'_apply_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.ofCover'_apply_of_subset
/-- info: 'MeasureTheory.Measure.existsUnique_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.existsUnique_of_cover
/-- info: 'MeasureTheory.Measure.existsUnique_of_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.existsUnique_of_open_cover
/-- info: 'MeasureTheory.Measure.existsUnique_of_chartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.Measure.existsUnique_of_chartAt
end AxiomCheck
