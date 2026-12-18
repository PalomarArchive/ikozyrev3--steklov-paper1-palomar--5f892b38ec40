module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

@[expose] public section

/-!
# Gluing finitely many compatible measures on measurable pieces

A disjoint refinement gives a concrete measure, its exact restrictions,
uniqueness on the covered set and finiteness from the local restrictions.
This general measure construction will be applied to actual physical charts.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace SteklovLean.FiniteMeasureGluing

variable {A : Type*} [MeasurableSpace A] {r : ℕ}
  (U : Fin r → Set A) (μ : Fin r → Measure A)

/-- Sum the actual local measures on a disjoint refinement of the cover. -/
def glue : Measure A := Measure.sum fun i ↦ (μ i).restrict (disjointed U i)

/-- The glued measure is supported on the covered set. -/
theorem restrict_union (hU : ∀ i, MeasurableSet (U i)) :
    (glue U μ).restrict (⋃ i, U i) = glue U μ := by
  rw [glue, Measure.restrict_sum_of_countable]
  congr 1
  funext i
  rw [Measure.restrict_comm (MeasurableSet.iUnion hU),
    Measure.restrict_restrict_of_subset ((disjointed_subset U i).trans (subset_iUnion U i))]

/-- Pairwise agreement yields exactly the given local restriction in
every member of the original cover, including all overlap portions. -/
theorem restrict_glue (hU : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) (i : Fin r) :
    (glue U μ).restrict (U i) = (μ i).restrict (U i) := by
  have hD (j : Fin r) : MeasurableSet (disjointed U j) := by
    rw [disjointed_eq_inter_compl]
    exact (hU j).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hU k).compl)
  have H (j : Fin r) : ((μ j).restrict (disjointed U j)).restrict (U i) =
      ((μ i).restrict (U i)).restrict (disjointed U j) := by
    calc
      _ = (μ j).restrict (U i ∩ disjointed U j) := Measure.restrict_restrict (hU i)
      _ = (μ i).restrict (U i ∩ disjointed U j) :=
        Measure.restrict_congr_mono
          (show U i ∩ disjointed U j ⊆ U j ∩ U i from
            fun _ ht ↦ ⟨disjointed_subset U j ht.2, ht.1⟩) (hcompat j i)
      _ = _ := by rw [Measure.restrict_restrict (hD j), inter_comm]
  rw [glue, Measure.restrict_sum_of_countable]
  calc
    _ = Measure.sum (fun j ↦ ((μ i).restrict (U i)).restrict (disjointed U j)) :=
      congrArg Measure.sum (funext H)
    _ = ((μ i).restrict (U i)).restrict (⋃ j, disjointed U j) :=
      (Measure.restrict_iUnion (disjoint_disjointed U) hD).symm
    _ = (μ i).restrict (U i) := by
      rw [iUnion_disjointed, Measure.restrict_comm (MeasurableSet.iUnion hU),
        Measure.restrict_restrict_of_subset (subset_iUnion U i)]

/-- Finitely many finite local restrictions give a finite glued measure. -/
theorem isFiniteMeasure_glue (hμ : ∀ i, IsFiniteMeasure ((μ i).restrict (U i))) :
    IsFiniteMeasure (glue U μ) := by
  have (i : Fin r) : IsFiniteMeasure ((μ i).restrict (U i)) := hμ i
  have (i : Fin r) : IsFiniteMeasure ((μ i).restrict (disjointed U i)) :=
    isFiniteMeasure_of_le ((μ i).restrict (U i)) (Measure.restrict_mono (disjointed_subset U i) le_rfl)
  unfold glue
  infer_instance

/-- Support and the prescribed local restrictions determine the measure
uniquely; the order of the disjoint refinement has no mathematical effect. -/
theorem unique (hU : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (ν : Measure A) (hνU : ν.restrict (⋃ i, U i) = ν)
    (hν : ∀ i, ν.restrict (U i) = (μ i).restrict (U i)) : ν = glue U μ := by
  have H : ν.restrict (⋃ i, U i) = (glue U μ).restrict (⋃ i, U i) :=
    Measure.restrict_iUnion_congr.mpr (fun i ↦ (hν i).trans (restrict_glue U μ hU hcompat i).symm)
  rwa [hνU, restrict_union U μ hU] at H

end SteklovLean.FiniteMeasureGluing

section AxiomCheck

/-- info: 'SteklovLean.FiniteMeasureGluing.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureGluing.glue

/-- info: 'SteklovLean.FiniteMeasureGluing.restrict_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureGluing.restrict_union

/-- info: 'SteklovLean.FiniteMeasureGluing.restrict_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureGluing.restrict_glue

/-- info: 'SteklovLean.FiniteMeasureGluing.isFiniteMeasure_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureGluing.isFiniteMeasure_glue

/-- info: 'SteklovLean.FiniteMeasureGluing.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteMeasureGluing.unique

end AxiomCheck
