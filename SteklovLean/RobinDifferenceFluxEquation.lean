module

public import SteklovLean.BoundaryLineDifference

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SteklovLean.RobinDifferenceFluxEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
local notation "ν" => volume.restrict upperHalfPlane

/-- Move a backward difference onto both the bulk flux and the boundary
mass/load. All three integrals are integrable for L2 data. The resulting
positive-sign balance is the one used by the Robin mass estimate. -/
theorem transfer (A L : Fin 2 → CoordinatePlane → ℝ) (m r w : ℝ → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hL : ∀ i, MemLp (L i) 2 ν)
    (hm : MemLp m 2 volume) (hr : MemLp r 2 volume) (hw : MemLp w 2 volume) (a : ℝ)
    (he : (∫ x in upperHalfPlane,
        ∑ i : Fin 2, A i x * HalfSpaceDirichletDifference.difference (L i) (-a) x) +
        (∫ t, m t * BoundaryLineDifference.difference w (-a) t) =
          ∫ t, r t * BoundaryLineDifference.difference w (-a) t) :
    Integrable (fun x ↦ ∑ i : Fin 2,
      HalfSpaceDirichletDifference.difference (A i) a x * L i x) ν ∧
    Integrable (fun t ↦ BoundaryLineDifference.difference m a t * w t) volume ∧
    Integrable (fun t ↦ BoundaryLineDifference.difference r a t * w t) volume ∧
    (∫ x in upperHalfPlane,
      ∑ i : Fin 2, HalfSpaceDirichletDifference.difference (A i) a x * L i x) +
      (∫ t, BoundaryLineDifference.difference m a t * w t) =
        ∫ t, BoundaryLineDifference.difference r a t * w t := by
  have hp (i : Fin 2) := HalfSpaceDifferenceIntegration.integration_by_parts (hA i) (hL i) a
  have hmass := BoundaryLineDifference.integration_by_parts hm hw a
  have hload := BoundaryLineDifference.integration_by_parts hr hw a
  have hint : Integrable (fun x ↦ ∑ i : Fin 2,
      HalfSpaceDirichletDifference.difference (A i) a x * L i x) ν := by
    have h : Integrable (fun x ↦
        HalfSpaceDirichletDifference.difference (A 0) a x * L 0 x +
        HalfSpaceDirichletDifference.difference (A 1) a x * L 1 x) ν := (hp 0).1.add (hp 1).1
    simpa only [Fin.sum_univ_two] using h
  have hbulk : (∫ x in upperHalfPlane,
      ∑ i : Fin 2, HalfSpaceDirichletDifference.difference (A i) a x * L i x) =
      -(∫ x in upperHalfPlane,
        ∑ i : Fin 2, A i x * HalfSpaceDirichletDifference.difference (L i) (-a) x) := by
    simp only [Fin.sum_univ_two]
    rw [integral_add (hp 0).1 (hp 1).1,
      integral_add (hp 0).2.1 (hp 1).2.1, (hp 0).2.2, (hp 1).2.2]
    ring
  refine ⟨hint, hmass.1, hload.1, ?_⟩
  rw [hbulk, hmass.2.2, hload.2.2]
  linarith only [he]

end SteklovLean.RobinDifferenceFluxEquation

/-- info: 'SteklovLean.RobinDifferenceFluxEquation.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinDifferenceFluxEquation.transfer
