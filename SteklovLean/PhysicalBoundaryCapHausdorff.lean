module

public import SteklovLean.FinitePhysicalBoundaryCaps
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

/-!
# Hausdorff topology of finite physical-boundary cap attachments

A TopCat pushout along two closed embeddings has two canonical closed
subspaces covering the whole carrier. The union of their closed diagonals
is the diagonal of the pushout, so the glued carrier is Hausdorff when both
original pieces are. The finite-cap specialization still takes the physical
boundary-to-rim homeomorphism as an input; it does not build the smooth atlas.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.Types
open Topology Set
open scoped Manifold

namespace SteklovLean.PhysicalBoundaryCapHausdorff

open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps

universe u v w

/-- A space covered by two closed embedded Hausdorff subspaces is Hausdorff.
The proof identifies its diagonal with the union of the images of the two
source diagonals. -/
theorem t2Space_of_two_closedEmbedding_cover
    {X : Type u} {Y : Type v} {P : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    [T2Space X] [T2Space Y]
    (f : X → P) (g : Y → P)
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g)
    (hcover : Set.range f ∪ Set.range g = Set.univ) : T2Space P := by
  apply t2_iff_isClosed_diagonal.mpr
  have heq : diagonal P =
      (Prod.map f f) '' diagonal X ∪ (Prod.map g g) '' diagonal Y := by
    ext ⟨p, q⟩
    constructor
    · intro hp
      have hpq : p = q := hp
      subst q
      have hpcover : p ∈ Set.range f ∪ Set.range g := by
        rw [hcover]
        trivial
      rcases hpcover with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · left
        exact ⟨(x, x), rfl, rfl⟩
      · right
        exact ⟨(y, y), rfl, rfl⟩
    · rintro (⟨⟨x, y⟩, hxy, h⟩ | ⟨⟨x, y⟩, hxy, h⟩)
      · change x = y at hxy
        subst y
        cases h
        rfl
      · change x = y at hxy
        subst y
        cases h
        rfl
  rw [heq]
  exact ((hf.prodMap hf).isClosedMap _ isClosed_diagonal).union
    ((hg.prodMap hg).isClosedMap _ isClosed_diagonal)

/-- The two canonical pieces jointly cover the genuine TopCat pushout. -/
theorem attached_cover {B M C : Type u}
    [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]
    (i : C(B, M)) (j : C(B, C)) :
    Set.range (oldInclusion i j) ∪ Set.range (capInclusion i j) = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  let f := TopCat.ofHom i
  let g := TopCat.ofHom j
  have hc := isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g
  obtain ⟨k, x, hx⟩ := jointly_surjective_of_isColimit hc p
  rcases k with (_ | _ | _)
  · left
    change oldInclusion i j (i x) = p at hx
    exact ⟨i x, hx⟩
  · left
    change oldInclusion i j x = p at hx
    exact ⟨x, hx⟩
  · right
    change capInclusion i j x = p at hx
    exact ⟨x, hx⟩

/-- The topological pushout along closed embeddings is Hausdorff. -/
theorem attached_t2Space {B M C : Type u}
    [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]
    [T2Space M] [T2Space C]
    (i : C(B, M)) (j : C(B, C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) :
    T2Space (attached i j) := by
  exact t2Space_of_two_closedEmbedding_cover
    (oldInclusion i j) (capInclusion i j)
    (oldInclusion_closedEmbedding i j hj)
    (capInclusion_closedEmbedding i j hi)
    (attached_cover i j)

/-- The actual finite physical-cap pushout is Hausdorff, conditional only
on a supplied parametrization of the selected physical boundary by the
finite family of geometric rim circles. -/
theorem attachFinitePhysicalCaps_t2Space {L : ℕ} (R : Fin L → ℝ)
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    T2Space (attachFinitePhysicalCaps R B e) := by
  exact attached_t2Space
    (physicalBoundaryInclusion B) (boundaryToCaps R e)
    (physicalBoundaryInclusion_closedEmbedding R B e)
    (boundaryToCaps_closedEmbedding R e)

end SteklovLean.PhysicalBoundaryCapHausdorff

/-- info: 'SteklovLean.PhysicalBoundaryCapHausdorff.t2Space_of_two_closedEmbedding_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapHausdorff.t2Space_of_two_closedEmbedding_cover

/-- info: 'SteklovLean.PhysicalBoundaryCapHausdorff.attached_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapHausdorff.attached_cover

/-- info: 'SteklovLean.PhysicalBoundaryCapHausdorff.attached_t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapHausdorff.attached_t2Space

/-- info: 'SteklovLean.PhysicalBoundaryCapHausdorff.attachFinitePhysicalCaps_t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapHausdorff.attachFinitePhysicalCaps_t2Space
