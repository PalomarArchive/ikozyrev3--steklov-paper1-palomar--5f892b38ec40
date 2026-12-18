module

public import SteklovLean.PhysicalBoundaryCapPushout
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# One topological attachment for finitely many physical boundary circles

The cap piece is a genuine finite disjoint union of closed Cartesian disks.
Its rim is the matching disjoint union of Euclidean circles. A supplied
homeomorphism from the selected physical boundary to this rim specifies the
seam map; the resulting carrier is the actual topological pushout. Deriving
that homeomorphism and proving a smooth global manifold/metric remain open.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Manifold
open Topology

namespace SteklovLean.FinitePhysicalBoundaryCaps

open PhysicalBoundaryCapPushout

variable {L : ℕ} (R : Fin L → ℝ)

abbrev CapFamily := Σ l : Fin L, ClosedCap (R l)
abbrev RimFamily := Σ l : Fin L, CapRim (R l)

/-- The genuine finite family of compact cap disks is compact, including
the empty-family case. -/
theorem capFamily_compact : CompactSpace (CapFamily R) := by
  haveI (l : Fin L) : CompactSpace (ClosedCap (R l)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : WithLp 2 (ℝ × ℝ)) (R l))
  infer_instance

/-- The matching finite family of attachment circles is compact. -/
theorem rimFamily_compact : CompactSpace (RimFamily R) := by
  haveI (l : Fin L) : CompactSpace (CapRim (R l)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : WithLp 2 (ℝ × ℝ)) (R l))
  infer_instance

/-- Each rim point enters the corresponding closed cap disk. -/
def rimFamilyToCaps : C(RimFamily R, CapFamily R) where
  toFun p := ⟨p.1, rimToCap (R p.1) p.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro l
    exact continuous_sigmaMk.comp (rimToCap (R l)).continuous

theorem rimFamilyToCaps_injective :
    Function.Injective (rimFamilyToCaps R) := by
  intro p q hp
  rcases p with ⟨l, p⟩
  rcases q with ⟨m, q⟩
  have hl : l = m := congrArg Sigma.fst hp
  subst m
  have hq : p.1 = q.1 :=
    congrArg (fun x : CapFamily R => x.2.1) hp
  exact congrArg (Sigma.mk l) (Subtype.ext hq)

theorem rimFamilyToCaps_closedEmbedding :
    IsClosedEmbedding (rimFamilyToCaps R) := by
  letI : CompactSpace (RimFamily R) := rimFamily_compact R
  exact (rimFamilyToCaps R).continuous.isClosedEmbedding
    (rimFamilyToCaps_injective R)

/-- A boundary parametrization of every component yields one continuous
seam map into the finite disjoint union of actual cap disks. -/
def boundaryToCaps {B : Type} [TopologicalSpace B]
    (e : B ≃ₜ RimFamily R) : C(B, CapFamily R) :=
  (rimFamilyToCaps R).comp ⟨e, e.continuous⟩

theorem boundaryToCaps_closedEmbedding {B : Type} [TopologicalSpace B]
    (e : B ≃ₜ RimFamily R) : IsClosedEmbedding (boundaryToCaps R e) := by
  exact (rimFamilyToCaps_closedEmbedding R).comp e.isClosedEmbedding

theorem boundaryToCaps_injective {B : Type} [TopologicalSpace B]
    (e : B ≃ₜ RimFamily R) : Function.Injective (boundaryToCaps R e) := by
  intro p q h
  exact e.injective ((rimFamilyToCaps_injective R) h)

/-- A homeomorphism to the finite rim family also makes the selected
physical boundary compact. -/
theorem physicalBoundaryInclusion_closedEmbedding {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    IsClosedEmbedding (physicalBoundaryInclusion B) := by
  letI : CompactSpace (RimFamily R) := rimFamily_compact R
  letI : CompactSpace B := e.symm.compactSpace
  apply (physicalBoundaryInclusion B).continuous.isClosedEmbedding
  intro p q hp
  exact Subtype.ext (Subtype.ext hp)

theorem physicalBoundaryInclusion_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) :
    Function.Injective (physicalBoundaryInclusion B) := by
  intro p q hp
  exact Subtype.ext (Subtype.ext hp)

/-- Topological carrier after attaching all indicated physical boundary
circles at once. The homeomorphism input is not constructed here. -/
def attachFinitePhysicalCaps {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) : TopCat :=
  attached (physicalBoundaryInclusion B) (boundaryToCaps R e)

/-- The two canonical inclusions identify every parametrized point of the
actual physical boundary, for any finite number of components. -/
theorem attachFinitePhysicalCaps_seam {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) (b : B) :
    oldInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)
        (b.1.1) =
      capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)
        (rimFamilyToCaps R (e b)) := by
  exact boundary_identified (physicalBoundaryInclusion B) (boundaryToCaps R e) b

/-- The actual old surface is embedded at the level of points: no two of
its points collapse under the finite cap attachment. -/
theorem attachFinitePhysicalCaps_old_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    Function.Injective
      (oldInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)) := by
  exact oldInclusion_injective _ _ (boundaryToCaps_injective R e)

/-- Distinct points of the finite cap family remain distinct after attachment. -/
theorem attachFinitePhysicalCaps_cap_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    Function.Injective
      (capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)) := by
  exact capInclusion_injective _ _ (physicalBoundaryInclusion_injective B)

/-- The original surface retains its full topology as a closed subspace
of the finite cap attachment. -/
theorem attachFinitePhysicalCaps_old_closedEmbedding {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    IsClosedEmbedding
      (oldInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)) := by
  exact oldInclusion_closedEmbedding _ _ (boundaryToCaps_closedEmbedding R e)

/-- For a Hausdorff original surface, the complete finite cap family also
retains its topology as a closed subspace of the attachment. -/
theorem attachFinitePhysicalCaps_cap_closedEmbedding {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    IsClosedEmbedding
      (capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)) := by
  exact capInclusion_closedEmbedding _ _ (physicalBoundaryInclusion_closedEmbedding R B e)

/-- The old surface and finite cap family meet at exactly the selected
physical boundary, with its supplied rim parametrization. -/
theorem attachFinitePhysicalCaps_old_eq_cap_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R)
    (m : M) (c : CapFamily R) :
    oldInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e) m =
      capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e) c ↔
      ∃ b : B, b.1.1 = m ∧ rimFamilyToCaps R (e b) = c := by
  exact old_eq_cap_iff _ _ (physicalBoundaryInclusion_injective B) m c

/-- The entire attached finite cap family has compact image in the glued
topological carrier. This is the topological compact-support fact needed
before comparing curvature integrals outside the caps. -/
theorem attached_capImage_compact {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (e : B ≃ₜ RimFamily R) :
    IsCompact (Set.range
      (capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e))) := by
  letI : CompactSpace (CapFamily R) := capFamily_compact R
  exact isCompact_range
    (capInclusion (physicalBoundaryInclusion B) (boundaryToCaps R e)).continuous

end SteklovLean.FinitePhysicalBoundaryCaps

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_closedEmbedding

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_cap_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_cap_closedEmbedding

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_injective

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_cap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_cap_injective

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_eq_cap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_old_eq_cap_iff

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.rimFamilyToCaps_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.rimFamilyToCaps_closedEmbedding

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.boundaryToCaps_closedEmbedding

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.physicalBoundaryInclusion_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.physicalBoundaryInclusion_closedEmbedding

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.capFamily_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.capFamily_compact

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attachFinitePhysicalCaps_seam

/-- info: 'SteklovLean.FinitePhysicalBoundaryCaps.attached_capImage_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePhysicalBoundaryCaps.attached_capImage_compact
