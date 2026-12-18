module

public import SteklovLean.FlatCapDiskTopology
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Topological attachment of a compact cap

The carrier is the actual topological pushout of the original piece and a
compact disk along a supplied boundary parametrization. The pushout has
canonical continuous inclusions, identifies the prescribed seam, and
has the universal property for compatible continuous data. Constructing the
physical boundary parametrization, its smooth atlas and a global metric are
separate obligations; a generic pushout alone is not a smooth surface.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.Types
open Topology
open scoped Manifold

noncomputable section
set_option autoImplicit false
namespace SteklovLean.PhysicalBoundaryCapPushout

universe u
variable {B M C : Type u} [TopologicalSpace B] [TopologicalSpace M]
  [TopologicalSpace C]

/-- The actual topological pushout of the old and cap pieces along a common
boundary parameter space. -/
def attached (i : C(B, M)) (j : C(B, C)) : TopCat.{u} :=
  pushout (TopCat.ofHom i) (TopCat.ofHom j)

/-- Canonical continuous inclusion of the original piece. -/
def oldInclusion (i : C(B, M)) (j : C(B, C)) :
    C(M, attached i j) :=
  (pushout.inl (TopCat.ofHom i) (TopCat.ofHom j)).hom

/-- Canonical continuous inclusion of the cap piece. -/
def capInclusion (i : C(B, M)) (j : C(B, C)) :
    C(C, attached i j) :=
  (pushout.inr (TopCat.ofHom i) (TopCat.ofHom j)).hom

/-- The two continuous inclusions identify every prescribed seam point. -/
theorem boundary_identified (i : C(B, M)) (j : C(B, C)) (b : B) :
    oldInclusion i j (i b) = capInclusion i j (j b) := by
  have h : TopCat.ofHom i ≫ pushout.inl (TopCat.ofHom i) (TopCat.ofHom j) =
      TopCat.ofHom j ≫ pushout.inr (TopCat.ofHom i) (TopCat.ofHom j) :=
    pushout.condition
  exact ConcreteCategory.congr_hom h b

/-- The cap does not identify distinct cap points when the old-side seam
map is injective. This is the underlying-set property of the genuine pushout. -/
theorem capInclusion_injective (i : C(B, M)) (j : C(B, C))
    (hi : Function.Injective i) : Function.Injective (capInclusion i j) := by
  let f := TopCat.ofHom i
  let g := TopCat.ofHom j
  have hc := isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g
  exact pushoutCocone_inr_injective_of_isColimit hc hi

/-- The original piece does not self-identify when the cap-side seam map
is injective. -/
theorem oldInclusion_injective (i : C(B, M)) (j : C(B, C))
    (hj : Function.Injective j) : Function.Injective (oldInclusion i j) := by
  let f := TopCat.ofHom i
  let g := TopCat.ofHom j
  have hc := isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g
  exact pushoutCocone_inr_injective_of_isColimit
    (PushoutCocone.flipIsColimit hc) hj

/-- With an injective old-side seam map, the two pieces meet precisely at
the prescribed seam. No other points are identified by the pushout. -/
theorem old_eq_cap_iff (i : C(B, M)) (j : C(B, C))
    (hi : Function.Injective i) (m : M) (c : C) :
    oldInclusion i j m = capInclusion i j c ↔
      ∃ b : B, i b = m ∧ j b = c := by
  let f := TopCat.ofHom i
  let g := TopCat.ofHom j
  have hc := isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g
  exact pushoutCocone_inl_eq_inr_iff_of_isColimit hc hi m c

/-- If the old-side seam is a closed embedding, so is the canonical cap
inclusion in the genuine topological pushout. -/
theorem capInclusion_closedEmbedding (i : C(B, M)) (j : C(B, C))
    (hi : IsClosedEmbedding i) :
    IsClosedEmbedding (capInclusion i j) := by
  have hclosed : IsClosedMap (capInclusion i j) := by
    intro F hF
    have hleft : IsClosed ((oldInclusion i j) ⁻¹' ((capInclusion i j) '' F)) := by
      have heq : (oldInclusion i j) ⁻¹' ((capInclusion i j) '' F) =
          i '' (j ⁻¹' F) := by
        ext m
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨c, hc, hcm⟩
          obtain ⟨b, hib, hjb⟩ := (old_eq_cap_iff i j hi.injective m c).mp hcm.symm
          exact ⟨b, hjb ▸ hc, hib⟩
        · rintro ⟨b, hb, hib⟩
          refine ⟨j b, hb, ?_⟩
          rw [← hib]
          exact (boundary_identified i j b).symm
      rw [heq]
      exact hi.isClosedMap _ (hF.preimage j.continuous)
    have hright : IsClosed ((capInclusion i j) ⁻¹' ((capInclusion i j) '' F)) := by
      have heq : (capInclusion i j) ⁻¹' ((capInclusion i j) '' F) = F := by
        ext c
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨c', hc', h⟩
          exact (capInclusion_injective i j hi.injective h) ▸ hc'
        · intro hc
          exact ⟨c, hc, rfl⟩
      rw [heq]
      exact hF
    let f := TopCat.ofHom i
    let g := TopCat.ofHom j
    apply (TopCat.isClosed_iff_of_isColimit
      (PushoutCocone.mk (pushout.inl f g) (pushout.inr f g) (pushout.condition))
      (pushoutIsPushout f g) _).2
    intro k
    rcases k with (_ | _ | _)
    · change IsClosed (i ⁻¹' ((oldInclusion i j) ⁻¹' ((capInclusion i j) '' F)))
      exact hleft.preimage i.continuous
    · exact hleft
    · exact hright
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (capInclusion i j).continuous (capInclusion_injective i j hi.injective) hclosed
/-- Symmetric exact-overlap criterion when the cap-side seam is injective. -/
theorem cap_eq_old_iff (i : C(B, M)) (j : C(B, C))
    (hj : Function.Injective j) (c : C) (m : M) :
    capInclusion i j c = oldInclusion i j m ↔
      ∃ b : B, j b = c ∧ i b = m := by
  let f := TopCat.ofHom i
  let g := TopCat.ofHom j
  have hc := isColimitOfHasPushoutOfPreservesColimit (forget TopCat) f g
  exact pushoutCocone_inl_eq_inr_iff_of_isColimit
    (PushoutCocone.flipIsColimit hc) hj c m
/-- If the cap-side seam is a closed embedding, so is the canonical
inclusion of the original surface. -/
theorem oldInclusion_closedEmbedding (i : C(B, M)) (j : C(B, C))
    (hj : IsClosedEmbedding j) :
    IsClosedEmbedding (oldInclusion i j) := by
  have hclosed : IsClosedMap (oldInclusion i j) := by
    intro F hF
    have hleft : IsClosed ((oldInclusion i j) ⁻¹' ((oldInclusion i j) '' F)) := by
      have heq : (oldInclusion i j) ⁻¹' ((oldInclusion i j) '' F) = F := by
        ext m
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨m', hm', h⟩
          exact (oldInclusion_injective i j hj.injective h) ▸ hm'
        · intro hm
          exact ⟨m, hm, rfl⟩
      rw [heq]
      exact hF
    have hright : IsClosed ((capInclusion i j) ⁻¹' ((oldInclusion i j) '' F)) := by
      have heq : (capInclusion i j) ⁻¹' ((oldInclusion i j) '' F) =
          j '' (i ⁻¹' F) := by
        ext c
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨m, hm, hcm⟩
          obtain ⟨b, hjb, hib⟩ := (cap_eq_old_iff i j hj.injective c m).mp hcm.symm
          exact ⟨b, hib ▸ hm, hjb⟩
        · rintro ⟨b, hb, hjb⟩
          refine ⟨i b, hb, ?_⟩
          rw [← hjb]
          exact boundary_identified i j b
      rw [heq]
      exact hj.isClosedMap _ (hF.preimage i.continuous)
    let f := TopCat.ofHom i
    let g := TopCat.ofHom j
    apply (TopCat.isClosed_iff_of_isColimit
      (PushoutCocone.mk (pushout.inl f g) (pushout.inr f g) (pushout.condition))
      (pushoutIsPushout f g) _).2
    intro k
    rcases k with (_ | _ | _)
    · change IsClosed (i ⁻¹' ((oldInclusion i j) ⁻¹' ((oldInclusion i j) '' F)))
      exact hleft.preimage i.continuous
    · exact hleft
    · exact hright
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (oldInclusion i j).continuous (oldInclusion_injective i j hj.injective) hclosed

/-- Compatible continuous data on both pieces descend to the attached space. -/
def descend {T : Type u} [TopologicalSpace T]
    (i : C(B, M)) (j : C(B, C)) (f : C(M, T)) (g : C(C, T))
    (h : ∀ b, f (i b) = g (j b)) : C(attached i j, T) :=
  (pushout.desc (TopCat.ofHom f) (TopCat.ofHom g) (by
    ext b
    exact h b)).hom

theorem descend_old {T : Type u} [TopologicalSpace T]
    (i : C(B, M)) (j : C(B, C)) (f : C(M, T)) (g : C(C, T))
    (h : ∀ b, f (i b) = g (j b)) (x : M) :
    descend i j f g h (oldInclusion i j x) = f x := by
  exact ConcreteCategory.congr_hom
    (pushout.inl_desc (f := TopCat.ofHom i) (g := TopCat.ofHom j) (TopCat.ofHom f) (TopCat.ofHom g)
      (by ext b; exact h b)) x

theorem descend_cap {T : Type u} [TopologicalSpace T]
    (i : C(B, M)) (j : C(B, C)) (f : C(M, T)) (g : C(C, T))
    (h : ∀ b, f (i b) = g (j b)) (x : C) :
    descend i j f g h (capInclusion i j x) = g x := by
  exact ConcreteCategory.congr_hom
    (pushout.inr_desc (f := TopCat.ofHom i) (g := TopCat.ofHom j) (TopCat.ofHom f) (TopCat.ofHom g)
      (by ext b; exact h b)) x

/-- The actual compact Cartesian cap and its attachment circle. -/
abbrev ClosedCap (R : ℝ) := Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R
abbrev CapRim (R : ℝ) := Metric.sphere (0 : WithLp 2 (ℝ × ℝ)) R

/-- Continuous inclusion of the geometric outer circle into the closed disk. -/
def rimToCap (R : ℝ) : C(CapRim R, ClosedCap R) where
  toFun p := ⟨p.1, by
    exact (Metric.mem_closedBall.mpr (le_of_eq p.property))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- A specified circle parametrization gives the exact cap-side seam map. -/
def boundaryToCap {B : Type} [TopologicalSpace B]
    (R : ℝ) (e : B ≃ₜ CapRim R) : C(B, ClosedCap R) :=
  (rimToCap R).comp ⟨e, e.continuous⟩

/-- A cap attached to one chosen boundary circle by its genuine continuous
parametrization, using the topological pushout rather than a formal carrier. -/
def attachedClosedCap {B M : Type} [TopologicalSpace B] [TopologicalSpace M]
    (i : C(B, M)) (R : ℝ) (e : B ≃ₜ CapRim R) : TopCat :=
  attached i (boundaryToCap R e)

theorem attachedClosedCap_seam {B M : Type}
    [TopologicalSpace B] [TopologicalSpace M]
    (i : C(B, M)) (R : ℝ) (e : B ≃ₜ CapRim R) (b : B) :
    oldInclusion i (boundaryToCap R e) (i b) =
      capInclusion i (boundaryToCap R e)
        (rimToCap R (e b)) := by
  exact boundary_identified i (boundaryToCap R e) b

/-- Include a selected part of the *physical* boundary of a two-dimensional
manifold with boundary into the original carrier. -/
def physicalBoundaryInclusion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) : C(B, M) where
  toFun b := b.1.1
  continuous_toFun := continuous_subtype_val.comp continuous_subtype_val

/-- Attach one true compact Cartesian cap to a selected physical boundary
circle, once its boundary parametrization has been constructed. -/
def attachPhysicalBoundaryCircle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (R : ℝ)
    (e : B ≃ₜ CapRim R) : TopCat :=
  attachedClosedCap (physicalBoundaryInclusion B) R e

theorem attachPhysicalBoundaryCircle_seam {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (B : Set ((𝓡∂ 2).boundary M)) (R : ℝ)
    (e : B ≃ₜ CapRim R) (b : B) :
    oldInclusion (physicalBoundaryInclusion B) (boundaryToCap R e)
        (b.1.1) =
      capInclusion (physicalBoundaryInclusion B) (boundaryToCap R e)
        (rimToCap R (e b)) := by
  exact attachedClosedCap_seam (physicalBoundaryInclusion B) R e b

end SteklovLean.PhysicalBoundaryCapPushout

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.capInclusion_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.capInclusion_closedEmbedding

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.oldInclusion_closedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.oldInclusion_closedEmbedding

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.capInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.capInclusion_injective

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.oldInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.oldInclusion_injective

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.old_eq_cap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.old_eq_cap_iff

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.boundary_identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.boundary_identified

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.descend_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.descend_old

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.attachedClosedCap_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.attachedClosedCap_seam

/-- info: 'SteklovLean.PhysicalBoundaryCapPushout.attachPhysicalBoundaryCircle_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryCapPushout.attachPhysicalBoundaryCircle_seam
