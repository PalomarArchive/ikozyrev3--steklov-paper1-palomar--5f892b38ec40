module

public import SteklovLean.LocalInverseNeighborhoodImage
public import SteklovLean.PhysicalBoundaryCapHausdorff

@[expose] public section

/-! # Neighborhoods at the actual pushout seam

Neighborhoods in both embedded pieces combine into a neighborhood of the
attached space. This uses its actual topology and canonical inclusions.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Topology
namespace SteklovLean.PhysicalCapSeamNeighborhood
open PhysicalBoundaryCapPushout PhysicalBoundaryCapHausdorff

/-- At an intersection point, relative neighborhoods in two embedded pieces
covering the target imply a neighborhood in the target itself. -/
theorem mem_nhds_of_two_embeddings
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Z} {g : Y → Z} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hcover : range f ∪ range g = univ) {x : X} {y : Y} (he : f x = g y)
    {S : Set Z} (hX : f ⁻¹' S ∈ 𝓝 x) (hY : g ⁻¹' S ∈ 𝓝 y) : S ∈ 𝓝 (f x) := by
  have hx : S ∈ 𝓝[range f] (f x) := by
    rw [← hf.map_nhds_eq x]
    exact hX
  have hy : S ∈ 𝓝[range g] (f x) := by
    rw [he,← hg.map_nhds_eq y]
    exact hY
  have h : S ∈ 𝓝[range f ∪ range g] (f x) := by
    rw [nhdsWithin_union]
    exact ⟨hx,hy⟩
  simpa only [hcover,nhdsWithin_univ] using h

/-- A retained inverse and its image-neighborhood property allow arbitrary
positive shrinking of old-side time and angular coordinates. -/
theorem old_rectangle_image_mem_nhds {X : Type*} [TopologicalSpace X]
    {C : ℝ × ℝ → X} {J : X → ℝ × ℝ} {S : Set (ℝ × ℝ)} {s r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hs : (0,s) ∈ S)
    (hside : S ⊆ Iic 0 ×ˢ univ)
    (hleft : ∀ q ∈ S, J (C q) = q)
    (himage : C '' S ∈ 𝓝 (C (0,s)))
    (hJ : ContinuousWithinAt J (C '' S) (C (0,s))) :
    C '' (Ioc (-r) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈ 𝓝 (C (0,s)) := by
  have hA : Ioo (-r) r ×ˢ Ioo (s-δ) (s+δ) ∈ 𝓝 ((0,s) : ℝ × ℝ) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith,hr⟩,⟨by linarith,by linarith⟩⟩
  apply Filter.mem_of_superset
    (LocalInverseNeighborhoodImage.image_inter_mem_nhds hs hleft himage hJ
      (mem_nhdsWithin_of_mem_nhds hA))
  apply image_mono
  intro q hq
  exact ⟨⟨hq.2.1.1,(hside hq.1).1⟩,hq.2.2⟩

universe u
variable {B M C : Type u} [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace C]

/-- Exact local criterion for the genuine cap pushout at an identified seam
point. Closedness hypotheses are those already proved for physical caps. -/
theorem mem_nhds_attached (i : C(B,M)) (j : C(B,C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (b : B)
    {S : Set (attached i j)}
    (ho : oldInclusion i j ⁻¹' S ∈ 𝓝 (i b))
    (hc : capInclusion i j ⁻¹' S ∈ 𝓝 (j b)) :
    S ∈ 𝓝 (oldInclusion i j (i b)) :=
  mem_nhds_of_two_embeddings
    (oldInclusion_closedEmbedding i j hj).isEmbedding
    (capInclusion_closedEmbedding i j hi).isEmbedding
    (attached_cover i j) (boundary_identified i j b) ho hc

/-- Images of actual neighborhoods on both sides give an attached neighborhood;
no saturation or global openness of the individual images is assumed. -/
theorem image_union_mem_nhds (i : C(B,M)) (j : C(B,C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (b : B)
    {U : Set M} {V : Set C} (hU : U ∈ 𝓝 (i b)) (hV : V ∈ 𝓝 (j b)) :
    oldInclusion i j '' U ∪ capInclusion i j '' V ∈ 𝓝 (oldInclusion i j (i b)) := by
  apply mem_nhds_attached i j hi hj b
  · exact Filter.mem_of_superset hU (fun x hx => Or.inl ⟨x,hx,rfl⟩)
  · exact Filter.mem_of_superset hV (fun x hx => Or.inr ⟨x,hx,rfl⟩)

/-- A candidate seam chart image covers a genuine neighborhood once its two
branch images contain the known neighborhoods of the original and cap pieces. -/
theorem chart_image_mem_nhds {P : Type*} (i : C(B,M)) (j : C(B,C))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (b : B)
    (Φ : P → attached i j) (A : Set P) {U : Set M} {V : Set C}
    (hU : U ∈ 𝓝 (i b)) (hV : V ∈ 𝓝 (j b))
    (ho : oldInclusion i j '' U ⊆ Φ '' A)
    (hc : capInclusion i j '' V ⊆ Φ '' A) :
    Φ '' A ∈ 𝓝 (oldInclusion i j (i b)) :=
  Filter.mem_of_superset (image_union_mem_nhds i j hi hj b hU hV) (union_subset ho hc)
end SteklovLean.PhysicalCapSeamNeighborhood

/-- info: 'SteklovLean.PhysicalCapSeamNeighborhood.chart_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamNeighborhood.chart_image_mem_nhds

/-- info: 'SteklovLean.PhysicalCapSeamNeighborhood.old_rectangle_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamNeighborhood.old_rectangle_image_mem_nhds
