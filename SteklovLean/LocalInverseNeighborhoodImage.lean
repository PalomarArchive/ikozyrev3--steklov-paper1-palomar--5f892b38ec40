module

public import Mathlib.Topology.ContinuousOn

@[expose] public section

/-! A local inverse and neighborhood coverage let one shrink the parameter
domain while preserving a neighborhood in the image. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace SteklovLean.LocalInverseNeighborhoodImage
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any relative parameter neighborhood still maps onto a neighborhood,
provided the full local image does and the inverse is continuous there. -/
theorem image_inter_mem_nhds {F : X → Y} {G : Y → X} {S A : Set X} {x : X}
    (hx : x ∈ S) (hleft : ∀ p ∈ S, G (F p) = p)
    (himage : F '' S ∈ 𝓝 (F x))
    (hG : ContinuousWithinAt G (F '' S) (F x)) (hA : A ∈ 𝓝[S] x) :
    F '' (S ∩ A) ∈ 𝓝 (F x) := by
  have hmap : MapsTo G (F '' S) S := by
    rintro y ⟨p,hp,rfl⟩
    rwa [hleft p hp]
  have ht := hG.tendsto_nhdsWithin hmap
  rw [hleft x hx,nhdsWithin_eq_nhds.mpr himage] at ht
  apply Filter.mem_of_superset (Filter.inter_mem himage (ht hA))
  rintro y ⟨⟨p,hp,rfl⟩,ha⟩
  refine ⟨p,⟨hp,?_⟩,rfl⟩
  simpa only [mem_preimage,hleft p hp] using ha

end SteklovLean.LocalInverseNeighborhoodImage

/-- info: 'SteklovLean.LocalInverseNeighborhoodImage.image_inter_mem_nhds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalInverseNeighborhoodImage.image_inter_mem_nhds
