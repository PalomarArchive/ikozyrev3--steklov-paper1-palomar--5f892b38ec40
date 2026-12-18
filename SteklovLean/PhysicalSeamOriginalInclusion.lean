module

public import SteklovLean.PhysicalCapSeamInjectivity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! Smoothness of the actual original inclusion at the glued boundary. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Topology
namespace SteklovLean.PhysicalSeamOriginalInclusion
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → q.val.1 ≤ 0 →
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
include hi hR hε heD C ho hc

/-- Points of the original surface in a seam chart are on its closed old
side, and the collar recovers the original point, including at time zero. -/
theorem recovery {x : M}
    (hx : oldInclusion i (boundaryToCaps R rim) x ∈ e.target) :
    let p := e.symm (oldInclusion i (boundaryToCaps R rim) x)
    p ∈ e.source ∧ p.1 ≤ 0 ∧ C p = x := by
  let p := e.symm (oldInclusion i (boundaryToCaps R rim) x)
  have hp : p ∈ e.source := e.mapsTo_symm hx
  let q : Domain r ε := ⟨p,heD hp⟩
  have hneg : p.1 ≤ 0 := by
    by_contra hn
    have hpos : 0 < q.val.1 := lt_of_not_ge hn
    have hh := hc q hp hpos.le
    change e p = _ at hh
    rw [e.right_inv hx] at hh
    exact PhysicalCapSeamInjectivity.old_ne_positive_cap R rim i hi l hR hε q hpos x hh
  refine ⟨hp,hneg,?_⟩
  apply oldInclusion_injective i _ (boundaryToCaps_injective R rim)
  exact (ho q hp hneg).symm.trans (e.right_inv hx)

/-- The physical collar inverse is a smooth coordinate expression for the
original inclusion on an actual original neighborhood. Neighborhood coverage
is derived from continuity of the pushout inclusion and chart openness. -/
theorem smooth_at {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [ChartedSpace Plane (attached i (boundaryToCaps R rim))]
    [IsManifold 𝓘(ℝ,Plane) ∞ (attached i (boundaryToCaps R rim))]
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ _)
    (J : M → Plane)
    (hJ : ContMDiffOn I 𝓘(ℝ,Plane) ∞ J (C '' (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ)))))
    (hleft : ∀ p ∈ e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ)), J (C p) = p)
    {x : M} (hx : oldInclusion i (boundaryToCaps R rim) x ∈ e.target) :
    ContMDiffAt I 𝓘(ℝ,Plane) ∞ (oldInclusion i (boundaryToCaps R rim)) x := by
  let j := oldInclusion i (boundaryToCaps R rim)
  have hrec := fun y hy => recovery R rim i hi l hR hε e heD C ho hc (x := y) hy
  have hn : j ⁻¹' e.target ∈ 𝓝 x :=
    (e.open_target.preimage j.continuous).mem_nhds hx
  have himage : C '' (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))) ∈ 𝓝 x := by
    apply Filter.mem_of_superset hn
    intro y hy
    have hh := hrec y hy
    exact ⟨e.symm (j y),⟨hh.1,⟨hh.2.1,mem_univ _⟩⟩,hh.2.2⟩
  have hread (y : M) (hy : j y ∈ e.target) : J y = e.symm (j y) := by
    have hh := hrec y hy
    exact (congrArg J hh.2.2.symm).trans (hleft _ ⟨hh.1,⟨hh.2.1,mem_univ _⟩⟩)
  have hJat := hJ.contMDiffAt himage
  have heAt : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ e (J x) := by
    apply (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    rw [hread x hx]
    exact e.open_source.mem_nhds (e.mapsTo_symm hx)
  apply (heAt.comp x hJat).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  change j y = e (J y)
  rw [hread y hy,e.right_inv hy]
end SteklovLean.PhysicalSeamOriginalInclusion

/-- info: 'SteklovLean.PhysicalSeamOriginalInclusion.smooth_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalSeamOriginalInclusion.smooth_at
