module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

/-! # Compactness of constructed bundles with compact fiber

A compact subset of one trivializing base open lifts to a compact set. A
compact locally compact base has a finite cover by such compact neighborhoods,
which proves compactness of the actual constructed total space.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.CompactFiberBundleCore
variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  (Z : FiberBundleCore ι B F) [CompactSpace F]

theorem isCompact_preimage_of_subset {K : Set B} (hK : IsCompact K) (i : ι)
    (hsub : K ⊆ Z.baseSet i) : IsCompact (Z.proj ⁻¹' K) := by
  let τ := Z.localTriv i
  have htarget : K ×ˢ (univ : Set F) ⊆ τ.target := fun q hq ↦ τ.mem_target.mpr (hsub hq.1)
  have hcomp := (hK.prod (isCompact_univ : IsCompact (univ : Set F))).image_of_continuousOn
    (τ.toOpenPartialHomeomorph.symm.continuousOn.mono htarget)
  have he : τ.toOpenPartialHomeomorph.symm '' (K ×ˢ (univ : Set F)) = Z.proj ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change Z.proj (τ.toOpenPartialHomeomorph.symm q) ∈ K
      rw [τ.proj_symm_apply (htarget hq)]
      exact hq.1
    · intro hp
      have hbase : Z.proj p ∈ τ.baseSet := hsub hp
      refine ⟨τ p,⟨?_,mem_univ _⟩,τ.left_inv (τ.mem_source.mpr hbase)⟩
      rwa [τ.coe_fst' hbase]
  rwa [he] at hcomp

theorem compactSpace_totalSpace [CompactSpace B] [LocallyCompactSpace B] :
    CompactSpace Z.TotalSpace := by
  have hK (x : B) : ∃ K : Set B, K ∈ 𝓝 x ∧ K ⊆ Z.baseSet (Z.indexAt x) ∧ IsCompact K :=
    local_compact_nhds ((Z.isOpen_baseSet (Z.indexAt x)).mem_nhds (Z.mem_baseSet_at x))
  choose K hnh hsub hcomp using hK
  obtain ⟨s,hs⟩ := finite_cover_nhds hnh
  have he : (univ : Set Z.TotalSpace) = ⋃ x ∈ s, Z.proj ⁻¹' K x := by
    rw [← preimage_iUnion₂,hs,preimage_univ]
  constructor
  rw [he]
  exact s.isCompact_biUnion (fun x _ ↦ isCompact_preimage_of_subset Z (hcomp x) (Z.indexAt x) (hsub x))

end SteklovLean.CompactFiberBundleCore

/-- info: 'SteklovLean.CompactFiberBundleCore.isCompact_preimage_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactFiberBundleCore.isCompact_preimage_of_subset

/-- info: 'SteklovLean.CompactFiberBundleCore.compactSpace_totalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactFiberBundleCore.compactSpace_totalSpace
