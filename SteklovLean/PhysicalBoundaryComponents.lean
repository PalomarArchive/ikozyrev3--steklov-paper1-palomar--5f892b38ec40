module

public import SteklovLean.FinitePhysicalBoundaryCaps
public import SteklovLean.PhysicalBoundaryLocallyPathConnected
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set
open scoped Topology
/-!
# Connected components of the actual physical boundary

Each component of a locally path-connected boundary is clopen and path-connected;
if the boundary is compact, each component is compact. The sigma decomposition
is a homeomorphism, so circle parametrizations of individual components
assemble into the finite rim family required for cap attachment.
-/

noncomputable section
set_option autoImplicit false
open SteklovLean.FinitePhysicalBoundaryCaps SteklovLean.PhysicalBoundaryCapPushout
universe u
namespace SteklovLean.PhysicalBoundaryComponents
variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
def componentFiber (c : ConnectedComponents X) : Set X :=
  {x | ConnectedComponents.mk x = c}
theorem componentFiber_clopen (c : ConnectedComponents X) : IsClopen (componentFiber c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsClopen ((ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹'
    {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isClopen_connectedComponent
theorem componentFiber_pathConnected (c : ConnectedComponents X) :
    IsPathConnected (componentFiber c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsPathConnected ((ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹'
    {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton, ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent
theorem componentFiber_compact [CompactSpace X] (c : ConnectedComponents X) :
    CompactSpace (componentFiber c) :=
  isCompact_iff_compactSpace.mp (componentFiber_clopen c).isClosed.isCompact
end SteklovLean.PhysicalBoundaryComponents
namespace SteklovLean.PhysicalBoundaryComponents
variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
def componentSigmaEquiv : X ≃ Σ c : ConnectedComponents X, componentFiber c where
  toFun x := ⟨ConnectedComponents.mk x, ⟨x, rfl⟩⟩
  invFun y := y.2.1
  left_inv x := rfl
  right_inv y := by
    obtain ⟨c, x, hx⟩ := y
    cases hx
    rfl
noncomputable def componentSigmaHomeo :
    X ≃ₜ Σ c : ConnectedComponents X, componentFiber c := by
  let e := componentSigmaEquiv (X := X)
  have hcont : Continuous e.symm := by
    apply continuous_sigma
    intro c
    exact continuous_subtype_val
  have hopen : IsOpenMap e.symm := by
    rw [isOpenMap_sigma]
    intro c
    exact (componentFiber_clopen c).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  exact (e.symm.toHomeomorphOfContinuousOpen hcont hopen).symm
end SteklovLean.PhysicalBoundaryComponents
namespace SteklovLean.PhysicalBoundaryComponents
variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
noncomputable def componentRimHomeo {L : ℕ}
    (e : ConnectedComponents X ≃ Fin L) (R : Fin L → ℝ)
    (rim : ∀ c : ConnectedComponents X, componentFiber c ≃ₜ CapRim (R (e c))) :
    X ≃ₜ RimFamily R := by
  let f : (Σ c : ConnectedComponents X, componentFiber c) → RimFamily R :=
    Sigma.map e (fun c => rim c)
  have hf : IsHomeomorph f :=
    IsHomeomorph.sigmaMap e.bijective (fun c => (rim c).isHomeomorph)
  exact componentSigmaHomeo.trans (hf.homeomorph f)
end SteklovLean.PhysicalBoundaryComponents

/-- info: 'SteklovLean.PhysicalBoundaryComponents.componentFiber_clopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryComponents.componentFiber_clopen

/-- info: 'SteklovLean.PhysicalBoundaryComponents.componentFiber_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryComponents.componentFiber_pathConnected

/-- info: 'SteklovLean.PhysicalBoundaryComponents.componentFiber_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryComponents.componentFiber_compact

/-- info: 'SteklovLean.PhysicalBoundaryComponents.componentSigmaHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryComponents.componentSigmaHomeo

/-- info: 'SteklovLean.PhysicalBoundaryComponents.componentRimHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalBoundaryComponents.componentRimHomeo
