module
public import SteklovLean.Palomar.Paper1.BridgeV2.EFSImageCarrier
public import SteklovLean.Palomar.Paper1.BridgeV2.RegularEndOfNative
public import SteklovLean.Palomar.Paper1.BridgeV2.ExteriorOfNative
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FraserSargentParametrization
variable (T : ℝ) [Fact (0 < T)]
local instance : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
local instance : Fact (0 < (1 : ℕ)) := ⟨by decide⟩
local instance : Fact (Nat.Coprime 2 1) := ⟨by decide⟩
local instance : Fact (boundaryScale 2 1 T ≠ 0) :=
  ⟨(boundaryScale_pos 2 1 T (by norm_num)).ne'⟩
abbrev EFSNative := FraserSargentImageManifold.Surface 2 1 (boundaryScale 2 1 T) T
abbrev efsNativeMetric := FraserSargentImageManifold.metric 2 1 (boundaryScale 2 1 T) T
abbrev efsNativeData := FraserSargentImageRegularEnd.data 2 1 (boundaryScale 2 1 T) T T
  (by decide) le_rfl (Fact.out : 0 < T).le
abbrev efsNativeChart := FraserSargentImageGeometry.chart 2 1 (boundaryScale 2 1 T) T T le_rfl
abbrev efsNativeCore := FraserSargentImageGeometry.core 2 1 (boundaryScale 2 1 T) T T

def efsRegularEnd : V2.RegularEnd (challengeMetric (efsNativeMetric T)) :=
  regularEndOfNative (efsNativeMetric T) (efsNativeData T)
    ((FraserSargentImageGeometry.standing 2 1 (boundaryScale 2 1 T) T T le_rfl).endSourcesAvoidBoundary ()).symm

theorem efs_core_complement : (efsNativeCore T)ᶜ = (efsNativeChart T).source := by
  simpa only [Set.iUnion_const] using
    FraserSargentImageGeometry.outside_core_eq 2 1 (boundaryScale 2 1 T) T T le_rfl

def efsGeometry : V2.Geometry (M := EFSNative T) 1 where
  metric := challengeMetric (efsNativeMetric T)
  ends := fun _ ↦ efsRegularEnd T
  ends_pos := by decide
  disjoint := by intro i j hij;exact False.elim (hij (Subsingleton.elim _ _))
  core := efsNativeCore T
  core_compact := FraserSargentImageGeometry.core_compact 2 1 (boundaryScale 2 1 T) T T
  boundary_core := FraserSargentImageGeometry.boundary_subset_core 2 1 (boundaryScale 2 1 T) T T le_rfl
  complement := by
    change (efsNativeCore T)ᶜ = ⋃ _ : Fin 1, (efsNativeChart T).source
    simpa only [Set.iUnion_const] using efs_core_complement T
  truncations := by
    intro δ hδ _
    have he : efsNativeCore T ∪
        ⋃ _ : Fin 1, {p ∈ (efsNativeChart T).source | δ ≤ ‖efsNativeChart T p‖} =
        FinitePunctureCompactness.truncatedCore (fun _ : Unit ↦ efsNativeChart T) (fun _ ↦ δ) := by
      ext p
      have hc : p ∈ efsNativeCore T ↔ p ∉ (efsNativeChart T).source := by
        rw [← efs_core_complement]
        simp only [Set.mem_compl_iff,not_not]
      simp only [Set.iUnion_const,Set.mem_union,Set.mem_ofPred_eq,
        FinitePunctureCompactness.truncatedCore,forall_const,hc]
      tauto
    change IsCompact (efsNativeCore T ∪
      ⋃ _ : Fin 1, {p ∈ (efsNativeChart T).source | δ ≤ ‖efsNativeChart T p‖})
    rw [he]
    exact FraserSargentImageGeometry.truncatedCore_compact 2 1 (boundaryScale 2 1 T) T T le_rfl δ hδ
  component_boundary := FraserSargentImageGeometry.boundary_on_component 2 1 (boundaryScale 2 1 T) T

def efsExterior (hroot : 2 * Real.tanh T * Real.tanh (2*T) = 1) : V2.Exterior (efsGeometry T) 4 :=
  exteriorOfNative (efsGeometry T) (FraserSargentImageManifold.inclusionC2Immersion 2 1 (boundaryScale 2 1 T) T)
    (fun p v w ↦ HigherCodimensionImmersionPullbackMetric.pullbackInner_apply _ p v w)
    (FraserSargentImageExteriorFBMS.exteriorFBMS 2 1 (boundaryScale 2 1 T) T (by norm_num) (by simpa using hroot))
end Palomar.Paper1.BridgeV2
