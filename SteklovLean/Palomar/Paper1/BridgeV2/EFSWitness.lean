module
public import SteklovLean.Palomar.Paper1.BridgeV2.EFSRank
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FraserSargentParametrization

theorem fraserSargentStatement : V2.FraserSargentStatement := by
  obtain ⟨T,⟨hT,hroot⟩,_⟩ := FraserSargentBoundaryRoot.existsUnique_positive_boundary_root
    (2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num)
  have hroot' : 2 * Real.tanh T * Real.tanh (2*T) = 1 := by simpa using hroot
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  letI : Fact (0 < (1 : ℕ)) := ⟨by decide⟩
  letI : Fact (Nat.Coprime 2 1) := ⟨by decide⟩
  letI : Fact (boundaryScale 2 1 T ≠ 0) := ⟨(boundaryScale_pos 2 1 T (by norm_num)).ne'⟩
  refine ⟨T,hT,hroot',?_,?_⟩
  · rw [efsImage_type_eq]
    infer_instance
  · unfold V2.EFSImage
    have hp : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ∃ t : ℝ, T ≤ t ∧ ∃ θ : ℝ, y = V2.efsPosition T t θ) =
        (fun y ↦ y ∈ Set.range (FraserSargentProperEmbedding.exteriorPosition 2 1 (boundaryScale 2 1 T) T)) := by
      funext y
      exact propext (Set.ext_iff.mp (efsImage_set_eq T) y)
    rw [hp]
    refine ⟨inferInstance,inferInstance,efsGeometry T,efsExterior T hroot',?_,?_,?_,?_,?_⟩
    · intro p
      rfl
    · rfl
    · norm_num [V2.modeCount]
    · exact efsX_carrier T hroot'
    · exact efs_coordinateRank T hroot'
end Palomar.Paper1.BridgeV2
