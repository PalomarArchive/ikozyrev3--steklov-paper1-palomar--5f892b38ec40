module
public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import SteklovLean.FraserSargentImageRegularEnd
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
open SteklovLean FraserSargentParametrization FraserSargentProperEmbedding
open FraserSargentPunctureParametrization

theorem efsScale_eq (T : ℝ) : V2.efsScale T = boundaryScale 2 1 T := by
  norm_num [V2.efsScale,boundaryScale]

theorem efsPosition_eq (T t θ : ℝ) : V2.efsPosition T t θ =
    position 2 1 (boundaryScale 2 1 T) t θ := by
  rw [← efsScale_eq]
  simp [V2.efsPosition,position,coordinates]

theorem efsImage_set_eq (T : ℝ) :
    {y : EuclideanSpace ℝ (Fin 4) | ∃ t : ℝ, T ≤ t ∧ ∃ θ : ℝ, y = V2.efsPosition T t θ} =
      Set.range (exteriorPosition 2 1 (boundaryScale 2 1 T) T) := by
  ext y
  constructor
  · rintro ⟨t,ht,θ,rfl⟩
    refine ⟨(⟨t,ht⟩,(θ : AddCircle (2*Real.pi))),?_⟩
    rw [exteriorPosition,circlePosition_coe,efsPosition_eq]
    norm_num
  · rintro ⟨q,rfl⟩
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2*Real.pi)) q.2
    change (θ : AddCircle (2*Real.pi)) = q.2 at hθ
    refine ⟨q.1.val,q.1.property,θ,?_⟩
    rw [exteriorPosition,← hθ,circlePosition_coe,efsPosition_eq]
    norm_num

theorem efsImage_type_eq (T : ℝ) : V2.EFSImage T =
    FraserSargentImageManifold.Surface 2 1 (boundaryScale 2 1 T) T :=
  congrArg (fun s : Set (EuclideanSpace ℝ (Fin 4)) ↦ ↥s) (efsImage_set_eq T)
end Palomar.Paper1.BridgeV2
