module
public import SteklovLean.Palomar.Paper1.BridgeV2.EFSDirections
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateSpaces
public import SteklovLean.FraserSargentFullTraceRank
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FraserSargentParametrization
variable (T : ℝ) [Fact (0 < T)]
local instance : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
local instance : Fact (0 < (1 : ℕ)) := ⟨by decide⟩
local instance : Fact (Nat.Coprime 2 1) := ⟨by decide⟩
local instance : Fact (boundaryScale 2 1 T ≠ 0) :=
  ⟨(boundaryScale_pos 2 1 T (by norm_num)).ne'⟩
variable (hroot : 2 * Real.tanh T * Real.tanh (2*T) = 1)
theorem efsX_carrier :
    (V2.X (efsGeometry T) (fun _ : Fin 1 ↦ 1) (efsExterior T hroot) : Set _) =
      {a : EuclideanSpace ℝ (Fin 4) | a 2 = 0 ∧ a 3 = 0} := by
  rw [X_carrier]
  ext a
  exact efs_admissible_direction_iff T a

theorem efsX_eq_source : V2.X (efsGeometry T) (fun _ : Fin 1 ↦ 1) (efsExterior T hroot) =
    FraserSargentAdmissibleDirections.admissibleDirections 2 1 1 (boundaryScale 2 1 T) T T
      (by decide) (by decide) (Fact.out : boundaryScale 2 1 T ≠ 0) le_rfl := by
  apply SetLike.coe_injective
  rw [efsX_carrier]
  ext a
  exact (FraserSargentAdmissibleDirections.mem_admissibleDirections_mid 2 1 1
    (boundaryScale 2 1 T) T T (by decide) (by decide) (by decide)
    (Fact.out : boundaryScale 2 1 T ≠ 0) le_rfl (by decide) (by decide) a).symm

theorem efsXzero_eq_bot : V2.X₀ (efsGeometry T) (fun _ : Fin 1 ↦ 1) (efsExterior T hroot) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro a ⟨_,hzero⟩
  change a = 0
  apply WithLp.ofLp_injective 2
  apply FraserSargentFullTraceRank.direction_eq_zero_of_boundary 2 1 (boundaryScale 2 1 T) T
    (by decide) (by decide) (Fact.out : boundaryScale 2 1 T ≠ 0) (Fact.out : 0 < T) a.ofLp
  intro θ
  rw [FraserSargentAdmissibleDirections.direction_eq_linearCoordinate 2 1 (boundaryScale 2 1 T) T
    (by decide) (by decide) (Fact.out : boundaryScale 2 1 T ≠ 0),WithLp.toLp_ofLp,
    HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_apply]
  exact hzero (FraserSargentImageManifold.homeomorph 2 1 (boundaryScale 2 1 T) T
    (FraserSargentPhysicalBoundaryL2.boundaryInclusion T θ))

theorem efs_coordinateRank :
    V2.coordinateRank (efsGeometry T) (fun _ : Fin 1 ↦ 1) (efsExterior T hroot) = 2 := by
  unfold V2.coordinateRank
  rw [efsXzero_eq_bot,efsX_eq_source]
  simp only [finrank_bot,Nat.sub_zero]
  exact FraserSargentAdmissibleDirections.finrank_admissibleDirections_mid 2 1 1
    (boundaryScale 2 1 T) T T (by decide) (by decide) (by decide)
    (Fact.out : boundaryScale 2 1 T ≠ 0) le_rfl (by decide) (by decide)
end Palomar.Paper1.BridgeV2
