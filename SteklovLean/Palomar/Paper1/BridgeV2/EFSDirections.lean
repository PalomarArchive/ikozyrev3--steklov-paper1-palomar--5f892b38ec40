module
public import SteklovLean.Palomar.Paper1.BridgeV2.EFSGeometry
public import SteklovLean.Palomar.Paper1.BridgeV2.Growth
public import SteklovLean.FraserSargentImageHarmonicTransport
public import SteklovLean.FraserSargentAdmissibleDirections
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FraserSargentParametrization
open ConformalSmoothHarmonicSpace FinitePunctureConformalHarmonicity
variable (T : ℝ) [Fact (0 < T)]
local instance : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
local instance : Fact (0 < (1 : ℕ)) := ⟨by decide⟩
local instance : Fact (Nat.Coprime 2 1) := ⟨by decide⟩
local instance : Fact (boundaryScale 2 1 T ≠ 0) :=
  ⟨(boundaryScale_pos 2 1 T (by norm_num)).ne'⟩

theorem efs_admissible_iff_paperUnit (u : EFSNative T → ℝ) :
    V2.Admissible (efsGeometry T) (fun _ : Fin 1 ↦ 1) u ↔
      u ∈ paperHarmonicSpace I (fun _ : Unit ↦ 1) (fun _ ↦ Real.exp (-T))
        (fun _ ↦ efsNativeChart T) (metricAtOne (efsNativeMetric T)) := by
  rw [admissible_iff_paperHarmonicSpace]
  change u ∈ paperHarmonicSpace I (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.exp (-T))
    (fun _ ↦ efsNativeChart T) (metricAtOne (efsNativeMetric T)) ↔ _
  rw [mem_paperHarmonicSpace_iff,mem_paperHarmonicSpace_iff]
  constructor
  · rintro ⟨hs,hz,c,hc⟩
    exact ⟨hs,hz,(fun _ ↦ c 0),fun _ ↦ hc 0⟩
  · rintro ⟨hs,hz,c,hc⟩
    exact ⟨hs,hz,(fun _ ↦ c ()),fun _ ↦ hc ()⟩

theorem efs_admissible_direction_iff (a : EuclideanSpace ℝ (Fin 4)) :
    V2.Admissible (efsGeometry T) (fun _ : Fin 1 ↦ 1) (fun p ↦ inner ℝ a p.val) ↔
      a 2 = 0 ∧ a 3 = 0 := by
  let s := boundaryScale 2 1 T
  let h := FraserSargentImageManifold.homeomorph 2 1 s T
  let f := FraserSargentAdmissibleDirections.direction 2 1 s T a.ofLp
  have he : f ∘ h.symm = (fun p : EFSNative T ↦ inner ℝ a p.val) := by
    funext p
    dsimp only [Function.comp_apply,f]
    rw [FraserSargentAdmissibleDirections.direction_eq_linearCoordinate 2 1 s T
      (by decide) (by decide) (Fact.out : s ≠ 0),WithLp.toLp_ofLp,
      HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_apply]
    exact congrArg (inner ℝ a) (FraserSargentImageExteriorFBMS.position_eq 2 1 s T p)
  rw [efs_admissible_iff_paperUnit,← he]
  rw [FraserSargentImageHarmonicTransport.paper_mem_push_iff 2 1 s T 1 T le_rfl]
  have hh := FraserSargentAdmissibleDirections.direction_mem_paperHarmonicSpace_iff
    2 1 1 s T T (by decide) (by decide) (by decide) (Fact.out : s ≠ 0) le_rfl a.ofLp
  simpa only [Nat.lt_irrefl,IsEmpty.forall_iff,Nat.one_lt_ofNat,forall_true_left,
    false_implies,true_and] using hh
end Palomar.Paper1.BridgeV2
