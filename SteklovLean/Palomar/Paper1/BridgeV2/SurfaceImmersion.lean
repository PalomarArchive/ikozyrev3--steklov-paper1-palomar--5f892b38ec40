module

public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothReadings
public import SteklovLean.Palomar.Paper1.BridgeV2.ReadingImmersion
public import SteklovLean.HigherCodimensionImmersionCoordinates

@[expose] public section

/-! B1.1: the exact Challenge surface constructs the library's genuine C²
immersion, including local normal forms at physical boundary points. -/
noncomputable section
set_option autoImplicit false
open Manifold
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n)

theorem position_isImmersion :
    Manifold.IsImmersion I 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 2 S.position := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin (n-2)))
  intro p
  obtain ⟨f, hf, heq⟩ := hasSmoothReading S p
  exact isImmersionAt_of_reading S p f hf heq

def surfaceC2Immersion :
    SteklovLean.HigherCodimensionImmersionCoordinates.C2Immersion n (M := M) I where
  toFun := S.position
  isImmersion := position_isImmersion S

@[simp] theorem surfaceC2Immersion_toFun : (surfaceC2Immersion S).toFun = S.position := rfl

end Palomar.Paper1.BridgeV2

/-- info: 'Palomar.Paper1.BridgeV2.surfaceC2Immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Palomar.Paper1.BridgeV2.surfaceC2Immersion
