module
public import SteklovLean.Palomar.Paper1.Bridge.Conclusion
public import SteklovLean.Palomar.Paper1.BridgeV2.H1Domain
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateConclusion
public import SteklovLean.Palomar.Paper1.BridgeV2.EFSWitness
@[expose] public section
noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1

theorem main_body : Statement := by
  intro M _ _ _ _ _ _ S
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : MeasurableSpace (Boundary (M := M)) := borel _
  letI : BorelSpace (Boundary (M := M)) := ⟨rfl⟩
  refine ⟨Bridge.boundaryMeasure S, inferInstance, Bridge.boundaryMeasure_isLength S,
    Bridge.exists_challenge_puncture S, ?_⟩
  intro P
  exact Bridge.conclusion S P


theorem codimension : V2.CodimensionStatement := by
  intro M _ _ _ _ _ _ L G order horder
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : MeasurableSpace (Boundary (M := M)) := borel _
  letI : BorelSpace (Boundary (M := M)) := ⟨rfl⟩
  exact ⟨BridgeV2.boundaryMeasure G,inferInstance,BridgeV2.boundaryMeasure_isLength G,
    BridgeV2.intrinsicConclusion G order horder,
    fun _ S ↦ BridgeV2.coordinateConclusion G order S horder⟩

theorem fraser_sargent : V2.FraserSargentStatement :=
  BridgeV2.fraserSargentStatement
end Palomar.Paper1
