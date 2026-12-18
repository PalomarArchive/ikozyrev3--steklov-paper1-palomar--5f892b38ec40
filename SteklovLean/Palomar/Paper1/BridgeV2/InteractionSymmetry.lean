module
public import SteklovLean.Palomar.Paper1.BridgeV2.KernelGraph
@[expose] public section
noncomputable section
set_option autoImplicit false
open Manifold
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
theorem publicInteractionMap_symmetric (D : CorrectedModes order (analyticGeometry G))
    (horder : ∀ j, 1 ≤ order j) :
    V2.Symmetric order (publicInteractionMap G order D) :=
  ConformalPhysicalLagrangianNormalization.euclideanInteractionMap_symmetric
    order (analyticGeometry G) D horder
end Palomar.Paper1.BridgeV2
