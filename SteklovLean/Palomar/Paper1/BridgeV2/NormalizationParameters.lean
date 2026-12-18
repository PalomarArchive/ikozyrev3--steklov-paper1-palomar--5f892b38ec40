module
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalizedExtensions
public import SteklovLean.Palomar.Paper1.BridgeV2.InteractionSymmetry
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalVariableOrderAsymptoticData ConformalPhysicalLagrangianNormalization
open ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  (D : CorrectedModes order (analyticGeometry G))
  (horder : ∀ j, 1 ≤ order j)
  (hbij : Function.Bijective (kernelPrincipalCoefficientMap order (analyticGeometry G)))
include horder hbij

theorem normalization_parameter_exists (W : Submodule ℝ (V2.Data order))
    (hW : V2.Normalization G order W) :
    ∃! B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order,
      B.IsSymmetric ∧ W = publicNormalization G order D B := by
  apply (ConformalLagrangianDictionary.lagrangian_dictionary
    (publicInteractionMap G order D) (publicInteractionMap_symmetric G order D horder) W).mp
  exact (normalization_iff_lagrangian_complement order G _
    (kernelData_eq_graph G order D hbij) W).mp hW

theorem publicNormalization_normalization (B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)
    (hB : B.IsSymmetric) : V2.Normalization G order (publicNormalization G order D B) := by
  apply (normalization_iff_lagrangian_complement order G _
    (kernelData_eq_graph G order D hbij) _).mpr
  exact ⟨ConformalLagrangianDictionary.normalization_isCompl _ _,
    (ConformalLagrangianDictionary.normalization_isLagrangian_iff _ _
      (publicInteractionMap_symmetric G order D horder)).mpr hB⟩
end Palomar.Paper1.BridgeV2
