module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundarySpectral
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalizationParameters
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
theorem exists_realizes_spectral (horder : ∀ j, 1 ≤ order j)
    (W : Submodule ℝ (V2.Data order)) (hW : V2.Normalization G order W) :
    ∃ A, V2.Realizes G order (boundaryMeasure G) W A ∧ Spectral A := by
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  obtain ⟨B,⟨hB,he⟩,_⟩ := normalization_parameter_exists G order D horder hbij W hW
  rw [he]
  exact ⟨(boundaryOperator G order D B hB).S,
    boundaryOperator_realizes G order D B hB horder,
    boundaryOperator_spectral G order D B hB⟩

theorem normalization_nonempty (horder : ∀ j, 1 ≤ order j) :
    ∃ W, V2.Normalization G order W := by
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  exact ⟨publicNormalization G order D 0,
    publicNormalization_normalization G order D horder hbij 0 (by intro x y;simp)⟩

theorem realizes_operator_unique (W : Submodule ℝ (V2.Data order))
    (A B : BoundaryL2 (boundaryMeasure G) →ₗ.[ℝ] BoundaryL2 (boundaryMeasure G))
    (hA : V2.Realizes G order (boundaryMeasure G) W A)
    (hB : V2.Realizes G order (boundaryMeasure G) W B) : A = B := by
  apply LinearPMap.eq_of_eq_graph
  exact SetLike.coe_injective (hA.2.trans hB.2.symm)
end Palomar.Paper1.BridgeV2
