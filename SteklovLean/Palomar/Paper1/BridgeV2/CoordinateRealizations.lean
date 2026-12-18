module
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateSpectrum
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateAffine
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
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (horder : ∀ j, 1 ≤ order j)
include horder

theorem realizes_compatible_iff (W : Submodule ℝ (V2.Data order)) (hW : V2.Normalization G order W)
    (A : BoundaryL2 (boundaryMeasure G) →ₗ.[ℝ] BoundaryL2 (boundaryMeasure G))
    (hA : V2.Realizes G order (boundaryMeasure G) W A) :
    V2.Compatible G order (boundaryMeasure G) S A ↔ coordinateDataSpace G order S ≤ W := by
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  obtain ⟨B,⟨hB,he⟩,_⟩ := normalization_parameter_exists G order D horder hbij W hW
  have hBreal := boundaryOperator_realizes G order D B hB horder
  rw [← he] at hBreal
  have heA := realizes_operator_unique G order W A _ hA hBreal
  rw [heA,he]
  exact boundary_compatible_iff G order S D B hB horder

theorem coordinate_contains_iff_compatible_realization (W : Submodule ℝ (V2.Data order))
    (hW : V2.Normalization G order W) :
    coordinateDataSpace G order S ≤ W ↔ ∃ A,
      V2.Realizes G order (boundaryMeasure G) W A ∧ V2.Compatible G order (boundaryMeasure G) S A := by
  constructor
  · intro hv
    obtain ⟨A,hA,_⟩ := exists_realizes_spectral G order horder W hW
    exact ⟨A,hA,(realizes_compatible_iff G order S horder W hW A hA).mpr hv⟩
  · rintro ⟨A,hA,hc⟩
    exact (realizes_compatible_iff G order S horder W hW A hA).mp hc

theorem every_compatible_realization_rank_bound (W : Submodule ℝ (V2.Data order))
    (hW : V2.Normalization G order W) (hv : coordinateDataSpace G order S ≤ W)
    (A : BoundaryL2 (boundaryMeasure G) →ₗ.[ℝ] BoundaryL2 (boundaryMeasure G))
    (hA : V2.Realizes G order (boundaryMeasure G) W A) :
    V2.Compatible G order (boundaryMeasure G) S A ∧ V2.coordinateRank G order S ≤
      Module.finrank ℝ (Palomar.Paper1.eigenspace A (-1)) := by
  refine ⟨(realizes_compatible_iff G order S horder W hW A hA).mpr hv,?_⟩
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  obtain ⟨B,⟨hB,he⟩,_⟩ := normalization_parameter_exists G order D horder hbij W hW
  have hBreal := boundaryOperator_realizes G order D B hB horder
  rw [← he] at hBreal
  have heA := realizes_operator_unique G order W A _ hA hBreal
  rw [heA]
  rw [he] at hv
  exact boundary_coordinate_rank_bound G order S D B hB horder hv

theorem every_compatible_full_rank_negative
    (hfull : V2.coordinateRank G order S = V2.modeCount order)
    (W : Submodule ℝ (V2.Data order)) (hW : V2.Normalization G order W)
    (A : BoundaryL2 (boundaryMeasure G) →ₗ.[ℝ] BoundaryL2 (boundaryMeasure G))
    (hA : V2.Realizes G order (boundaryMeasure G) W A)
    (hc : V2.Compatible G order (boundaryMeasure G) S A) :
    {t ∈ realSpectrum A | t < 0} = {-1} ∧
      Module.finrank ℝ (Palomar.Paper1.eigenspace A (-1)) = V2.modeCount order := by
  have hv := (realizes_compatible_iff G order S horder W hW A hA).mp hc
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  obtain ⟨B,⟨hB,he⟩,_⟩ := normalization_parameter_exists G order D horder hbij W hW
  have hBreal := boundaryOperator_realizes G order D B hB horder
  rw [← he] at hBreal
  have heA := realizes_operator_unique G order W A _ hA hBreal
  rw [heA]
  rw [he] at hv
  exact boundary_negative_full_rank G order S D B hB horder hv hfull
end Palomar.Paper1.BridgeV2
