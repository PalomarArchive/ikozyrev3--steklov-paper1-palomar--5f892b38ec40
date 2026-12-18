module
public import SteklovLean.Palomar.Paper1.BridgeV2.H1Presentation
public import SteklovLean.Palomar.Paper1.BridgeV2.AllNormalizations
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap ConformalBoundedAsymptoticSurjectivity
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes order (analyticGeometry G))
  (B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order) (hB : B.IsSymmetric)

theorem boundaryOperator_domain_isH1 (f : BoundaryL2 (boundaryMeasure G)) :
    f ∈ (boundaryOperator G order D B hB).S.domain ↔ V2.IsH1 (boundaryMeasure G) f := by
  obtain ⟨P,hP⟩ := ConformalPhysicalSpectralRealization.exists_h1_presentation
    (endCharts G) (endRadii G) (analyticGeometry G).standing
    (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
    (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
    (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
    (boundaryCompact (analyticGeometry G)) D
  change (libraryL2Equiv G).symm f ∈ (libraryOperator G order D B hB).S.domain ↔ _
  rw [hP B hB]
  exact presentation_isH1_iff G P f

theorem intrinsicConclusion (horder : ∀ j, 1 ≤ order j) :
    V2.IntrinsicConclusion G order (boundaryMeasure G) := by
  refine ⟨normalization_nonempty G order horder,?_⟩
  intro W hW
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  obtain ⟨B,⟨hB,he⟩,_⟩ := normalization_parameter_exists G order D horder hbij W hW
  rw [he]
  exact ⟨(boundaryOperator G order D B hB).S,
    boundaryOperator_realizes G order D B hB horder,
    boundaryOperator_spectral G order D B hB,boundaryOperator_domain_isH1 G order D B hB⟩
end Palomar.Paper1.BridgeV2
