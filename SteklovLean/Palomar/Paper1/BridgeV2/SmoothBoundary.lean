module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryL2
public import SteklovLean.Palomar.Paper1.Bridge.SmoothBoundary
@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem boundaryL2Equiv_toL2 (f : smoothBoundaryData (M := M)) :
    boundaryL2Equiv G (ConformalSmoothBoundaryL2.toL2 (nativeMetricOne G.metric) (boundary_compact G) f)
      =ᵐ[boundaryMeasure G] f.val := by
  let g := ConformalSmoothBoundaryL2.toL2 (nativeMetricOne G.metric) (boundary_compact G) f
  have he : g =ᵐ[physicalMeasure G] zeroExtension f.val :=
    ConformalSmoothBoundaryL2.toL2_ae _ _ f
  have hm : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure G),
      g q = zeroExtension f.val q := by rwa [map_boundaryMeasure G]
  have hb := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hm
  filter_upwards [boundaryL2Equiv_coe G g, hb] with q hq hq'
  exact hq.trans (hq'.trans (zeroExtension_at_boundary f.val q))

theorem trace_toL2 {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    Trace (boundaryMeasure G) u
      (boundaryL2Equiv G (ConformalSmoothBoundaryL2.toL2 (nativeMetricOne G.metric) (boundary_compact G)
        ⟨ConformalSmoothHarmonicSpace.boundaryRestriction I u, boundaryRestriction_mem hu⟩)) :=
  boundaryL2Equiv_toL2 G _

end Palomar.Paper1.BridgeV2

