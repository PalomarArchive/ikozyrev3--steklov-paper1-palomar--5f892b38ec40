module
public import SteklovLean.Palomar.Paper1.BridgeV2.Normalization
public import SteklovLean.Palomar.Paper1.BridgeV2.SmoothBoundary
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalDerivative
public import SteklovLean.Palomar.Paper1.Bridge.PhysicalOperators
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap ConformalBoundedAsymptoticSurjectivity
open FinitePunctureConformalHarmonicity
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)

abbrev libraryMeasure := ConformalBoundaryMeasure.measure (metricAtOne (analyticGeometry G).metric)
  (boundaryCompact (analyticGeometry G))

abbrev libraryHilbert := Lp ℝ 2 (libraryMeasure G)

theorem libraryMeasure_eq : libraryMeasure G = physicalMeasure G := by
  unfold libraryMeasure
  change libraryMeasure G = physicalMeasure G
  rfl

open Palomar.Paper1.Bridge (lpMeasureEquiv lpMeasureEquiv_coe)

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

def libraryL2Equiv : libraryHilbert G ≃ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure G) :=
  (lpMeasureEquiv (libraryMeasure_eq G)).trans (boundaryL2Equiv G)

abbrev libraryToL2 := ConformalSmoothBoundaryL2.toL2
  (metricAtOne (analyticGeometry G).metric) (boundaryCompact (analyticGeometry G))

theorem libraryToL2_eq (f : ConformalSmoothBoundaryData.smoothBoundaryData (M := M)) :
    lpMeasureEquiv (libraryMeasure_eq G) (libraryToL2 G f) =
      ConformalSmoothBoundaryL2.toL2 (nativeMetricOne G.metric) (boundary_compact G) f := by
  apply Lp.ext
  have hlib : libraryToL2 G f =ᵐ[physicalMeasure G]
      ConformalSmoothBoundaryData.zeroExtension f.val := by
    rw [← libraryMeasure_eq G]
    exact ConformalSmoothBoundaryL2.toL2_ae _ _ f
  filter_upwards [hlib, ConformalSmoothBoundaryL2.toL2_ae (nativeMetricOne G.metric) (boundary_compact G) f]
    with q hq hq'
  exact (lpMeasureEquiv_coe _ _ _).trans (hq.trans hq'.symm)

theorem libraryL2Equiv_toL2 (f : ConformalSmoothBoundaryData.smoothBoundaryData (M := M)) :
    libraryL2Equiv G (libraryToL2 G f) =ᵐ[boundaryMeasure G] f.val := by
  change boundaryL2Equiv G (lpMeasureEquiv (libraryMeasure_eq G) (libraryToL2 G f)) =ᵐ[_] _
  rw [libraryToL2_eq]
  exact boundaryL2Equiv_toL2 G f

variable (D : CorrectedModes order (analyticGeometry G))
  (M₀ : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)

abbrev librarySmoothAction := ConformalPhysicalSpectralRealization.smoothAction
  (endCharts G) (endRadii G) (analyticGeometry G).standing
  (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
  (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
  (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
  (boundaryCompact (analyticGeometry G)) D M₀

abbrev librarySmoothOperator := ConformalPhysicalSpectralRealization.smoothOperator
  (endCharts G) (endRadii G) (analyticGeometry G).standing
  (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
  (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
  (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
  (boundaryCompact (analyticGeometry G)) D M₀

abbrev libraryOperator (hM : M₀.IsSymmetric) := ConformalPhysicalSpectralRealization.operator
  (endCharts G) (endRadii G) (analyticGeometry G).standing
  (analyticGeometry G).chart_smooth (analyticGeometry G).chart_inverse_smooth
  (analyticGeometry G).metric (analyticGeometry G).factor (analyticGeometry G).conformal
  (analyticGeometry G).factor_smooth G.component_boundary (analyticGeometry G).factor_pos
  (boundaryCompact (analyticGeometry G)) D M₀ hM

end Palomar.Paper1.BridgeV2
