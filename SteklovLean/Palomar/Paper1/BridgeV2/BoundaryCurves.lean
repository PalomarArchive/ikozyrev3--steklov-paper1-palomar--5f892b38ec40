module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryModelMetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : V2.RegularCurve γ)

include hγ in
theorem boundaryCurve_normal {t : ℝ} (ht : t ∈ γ.source) :
    (fun s ↦ (show Plane from extChartAt I (γ t : M) (γ s : M)) 0) =ᶠ[𝓝 t]
      (fun _ ↦ (0 : ℝ)) := by
  have hβ := (((hγ.1 t ht).contMDiffAt (γ.open_source.mem_nhds ht))).continuousAt
  have hp : (γ t : M) ∈ (chartAt (EuclideanHalfSpace 2) (γ t : M)).source :=
    mem_chart_source _ _
  filter_upwards [hβ ((chartAt (EuclideanHalfSpace 2) (γ t : M)).open_source.mem_nhds hp)]
    with s hs
  let c : M := γ t
  let q : M := γ s
  change q ∈ (chartAt (EuclideanHalfSpace 2) c).source at hs
  have hfr := (I.isBoundaryPoint_iff_of_mem_atlas (n := 1) (by decide)
    (chart_mem_atlas (EuclideanHalfSpace 2) c) hs).mp (γ s).property
  have hqs : q ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hs
  have hqt := (extChartAt I c).map_source hqs
  have hf : extChartAt I c q ∈ frontier (Set.range I) := by
    refine ⟨subset_closure (extChartAt_target_subset_range c hqt), ?_⟩
    intro hi
    apply hfr.2
    apply mem_interior_iff_mem_nhds.mpr
    have hh := extChartAt_target_mem_nhdsWithin_of_mem hqt
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hh
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hf
  exact hf.symm

end Palomar.Paper1.BridgeV2
