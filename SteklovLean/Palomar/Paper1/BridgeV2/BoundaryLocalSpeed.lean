module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryCurves
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.BridgeV2
open SteklovLean FullChartBoundaryParameter RiemannianBoundaryAtlas
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity boundaryModel_eq)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : V2.RegularCurve γ)

include hγ in
theorem exists_boundary_local_speed {t : ℝ} (ht : t ∈ γ.source)
     :
    ∃ (c : boundaryModel.boundary M) (Q : OpenPartialHomeomorph ℝ ℝ),
      (c : M) = (γ t : M) ∧ t ∈ Q.source ∧ Q t = 0 ∧
      Q.target ⊆ parameterDomain boundaryIdentity (centre boundaryIdentity c) (c : M) ∧
      (∀ s ∈ Q.source, s ∈ γ.source ∧ DifferentiableAt ℝ Q s ∧
        physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) (Q s) = (γ s : M)) ∧
      Measure.map (fun s ↦ (γ s : M))
        ((volume.restrict Q.source).withDensity
          (fun s ↦ ENNReal.ofReal (V2.speed G γ s))) =
      Measure.map (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M))
        (RiemannianBoundaryLengthMeasure.lengthMeasure boundaryIdentity
          (centre boundaryIdentity c) (c : M)
          (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric G)) Q.target) := by
  have hβ : ContMDiffAt 𝓘(ℝ, ℝ) boundaryModel 2 (fun s ↦ (γ s : M)) t := by
    simpa only [boundaryModel_eq] using (((hγ.1 t ht).contMDiffAt (γ.open_source.mem_nhds ht)).of_le (by simp))
  have hv := hγ.2 t ht
  have hv' : mfderiv 𝓘(ℝ, ℝ) boundaryModel (fun s ↦ (γ s : M)) t 1 ≠ 0 := by
    intro hz
    apply hv
    exact (mfderiv_model_congr boundaryModel_eq (fun s ↦ (γ s : M)) t).symm.trans hz
  have hn : (fun s ↦ (show Plane from extChartAt boundaryModel (γ t : M) (γ s : M)) 0)
      =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    simpa only [boundaryModel_eq] using boundaryCurve_normal γ hγ ht
  obtain ⟨c, Q, hc, htQ, hQt, htarget, hlocal, hmap⟩ :=
    Palomar.Paper1.Bridge.FiniteBoundarySpeed.exists_local_physical_speed_measure (boundaryModelMetric G)
      (fun s ↦ (γ s : M)) t hβ hv' hn (fun s ↦ s ∈ γ.source) (γ.open_source.mem_nhds ht)
  refine ⟨c, Q, hc, htQ, hQt, htarget, hlocal, ?_⟩
  have he : (fun s ↦ ENNReal.ofReal (Palomar.Paper1.Bridge.FiniteBoundarySpeed.curveSpeed
      (boundaryModelMetric G) (fun t ↦ (γ t : M)) s)) =ᵐ[volume.restrict Q.source]
      (fun s ↦ ENNReal.ofReal (V2.speed G γ s)) := by
    filter_upwards [ae_restrict_mem Q.open_source.measurableSet] with s hs
    congr 1
    unfold Palomar.Paper1.Bridge.FiniteBoundarySpeed.curveSpeed V2.speed V2.velocity
    rw [boundaryModelMetric_inner]
    simp only [boundaryModel_eq]
    rfl
  rw [withDensity_congr_ae he] at hmap
  exact hmap

end Palomar.Paper1.BridgeV2
