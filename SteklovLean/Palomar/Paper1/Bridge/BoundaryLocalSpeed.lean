module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryModelMetric

@[expose] public section

/-! Arbitrary public regular parameters have the actual local physical arclength formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.Bridge
open SteklovLean FullChartBoundaryParameter RiemannianBoundaryAtlas
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : ContDiffOn ℝ ∞ (boundaryPosition S ∘ γ) γ.source)

include hγ in
theorem model_boundaryCurve_speed {s : ℝ} (hs : s ∈ γ.source) :
    FiniteBoundarySpeed.curveSpeed (boundaryModelMetric S) (fun t ↦ (γ t : M)) s =
      ‖deriv (boundaryPosition S ∘ γ) s‖ := by
  unfold FiniteBoundarySpeed.curveSpeed
  rw [boundaryModelMetric_inner]
  have hd : (show Plane from mfderiv 𝓘(ℝ, ℝ) boundaryModel (fun t ↦ (γ t : M)) s 1) =
      (show Plane from mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ (γ t : M)) s 1) :=
    mfderiv_model_congr boundaryModel_eq _ _
  have hh := congrArg (fun v : Plane ↦ Real.sqrt ((surfaceMetric S).inner (γ s) v v)) hd
  exact hh.trans (boundaryCurve_speed S γ hγ hs)

include hγ in
theorem exists_boundary_local_speed {t : ℝ} (ht : t ∈ γ.source)
    (hreg : deriv (boundaryPosition S ∘ γ) t ≠ 0) :
    ∃ (c : boundaryModel.boundary M) (Q : OpenPartialHomeomorph ℝ ℝ),
      (c : M) = (γ t : M) ∧ t ∈ Q.source ∧ Q t = 0 ∧
      Q.target ⊆ parameterDomain boundaryIdentity (centre boundaryIdentity c) (c : M) ∧
      (∀ s ∈ Q.source, s ∈ γ.source ∧ DifferentiableAt ℝ Q s ∧
        physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) (Q s) = (γ s : M)) ∧
      Measure.map (fun s ↦ (γ s : M))
        ((volume.restrict Q.source).withDensity
          (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖)) =
      Measure.map (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M))
        (RiemannianBoundaryLengthMeasure.lengthMeasure boundaryIdentity
          (centre boundaryIdentity c) (c : M)
          (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric S)) Q.target) := by
  have hβ : ContMDiffAt 𝓘(ℝ, ℝ) boundaryModel 2 (fun s ↦ (γ s : M)) t := by
    simpa only [boundaryModel_eq] using boundaryCurve_contMDiffAt S γ hγ ht
  have hv := boundaryCurve_regular S γ hγ ht hreg
  have hv' : mfderiv 𝓘(ℝ, ℝ) boundaryModel (fun s ↦ (γ s : M)) t 1 ≠ 0 := by
    intro hz
    apply hv
    exact (mfderiv_model_congr boundaryModel_eq (fun s ↦ (γ s : M)) t).symm.trans hz
  have hn : (fun s ↦ (show Plane from extChartAt boundaryModel (γ t : M) (γ s : M)) 0)
      =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    simpa only [boundaryModel_eq] using boundaryCurve_normal S γ hγ ht
  obtain ⟨c, Q, hc, htQ, hQt, htarget, hlocal, hmap⟩ :=
    FiniteBoundarySpeed.exists_local_physical_speed_measure (boundaryModelMetric S)
      (fun s ↦ (γ s : M)) t hβ hv' hn (fun s ↦ s ∈ γ.source) (γ.open_source.mem_nhds ht)
  refine ⟨c, Q, hc, htQ, hQt, htarget, hlocal, ?_⟩
  have he : (fun s ↦ ENNReal.ofReal (FiniteBoundarySpeed.curveSpeed
      (boundaryModelMetric S) (fun t ↦ (γ t : M)) s)) =ᵐ[volume.restrict Q.source]
      (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖) := by
    filter_upwards [ae_restrict_mem Q.open_source.measurableSet] with s hs
    rw [model_boundaryCurve_speed S γ hγ (hlocal s hs).1]
  rw [withDensity_congr_ae he] at hmap
  exact hmap

end Palomar.Paper1.Bridge
