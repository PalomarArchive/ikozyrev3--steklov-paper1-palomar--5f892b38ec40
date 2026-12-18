module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryLocalSpeed
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.BridgeV2
open SteklovLean FullChartBoundaryParameter RiemannianBoundaryAtlas
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : V2.RegularCurve γ)

include hγ in
theorem exists_local_physical_measure {t : ℝ} (ht : t ∈ γ.source)
     :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ⊆ γ.source ∧
      Measure.map (fun s ↦ (γ s : M))
        ((volume.restrict U).withDensity
          (fun s ↦ ENNReal.ofReal (V2.speed G γ s))) =
      (physicalMeasure G).restrict ((fun s ↦ (γ s : M)) '' U) := by
  obtain ⟨c, Q, hc, htQ, hQt, htarget, hlocal, hmap⟩ :=
    exists_boundary_local_speed G γ hγ ht
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M) boundaryModel
  have hm : Measure.map (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M))
      (RiemannianBoundaryLengthMeasure.lengthMeasure boundaryIdentity
        (centre boundaryIdentity c) (c : M)
        (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric G)) Q.target) =
      (physicalMeasure G).restrict
        (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) '' Q.target) := by
    rw [physicalMeasure_eq_model]
    change _ = (ConformalBoundaryMeasure.measureOf boundaryModel boundaryIdentity rfl
      (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric G))
        (boundaryModel_compact G)).restrict _
    rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure boundaryIdentity C]
    exact RiemannianArclengthMeasure.map_physical_lengthMeasure_eq_restrict boundaryIdentity
      (boundaryModelMetric G) C (boundaryModel_compact G) c Q.open_target htarget
  have himage : physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) '' Q.target =
      (fun s ↦ (γ s : M)) '' Q.source := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Q.symm r, Q.map_target hr, ?_⟩
      have h := (hlocal (Q.symm r) (Q.map_target hr)).2.2
      rw [Q.right_inv hr] at h
      exact h.symm
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Q s, Q.map_source hs, (hlocal s hs).2.2⟩
  refine ⟨Q.source, Q.open_source, htQ, fun s hs ↦ (hlocal s hs).1, ?_⟩
  exact hmap.trans (himage ▸ hm)

end Palomar.Paper1.BridgeV2

