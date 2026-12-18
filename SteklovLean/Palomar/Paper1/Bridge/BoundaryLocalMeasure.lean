module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryLocalSpeed

@[expose] public section

/-! The local speed formula reads the canonical physical measure, not a new measure. -/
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
theorem exists_local_physical_measure {t : ℝ} (ht : t ∈ γ.source)
    (hreg : deriv (boundaryPosition S ∘ γ) t ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ⊆ γ.source ∧
      Measure.map (fun s ↦ (γ s : M))
        ((volume.restrict U).withDensity
          (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖)) =
      (physicalMeasure S).restrict ((fun s ↦ (γ s : M)) '' U) := by
  obtain ⟨c, Q, hc, htQ, hQt, htarget, hlocal, hmap⟩ :=
    exists_boundary_local_speed S γ hγ ht hreg
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M) boundaryModel
  have hm : Measure.map (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M))
      (RiemannianBoundaryLengthMeasure.lengthMeasure boundaryIdentity
        (centre boundaryIdentity c) (c : M)
        (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric S)) Q.target) =
      (physicalMeasure S).restrict
        (physicalPoint boundaryIdentity (centre boundaryIdentity c) (c : M) '' Q.target) := by
    rw [physicalMeasure_eq_model]
    change _ = (ConformalBoundaryMeasure.measureOf boundaryModel boundaryIdentity rfl
      (SmoothMetricEnergyMeasure.metricOne boundaryIdentity (boundaryModelMetric S))
        (boundaryModel_compact S)).restrict _
    rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure boundaryIdentity C]
    exact RiemannianArclengthMeasure.map_physical_lengthMeasure_eq_restrict boundaryIdentity
      (boundaryModelMetric S) C (boundaryModel_compact S) c Q.open_target htarget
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

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.exists_local_physical_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.exists_local_physical_measure
