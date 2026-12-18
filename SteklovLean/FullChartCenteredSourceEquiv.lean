module

public import SteklovLean.FullChartCenteredAreaMeasure

@[expose] public section

/-! # The actual centered target and physical chart source
The old inverse-chart representative restricts to a measurable equivalence.
Measure transport through this restriction needs no measurability assumption
on the physical integrand. The globally extended inverse is not claimed injective.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCenteredSourceEquiv
open FullChartCenteredAreaMeasure FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "D" => planeTarget e z c
theorem point_mem_source (y : D) :
    point e z c y ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
  rw [point_eq_inverse e z c y.property]
  simpa only [extChartAt_source] using
    (extChartAt I c).map_target (inverse_mem_target e z c y.property)

/-- The old physical inverse on the entire valid centered target, with
the actual forward chart as its measurable inverse. -/
def sourceEquiv : D ≃ᵐ (chartAt (EuclideanHalfSpace 2) c).source where
  toFun y := ⟨point e z c y, point_mem_source e z c y⟩
  invFun p := ⟨T (extChartAt I c p),
    ⟨extChartAt I c p, (extChartAt I c).map_source
      (by simpa only [extChartAt_source] using p.property), rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    change T (extChartAt I c (point e z c y)) = y
    rw [point_eq_inverse e z c y.property,
      (extChartAt I c).right_inv (inverse_mem_target e z c y.property),
      Homeomorph.apply_symm_apply]
  right_inv p := by
    apply Subtype.ext
    change point e z c (T (extChartAt I c p)) = p
    have hp : (p : M) ∈ (extChartAt I c).source := by
      simpa only [extChartAt_source] using p.property
    rw [point_eq_inverse e z c
      ⟨extChartAt I c p, (extChartAt I c).map_source hp, rfl⟩,
      Homeomorph.symm_apply_apply, (extChartAt I c).left_inv hp]
  measurable_toFun := ((measurable_point e z c).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    apply Measurable.subtype_mk
    have hc : ContinuousOn (extChartAt I c) (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using
        (show ContinuousOn (extChartAt I c) (extChartAt I c).source from continuousOn_extChartAt c)
    exact (T).continuous.measurable.comp hc.domRestrict.measurable

/-- Only the restriction to the genuine target is a measurable embedding. -/
theorem measurableEmbedding_point :
    MeasurableEmbedding (fun y : D ↦ point e z c y) :=
  (MeasurableEmbedding.subtype_coe (chartAt (EuclideanHalfSpace 2) c).open_source.measurableSet).comp
    (sourceEquiv e z c).measurableEmbedding

/-- Integrability descends through the genuine chart, including for a
physical integrand whose measurability has not separately been established. -/
theorem integrable_map_point_iff (ν : Measure CoordinatePlane)
    (hν : ∀ᵐ y ∂ν, y ∈ D) (f : M → ℝ) :
    Integrable f (Measure.map (point e z c) ν) ↔
      Integrable (fun y ↦ f (point e z c y)) ν := by
  have hv : Measure.map (Subtype.val : D → CoordinatePlane)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = ν := by
    rw [map_comap_subtype_coe (measurableSet_planeTarget e z c),
      Measure.restrict_eq_self_of_ae_mem hν]
  have hm : Measure.map (fun y : D ↦ point e z c y)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = Measure.map (point e z c) ν := by
    change Measure.map (point e z c ∘ Subtype.val)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = _
    rw [← Measure.map_map (measurable_point e z c) measurable_subtype_coe, hv]
  rw [← hm, (measurableEmbedding_point e z c).integrable_map_iff]
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_planeTarget e z c)).integrable_map_iff
    (g := fun y ↦ f (point e z c y))).symm.trans (by rw [hv])

/-- The physical pushforward integral equals the literal coordinate
integral, also under the total Bochner convention. -/
theorem integral_map_point (ν : Measure CoordinatePlane)
    (hν : ∀ᵐ y ∂ν, y ∈ D) (f : M → ℝ) :
    (∫ p, f p ∂Measure.map (point e z c) ν) = ∫ y, f (point e z c y) ∂ν := by
  have hv : Measure.map (Subtype.val : D → CoordinatePlane)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = ν := by
    rw [map_comap_subtype_coe (measurableSet_planeTarget e z c),
      Measure.restrict_eq_self_of_ae_mem hν]
  have hm : Measure.map (fun y : D ↦ point e z c y)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = Measure.map (point e z c) ν := by
    change Measure.map (point e z c ∘ Subtype.val)
      (ν.comap (Subtype.val : D → CoordinatePlane)) = _
    rw [← Measure.map_map (measurable_point e z c) measurable_subtype_coe, hv]
  rw [← hm, (measurableEmbedding_point e z c).integral_map]
  rw [← (MeasurableEmbedding.subtype_coe (measurableSet_planeTarget e z c)).integral_map
    (fun y ↦ f (point e z c y)), hv]

end SteklovLean.FullChartCenteredSourceEquiv

/-- info: 'SteklovLean.FullChartCenteredSourceEquiv.sourceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredSourceEquiv.sourceEquiv

/-- info: 'SteklovLean.FullChartCenteredSourceEquiv.measurableEmbedding_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredSourceEquiv.measurableEmbedding_point

/-- info: 'SteklovLean.FullChartCenteredSourceEquiv.integrable_map_point_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredSourceEquiv.integrable_map_point_iff

/-- info: 'SteklovLean.FullChartCenteredSourceEquiv.integral_map_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredSourceEquiv.integral_map_point
