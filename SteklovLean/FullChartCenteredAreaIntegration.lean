module

public import SteklovLean.FullChartCenteredAreaMeasure

@[expose] public section

/-! # Integrals against the original Riemannian area in centered coordinates
The actual area density converts integrability and integrals, and the old
physical measure is read through the previously proved exact pushforward.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCenteredAreaIntegration
open FullChartCenteredAreaMeasure FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

theorem area_nonneg (y : CoordinatePlane) : 0 ≤ area F b c (point e z c y) :=
  Real.sqrt_nonneg _

/-- Measurability is inherited from the original induced Riemannian density. -/
theorem aemeasurable_density :
    AEMeasurable (fun y ↦ ENNReal.ofReal (area F b c (point e z c y)))
      (volume.restrict (planeTarget e z c)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hm : Measurable (fun y ↦ riemannianChartDensity I b c ((T).symm y)) :=
    (measurable_riemannianChartDensity I b c).comp (T).symm.continuous.measurable
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e z c)] with y hy
  exact density_eq_area e z c F hy

/-- Integrability under actual area is equivalent to integrability of the
literal area-weighted coordinate function. -/
theorem integrable_area_iff (f : CoordinatePlane → ℝ) :
    Integrable f (areaMeasure e z c F) ↔
      Integrable (fun y ↦ area F b c (point e z c y) * f y)
        (volume.restrict (planeTarget e z c)) := by
  rw [areaMeasure, integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_density e z c F) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (area_nonneg e z c F _), smul_eq_mul]

/-- Exact area integration, also with the total Bochner convention. -/
theorem integral_area (f : CoordinatePlane → ℝ) :
    (∫ y, f y ∂areaMeasure e z c F) =
      ∫ y, area F b c (point e z c y) * f y ∂(volume.restrict (planeTarget e z c)) := by
  rw [areaMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_density e z c F) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (area_nonneg e z c F _), smul_eq_mul]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A physical measurable function is integrable exactly when its literal
coordinate reading times actual area is integrable. -/
theorem integrable_riemannian_iff :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ f : M → ℝ, AEStronglyMeasurable f ((Pointwise.riemannianMeasure I μ b).restrict
      (chartAt (EuclideanHalfSpace 2) c).source) →
      (Integrable f ((Pointwise.riemannianMeasure I μ b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source) ↔
      Integrable (fun y ↦ area F b c (point e z c y) * f (point e z c y))
        (volume.restrict (planeTarget e z c))) := by
  intro g instMetric instContinuous f hf
  rw [riemannianMeasure_restrict_eq_map e z c F μ] at hf ⊢
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_smul (haarFactor_pos μ volume (coordinateFrame e)).ne')
  rw [integrable_smul_measure (haarFactor_pos μ volume (coordinateFrame e)).ne'
    (haarFactor_ne_top μ volume (coordinateFrame e)),
    integrable_map_measure hf' (measurable_point e z c).aemeasurable]
  exact integrable_area_iff e z c F (f ∘ point e z c)

/-- The old physical integral carries the exact Haar normalization. -/
theorem integral_riemannian :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ f : M → ℝ, AEStronglyMeasurable f ((Pointwise.riemannianMeasure I μ b).restrict
      (chartAt (EuclideanHalfSpace 2) c).source) →
      (∫ p, f p ∂((Pointwise.riemannianMeasure I μ b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source)) =
      (haarFactor μ volume (coordinateFrame e)).toReal *
        ∫ y, area F b c (point e z c y) * f (point e z c y)
          ∂(volume.restrict (planeTarget e z c)) := by
  intro g instMetric instContinuous f hf
  rw [riemannianMeasure_restrict_eq_map e z c F μ] at hf ⊢
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_smul (haarFactor_pos μ volume (coordinateFrame e)).ne')
  rw [integral_smul_measure, integral_map (measurable_point e z c).aemeasurable hf',
    integral_area e z c F, smul_eq_mul]

end SteklovLean.FullChartCenteredAreaIntegration

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.area_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.area_nonneg

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.aemeasurable_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.aemeasurable_density

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.integrable_area_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.integrable_area_iff

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.integral_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.integral_area

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.integrable_riemannian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.integrable_riemannian_iff

/-- info: 'SteklovLean.FullChartCenteredAreaIntegration.integral_riemannian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCenteredAreaIntegration.integral_riemannian
