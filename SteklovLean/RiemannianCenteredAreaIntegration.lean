module

public import SteklovLean.RiemannianCenteredAreaMeasure
public import SteklovLean.FullChartCenteredSourceEquiv

@[expose] public section

/-! # Intrinsic area integrals in centered boundary coordinates -/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCenteredAreaIntegration

open FullChartCenteredAreaMeasure FullChartAffineWeakJet
open AffineHaarWeakTransport
open RiemannianCenteredAreaMeasure RiemannianChartArea
open HalfSpaceW22Extension
open FullChartCenteredSourceEquiv

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "D" => planeTarget e z c
local notation "p" => point e z c

 theorem area_nonneg (y : CoordinatePlane) : 0 ≤ area I b c (p y) :=
  Real.sqrt_nonneg _

/-- The centered intrinsic area density is measurable on the genuine target. -/
theorem aemeasurable_density :
    AEMeasurable (fun y ↦ ENNReal.ofReal (area I b c (p y)))
      (volume.restrict D) := by
  have hm : Measurable (fun y ↦ riemannianChartDensity I b c ((T).symm y)) :=
    (measurable_riemannianChartDensity I b c).comp (T).symm.continuous.measurable
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem (measurableSet_planeTarget e z c)] with y hy
  exact density_eq_area e z c hy

/-- Integrability under centered intrinsic area is weighted coordinate
integrability. -/
theorem integrable_area_iff (f : CoordinatePlane → ℝ) :
    Integrable f (RiemannianCenteredAreaMeasure.areaMeasure e z c) ↔
      Integrable (fun y ↦ area I b c (p y) * f y) (volume.restrict D) := by
  rw [RiemannianCenteredAreaMeasure.areaMeasure,
    integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_density e z c) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (area_nonneg e z c _), smul_eq_mul]

/-- Exact centered intrinsic area integral. -/
theorem integral_area (f : CoordinatePlane → ℝ) :
    (∫ y, f y ∂RiemannianCenteredAreaMeasure.areaMeasure e z c) =
      ∫ y, area I b c (p y) * f y ∂(volume.restrict D) := by
  rw [RiemannianCenteredAreaMeasure.areaMeasure,
    integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_density e z c) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (area_nonneg e z c _), smul_eq_mul]

/-- The canonical physical Riemannian integral is exactly its centered
area-weighted chart integral. -/
theorem integral_riemannian_basisHaar (f : M → ℝ) :
    (∫ q, f q ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
      (chartAt (EuclideanHalfSpace 2) c).source)) =
      ∫ y, area I b c (p y) * f (p y) ∂(volume.restrict D) := by
  rw [RiemannianCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict e z c]
  have hD : ∀ᵐ y ∂RiemannianCenteredAreaMeasure.areaMeasure e z c, y ∈ D :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_planeTarget e z c))
  rw [integral_map_point e z c _ hD f,
    RiemannianCenteredAreaIntegration.integral_area e z c]

/-- Physical integrability in a chart source is equivalent to integrability
of the centered coordinate reading against intrinsic area. -/
theorem integrable_riemannian_basisHaar_iff (f : M → ℝ) :
    Integrable f ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
      (chartAt (EuclideanHalfSpace 2) c).source) ↔
    Integrable (fun y ↦ f (p y))
      (RiemannianCenteredAreaMeasure.areaMeasure e z c) := by
  rw [RiemannianCenteredAreaMeasure.riemannianMeasure_basisHaar_restrict e z c]
  have hD : ∀ᵐ y ∂RiemannianCenteredAreaMeasure.areaMeasure e z c, y ∈ D :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (measurableSet_planeTarget e z c))
  exact integrable_map_point_iff e z c _ hD f

end SteklovLean.RiemannianCenteredAreaIntegration

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianCenteredAreaIntegration.integral_riemannian_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredAreaIntegration.integral_riemannian_basisHaar

/-- info: 'SteklovLean.RiemannianCenteredAreaIntegration.integrable_riemannian_basisHaar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredAreaIntegration.integrable_riemannian_basisHaar_iff
