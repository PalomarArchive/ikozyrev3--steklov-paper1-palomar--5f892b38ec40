module

public import SteklovLean.FullChartCenteredAreaIntegration
public import SteklovLean.FullChartCoreDomain

@[expose] public section

/-! # Local core pairings against the original induced area
The old closed-half-plane integrals restrict to the actual chart target
because the supported test and its derivatives vanish elsewhere. The area
is the original Gram area, and the energy is the actual inverse-metric pairing.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartCoreAreaPair
open FullChartCenteredAreaMeasure FullChartCenteredAreaIntegration FullChartCoreDomain
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open ImmersionCoordinates ImmersionChartFlux ImmersionFluxDerivatives

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "c" => C.centres P.chartIndex

local notation "D" => planeTarget e P.modelPoint c

/-- The old full target, centered at its boundary point, lies in the physical half-plane. -/
theorem planeTarget_subset_upper : D ⊆ upperHalfPlane := by
  rintro y ⟨v, hv, rfl⟩
  have hr : v ∈ range I := extChartAt_target_subset_range c hv
  rw [ModelWithCorners.transContinuousLinearEquiv_range] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  rw [range_modelWithCornersEuclideanHalfSpace] at hw
  change 0 ≤ w 0 at hw
  have hz0 : coordinateFrame e P.modelPoint 0 = 0 :=
    coordinate_zero_of_model_boundary e P.modelPoint P.modelPoint_mem_frontier
  change 0 ≤ (T (e w)) 0
  change 0 ≤ coordinateFrame e (e w) 0 + -(coordinateFrame e P.modelPoint 0)
  rw [hz0, neg_zero, add_zero]
  simpa only [coordinateFrame, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, modelCoordinateEquiv_apply] using hw

/-- The actual unit domain inside the physical half-plane is in the original target. -/
theorem core_upper_mem_target {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ upperHalfPlane) : y ∈ D :=
  ⟨(T).symm y, P.buffer_subset_target (inverse_mem_buffer e C P hy hyU),
    Homeomorph.apply_symm_apply T y⟩

/-- The test vanishes at every physical point outside the actual chart target. -/
theorem test_zero_off_target {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    {y : CoordinatePlane} (hyU : y ∈ upperHalfPlane) (hyD : y ∉ D) : φ y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hyD (core_upper_mem_target e C P (hφD h) hyU))

/-- All test derivatives also vanish there, by the open zero germ. -/
theorem partial_zero_off_target {φ : CoordinatePlane → ℝ} (hφD : tsupport φ ⊆ domain e C P)
    {y : CoordinatePlane} (hyU : y ∈ upperHalfPlane) (hyD : y ∉ D) (i : Fin 2) :
    withinPartial φ i y = 0 := by
  have he : φ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp
    (fun h ↦ hyD (core_upper_mem_target e C P (hφD h) hyU))
  simp [withinPartial, he.fderivWithin_eq_of_nhds]

variable (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
local notation "b" => halfSpaceBasis e
local notation "p" => point e P.modelPoint c
local notation "A" => areaMeasure e P.modelPoint c F

/-- An integrable old bulk pairing is the literal physical-function reading
integrated against the proved induced area measure. -/
theorem bulk_pair (f : M → ℝ) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P)
    (hi : Integrable (fun y ↦ area F b c ((extChartAt I c).symm ((T).symm y)) *
      f ((extChartAt I c).symm ((T).symm y)) * φ y) (volume.restrict upperHalfPlane)) :
    Integrable (fun y ↦ f (p y) * φ y) A ∧
      (∫ y, area F b c ((extChartAt I c).symm ((T).symm y)) *
        f ((extChartAt I c).symm ((T).symm y)) * φ y ∂(volume.restrict upperHalfPlane)) =
        ∫ y, f (p y) * φ y ∂A := by
  have hDU := planeTarget_subset_upper e C P
  have he : (fun y ↦ area F b c ((extChartAt I c).symm ((T).symm y)) *
      f ((extChartAt I c).symm ((T).symm y)) * φ y) =ᵐ[volume.restrict D]
      (fun y ↦ area F b c (p y) * (f (p y) * φ y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c)] with y hy
    rw [point_eq_inverse e P.modelPoint c hy, mul_assoc]
  have hr := hi.mono_measure (Measure.restrict_mono hDU le_rfl)
  refine ⟨(integrable_area_iff e P.modelPoint c F _).mpr (hr.congr he), ?_⟩
  rw [integral_area e P.modelPoint c F]
  calc
    _ = ∫ y in D, area F b c ((extChartAt I c).symm ((T).symm y)) *
        f ((extChartAt I c).symm ((T).symm y)) * φ y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_upperHalfPlane hDU
      intro y hy
      rw [test_zero_off_target e C P hφD hy.1 hy.2, mul_zero]
    _ = _ := integral_congr_ae he

/-- The actual inverse Gram pairing of coordinate covector readings and the test derivative. -/
def energyDensity (g : Fin 2 → E → ℝ) (φ : CoordinatePlane → ℝ) (y : CoordinatePlane) : ℝ :=
  ∑ i, ∑ j, (gram F b c (p y))⁻¹ i j * g j ((T).symm y) * withinPartial φ i y

/-- An integrable original flux pairing equals the true inverse-metric energy
integrated against induced area, without division by a possibly zero density. -/
theorem energy_pair (g : Fin 2 → E → ℝ) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P)
    (hi : Integrable (fun y ↦ ∑ i, (∑ j,
      fluxCoeff F b c i j ((extChartAt I c).symm ((T).symm y)) * g j ((T).symm y)) *
        withinPartial φ i y) (volume.restrict upperHalfPlane)) :
    Integrable (energyDensity e C P F g φ) A ∧
      (∫ y, ∑ i, (∑ j, fluxCoeff F b c i j ((extChartAt I c).symm ((T).symm y)) *
        g j ((T).symm y)) * withinPartial φ i y ∂(volume.restrict upperHalfPlane)) =
        ∫ y, energyDensity e C P F g φ y ∂A := by
  have hDU := planeTarget_subset_upper e C P
  have he : (fun y ↦ ∑ i, (∑ j,
      fluxCoeff F b c i j ((extChartAt I c).symm ((T).symm y)) * g j ((T).symm y)) *
        withinPartial φ i y) =ᵐ[volume.restrict D]
      (fun y ↦ area F b c (p y) * energyDensity e C P F g φ y) := by
    filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c)] with y hy
    rw [energyDensity, point_eq_inverse e P.modelPoint c hy]
    simp only [fluxCoeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hr := hi.mono_measure (Measure.restrict_mono hDU le_rfl)
  refine ⟨(integrable_area_iff e P.modelPoint c F _).mpr (hr.congr he), ?_⟩
  rw [integral_area e P.modelPoint c F]
  calc
    _ = ∫ y in D, ∑ i, (∑ j,
        fluxCoeff F b c i j ((extChartAt I c).symm ((T).symm y)) * g j ((T).symm y)) *
          withinPartial φ i y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_upperHalfPlane hDU
      intro y hy
      simp only [partial_zero_off_target e C P hφD hy.1 hy.2, mul_zero, Finset.sum_const_zero]
    _ = _ := integral_congr_ae he

end SteklovLean.FullChartCoreAreaPair

/-- info: 'SteklovLean.FullChartCoreAreaPair.planeTarget_subset_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.planeTarget_subset_upper

/-- info: 'SteklovLean.FullChartCoreAreaPair.core_upper_mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.core_upper_mem_target

/-- info: 'SteklovLean.FullChartCoreAreaPair.test_zero_off_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.test_zero_off_target

/-- info: 'SteklovLean.FullChartCoreAreaPair.partial_zero_off_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.partial_zero_off_target

/-- info: 'SteklovLean.FullChartCoreAreaPair.bulk_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.bulk_pair

/-- info: 'SteklovLean.FullChartCoreAreaPair.energyDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.energyDensity

/-- info: 'SteklovLean.FullChartCoreAreaPair.energy_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreAreaPair.energy_pair
