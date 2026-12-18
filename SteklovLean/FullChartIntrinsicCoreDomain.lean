module

public import SteklovLean.FullChartCoreDomain
public import SteklovLean.FullChartIntrinsicC1FluxCoefficients
public import SteklovLean.FullChartPlateauJetMultiplier

@[expose] public section

/-! # Intrinsic flux coefficients on the unit-cutoff core

On the open centered domain where the patch cutoff has germ one, the
localized coefficients of an arbitrary intrinsic metric and their first
within derivatives are exactly the unlocalized chart coefficients.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartIntrinsicCoreDomain

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain
open FullChartIntrinsicC1FluxCoefficients
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open RiemannianChartFlux ClosableManifold
open FullChartPlateauJetMultiplier

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)

/-- The intrinsic localized coefficient is the raw metric coefficient on
the entire open unit-cutoff domain. -/
theorem coefficient_eq {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (i j : Fin 2) :
    coefficient e C P i j y =
      fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm y)) := by
  change P.cutoff ((T).symm y) * _ = _
  rw [show P.cutoff ((T).symm y) = 1 from
    ((mem_domain_iff e C P).mp hy).self_of_nhds, one_mul]

/-- The coefficient equality holds as an ambient germ. -/
theorem coefficient_eventuallyEq {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (i j : Fin 2) :
    coefficient e C P i j =ᶠ[𝓝 y]
      (fun z ↦ fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm z))) := by
  filter_upwards [(isOpen_domain e C P).mem_nhds hy] with z hz
  exact coefficient_eq e C P hz i j

/-- On the whole physical interior of the unit-cutoff domain, localization
does not change the complete ordinary two-jet of a manifold scalar. -/
theorem classicalJet_scalar_eq_chartRep_on_domain
    (f : M → ℝ) {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) :
    classicalJet (FullChartSmoothBoundaryScalar.scalar e C P f) y =
      classicalJet (chartRep I c f ∘ (T).symm) y := by
  have hzU := inverse_mem_chartU e C P hy hyU
  have hT : Tendsto ((T).symm : CoordinatePlane → E) (𝓝 y) (𝓝 ((T).symm y)) :=
    (T).symm.continuous.continuousAt
  have hcut : (fun w ↦ P.cutoff ((T).symm w)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
    ((mem_domain_iff e C P).mp hy).comp_tendsto hT
  have hchartU : chartU I c ∈ 𝓝 ((T).symm y) :=
    (isOpen_chartU I c).mem_nhds hzU
  have he : FullChartSmoothBoundaryScalar.scalar e C P f =ᶠ[𝓝 y]
      (chartRep I c f ∘ (T).symm) := by
    filter_upwards [hcut, hT.eventually hchartU] with w hw hwU
    change P.cutoff ((T).symm w) * f ((extChartAt I c).symm ((T).symm w)) = _
    rw [hw, one_mul]
    exact (ChartBridge.chartRep_eq_of_mem' I c f hwU).symm
  apply PlaneScalarJet.ext
  · exact he.self_of_nhds
  · funext i
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      he.fderiv_eq
  · funext i j
    have hfirst : (fun w ↦ fderiv ℝ
        (FullChartSmoothBoundaryScalar.scalar e C P f) w (coordinateAxis i)) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ (chartRep I c f ∘ (T).symm) w (coordinateAxis i) := by
      filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
      rw [hw]
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis j))
      hfirst.fderiv_eq

/-- On the physical interior the derivative of the localized intrinsic
coefficient is the ordinary derivative of the raw chart coefficient. -/
theorem withinPartial_coefficient {y : CoordinatePlane}
    (hy : y ∈ domain e C P) (hyU : y ∈ openUpperHalfPlane)
    (i j k : Fin 2) :
    withinPartial (coefficient e C P j k) i y =
      fderiv ℝ ((fluxCoeff I b c j k) ∘ (extChartAt I c).symm)
        ((T).symm y) (b i) := by
  have hzU := inverse_mem_chartU e C P hy hyU
  have hc := RiemannianFluxRegularity.regular I b c j k
  have ht : (extChartAt I c).target ∈ 𝓝 ((T).symm y) :=
    mem_of_superset ((isOpen_chartU I c).mem_nhds hzU) (chartU_subset_target I c)
  have hf := (hc.contDiffAt ht).differentiableAt one_ne_zero
  have hT : HasFDerivAt ((T).symm : CoordinatePlane → E)
      (coordinateFrame e).symm.toContinuousLinearMap y := by
    change HasFDerivAt (fun x ↦ (coordinateFrame e).symm
      (x - (-coordinateFrame e P.modelPoint))) _ y
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (coordinateFrame e).symm.hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (-coordinateFrame e P.modelPoint))
  rw [withinPartial, fderivWithin_of_mem_nhds (upper_mem_nhds hyU),
    (coefficient_eventuallyEq e C P hy j k).fderiv_eq]
  change fderiv ℝ (((fluxCoeff I b c j k) ∘ (extChartAt I c).symm) ∘ (T).symm)
    y (coordinateAxis i) = _
  rw [fderiv_comp y hf hT.differentiableAt, hT.fderiv,
    ContinuousLinearMap.comp_apply]
  congr 1
  apply (coordinateFrame e).injective
  change (coordinateFrame e) ((coordinateFrame e).symm (coordinateAxis i)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]

end SteklovLean.FullChartIntrinsicCoreDomain

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicCoreDomain.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreDomain.coefficient_eq

/-- info: 'SteklovLean.FullChartIntrinsicCoreDomain.classicalJet_scalar_eq_chartRep_on_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreDomain.classicalJet_scalar_eq_chartRep_on_domain

/-- info: 'SteklovLean.FullChartIntrinsicCoreDomain.withinPartial_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreDomain.withinPartial_coefficient
