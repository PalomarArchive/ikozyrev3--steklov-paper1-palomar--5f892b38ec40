module

public import SteklovLean.FullChartIntrinsicCoreDomain
public import SteklovLean.RiemannianSmoothChartFlux
public import SteklovLean.HalfSpacePlateauJetMultiplier
public import SteklovLean.CenteredChartSecondDerivative

@[expose] public section

/-! # The intrinsic Laplacian in a physical boundary-chart core

The localized coefficient/jet divergence from the one-sided Green formula
is identified pointwise with area density times the intrinsic Laplacian on
the open unit-cutoff domain.  No immersion is used.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicCoreLaplacian

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain
open FullChartIntrinsicC1FluxCoefficients FullChartIntrinsicCoreDomain
open FullChartSmoothBoundaryScalar FullChartPlateauJetMultiplier
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpacePlateauJetMultiplier RiemannianChartFlux ClosableManifold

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
local notation "A" => coefficient e C P

/-- The first one-sided derivative of the localized scalar is the ordinary
chart derivative on the open unit-cutoff core. -/
theorem withinFirst_scalar_eq_chart
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) (j : Fin 2) :
    withinPartial (scalar e C P f) j y =
      fderiv ℝ (chartRep I c f) ((T).symm y) (b j) := by
  have hjet := classicalJet_scalar_eq_chartRep_on_domain e C P f hy hyU
  have hw := withinJet_eq_classicalJet_of_pos
    (f := scalar e C P f) hyU
  have hchart : ContDiffAt ℝ 2 (chartRep I c f) ((T).symm y) :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
      hf.contMDiffOn ⟨inverse_mem_chartU e C P hy hyU, mem_univ _⟩
  have hT : HasFDerivAt ((T).symm : CoordinatePlane → E)
      (coordinateFrame e).symm.toContinuousLinearMap y := by
    change HasFDerivAt (fun x ↦ (coordinateFrame e).symm
      (x - (-coordinateFrame e P.modelPoint))) _ y
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (coordinateFrame e).symm.hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (-coordinateFrame e P.modelPoint))
  have hc := fderiv_comp y (hchart.differentiableAt (by norm_num))
    hT.differentiableAt
  have haxis : (coordinateFrame e).symm (coordinateAxis j) = b j := by
    apply (coordinateFrame e).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]
  have hfirst :
      (classicalJet (chartRep I c f ∘ (T).symm) y).first j =
        fderiv ℝ (chartRep I c f) ((T).symm y) (b j) := by
    change fderiv ℝ (chartRep I c f ∘ (T).symm) y (coordinateAxis j) = _
    rw [hc, hT.fderiv, ContinuousLinearMap.comp_apply]
    exact congrArg
      (fun v : E ↦ fderiv ℝ (chartRep I c f) ((T).symm y) v) haxis
  rw [← hfirst, ← hjet]
  exact congrArg (fun q : PlaneScalarJet ↦ q.first j) hw

/-- The ordered second one-sided derivative is the corresponding ordinary
second chart derivative on the same core. -/
theorem withinSecond_scalar_eq_chart
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) (j i : Fin 2) :
    withinPartial (withinPartial (scalar e C P f) j) i y =
      fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c f) z (b j))
        ((T).symm y) (b i) := by
  have hjet := classicalJet_scalar_eq_chartRep_on_domain e C P f hy hyU
  have hw := withinJet_eq_classicalJet_of_pos
    (f := scalar e C P f) hyU
  have hchart : ContDiffAt ℝ 2 (chartRep I c f) ((T).symm y) :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
      hf.contMDiffOn ⟨inverse_mem_chartU e C P hy hyU, mem_univ _⟩
  have hsecond := CenteredChartSecondDerivative.classicalJet_second_comp_centeredAffine
    e P.modelPoint ((T).symm y) (chartRep I c f) hchart j i
  have hTy : T ((T).symm y) = y := (T).apply_symm_apply y
  rw [hTy] at hsecond
  calc
    withinPartial (withinPartial (scalar e C P f) j) i y =
        (withinJet (scalar e C P f) y).second j i := rfl
    _ = (classicalJet (scalar e C P f) y).second j i :=
      congrArg (fun q : PlaneScalarJet ↦ q.second j i) hw
    _ = (classicalJet (chartRep I c f ∘ (T).symm) y).second j i :=
      congrArg (fun q : PlaneScalarJet ↦ q.second j i) hjet
    _ = _ := hsecond.symm

/-- The bulk appearing in localized intrinsic Green is exactly the physical
area density times the intrinsic Laplacian on the open core. -/
theorem bulk_eq_area_mul_laplacian
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) :
    (∑ i, ∑ j,
      (A i j y * withinPartial (withinPartial (scalar e C P f) j) i y +
        withinPartial (A i j) i y * withinPartial (scalar e C P f) j y)) =
      RiemannianChartArea.area I b c
          ((extChartAt I c).symm ((T).symm y)) *
        RiemannianSmoothChartFlux.laplacianField I f
          ((extChartAt I c).symm ((T).symm y)) := by
  let z := (T).symm y
  have hzU : z ∈ chartU I c := inverse_mem_chartU e C P hy hyU
  have hdiv := RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace
    I b c hf hzU
  have hchart : ContDiffAt ℝ 2 (chartRep I c f) z :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
      hf.contMDiffOn ⟨hzU, mem_univ _⟩
  have hd (j : Fin 2) : DifferentiableAt ℝ
      (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z :=
    (hchart.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.clm_apply (differentiableAt_const _)
  have hA (i j : Fin 2) :=
    (((RiemannianFluxRegularity.regular I b c i j).mono
      (chartU_subset_target I c)).contDiffAt
      ((isOpen_chartU I c).mem_nhds hzU)).differentiableAt (by norm_num)
  have hprod (i : Fin 2) :
      fderiv ℝ (RiemannianSmoothChartFlux.flux I b c f i) z (b i) =
        ∑ j, (fderiv ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) z (b i) *
            fderiv ℝ (chartRep I c f) z (b j) +
          fluxCoeff I b c i j ((extChartAt I c).symm z) *
            fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z (b i)) := by
    unfold RiemannianSmoothChartFlux.flux
    have hs := fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ (hA i j).mul (hd j))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hs
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul (hA i j) (hd j)]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  rw [← hdiv]
  simp_rw [hprod, coefficient_eq e C P hy,
    withinPartial_coefficient e C P hy hyU,
    withinFirst_scalar_eq_chart e C P hf hy hyU,
    withinSecond_scalar_eq_chart e C P hf hy hyU]
  dsimp only [z]
  simp only [Fin.sum_univ_two]
  ring

end SteklovLean.FullChartIntrinsicCoreLaplacian

/-! Axiom audit. -/

/-- info: 'SteklovLean.FullChartIntrinsicCoreLaplacian.bulk_eq_area_mul_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicCoreLaplacian.bulk_eq_area_mul_laplacian
