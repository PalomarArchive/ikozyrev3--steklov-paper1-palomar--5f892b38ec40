module

public import SteklovLean.FullChartCorePhysicalTest
public import SteklovLean.RiemannianCenteredAreaIntegration
public import SteklovLean.RiemannianWeakFluxL2

@[expose] public section

/-!
# Coordinate flux against a physical core test

The intrinsic coordinate flux of an arbitrary physical covector field is
identified with its genuine action on the Riemannian gradient of a physical
test.  This is the weak-field analogue of the earlier smooth-gradient
calculation and is the bulk bridge needed by the Poisson conormal formula.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalTestFlux

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartCoreDomain FullChartCoreAreaPair
open FullChartCenteredAreaMeasure FullChartCorePhysicalTest
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceWithinApprox
open InvariantFieldChartLimits RiemannianChartFlux RiemannianWeakFluxL2
open RiemannianCenteredAreaIntegration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "D" => planeTarget e P.modelPoint c
local notation "pt" => point e P.modelPoint c
local notation "ν" => volume.restrict upperHalfPlane

/-- Pointwise contraction of the actual metric flux with the exact
coordinate derivatives of a physical test. -/
theorem flux_eq_area_covector_grad
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (f : M → ℝ)
    (φ : CoordinatePlane → ℝ)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f
        ((extChartAt I c).symm ((T).symm y)))
    {y : CoordinatePlane} (hyD : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) :
    (∑ i, ∑ j, fluxCoeff I b c i j
      ((extChartAt I c).symm ((T).symm y)) *
      gradientFieldChartReading I b c G j ((T).symm y) *
      withinPartial φ i y) =
      RiemannianChartArea.area I b c (pt y) *
        G (pt y) (ContGrad.grad I f (pt y)) := by
  have hyT : y ∈ D := core_upper_mem_target e C P hyD (open_upper_subset hyU)
  have ht := inverse_mem_target e P.modelPoint c hyT
  have hp : (extChartAt I c).symm ((T).symm y) ∈
      (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target ht
  have h := RiemannianChartFlux.covector_grad_eq I b c _ hp
    (G ((extChartAt I c).symm ((T).symm y))) f
  rw [point_eq_inverse e P.modelPoint c hyT] at ⊢
  simp_rw [hφd y hyT]
  simp only [fluxCoeff, gradientFieldChartReading, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  calc
    _ = RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm y)) *
        (∑ i, ∑ j, (chartGram I b c
          ((extChartAt I c).symm ((T).symm y)))⁻¹ i j *
          G ((extChartAt I c).symm ((T).symm y))
            (chartFrameFib I c ((extChartAt I c).symm ((T).symm y)) (b j)) *
          ChartDirectionalDerivative.D I b c i f
            ((extChartAt I c).symm ((T).symm y))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := congrArg
      (fun r : ℝ ↦ RiemannianChartArea.area I b c
        ((extChartAt I c).symm ((T).symm y)) * r) h.symm

/-- The whole centered coordinate flux integral is exactly the physical
covector-gradient pairing on the chart source. -/
theorem integral_flux_eq_physical
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) {f : M → ℝ}
    (hfS : tsupport f ⊆ P.core) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f
        ((extChartAt I c).symm ((T).symm y))) :
    (∫ y, ∑ i, ∑ j, fluxCoeff I b c i j
      ((extChartAt I c).symm ((T).symm y)) *
      gradientFieldChartReading I b c G j ((T).symm y) *
      withinPartial φ i y ∂ν) =
      ∫ q, G q (ContGrad.grad I f q)
        ∂((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
          (chartAt (EuclideanHalfSpace 2) c).source) := by
  let eg : M → ℝ := fun q ↦ G q (ContGrad.grad I f q)
  have hphysical := integral_riemannian_basisHaar e P.modelPoint c eg
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  have hup : ∀ᵐ y ∂ν, y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hupD : ∀ᵐ y ∂(volume.restrict D), y ∈ openUpperHalfPlane :=
    hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  calc
    _ = ∫ y in D, ∑ i, ∑ j, fluxCoeff I b c i j
        ((extChartAt I c).symm ((T).symm y)) *
        gradientFieldChartReading I b c G j ((T).symm y) *
        withinPartial φ i y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_upperHalfPlane hDU
      intro y hy
      simp only [partial_zero_off_target e C P hφD hy.1 hy.2,
        mul_zero, Finset.sum_const_zero]
    _ = ∫ y in D, RiemannianChartArea.area I b c (pt y) * eg (pt y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c), hupD]
        with y hyT hyU
      by_cases hyD : y ∈ domain e C P
      · exact flux_eq_area_covector_grad e C P G f φ hφd hyD hyU
      · have hnot : y ∉ tsupport φ := fun hy ↦ hyD (hφD hy)
        have he : φ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hφ0 (i : Fin 2) : withinPartial φ i y = 0 := by
          simp [withinPartial, he.fderivWithin_eq_of_nhds]
        have hg0 : ContGrad.grad I f (pt y) = 0 := by
          apply ContGrad.grad_eq_zero_of_notMem_tsupport I
          intro hp
          have hread := reading_mem_domain e C P (hfS hp)
          rw [point_eq_inverse e P.modelPoint c hyT,
            (extChartAt I c).right_inv (inverse_mem_target e P.modelPoint c hyT),
            Homeomorph.apply_symm_apply] at hread
          exact hyD hread
        simp only [hφ0, mul_zero, Finset.sum_const_zero, eg, hg0, map_zero]
    _ = _ := hphysical.symm

/-- Coordinate integrability of the exact flux transfers to integrability
of the physical covector-gradient pairing on the chart source. -/
theorem integrable_physical_of_flux
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) {f : M → ℝ}
    (hfS : tsupport f ⊆ P.core) {φ : CoordinatePlane → ℝ}
    (hφD : tsupport φ ⊆ domain e C P)
    (hφd : ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
      ChartDirectionalDerivative.D I b c i f
        ((extChartAt I c).symm ((T).symm y)))
    (hflux : Integrable (fun y ↦ ∑ i, ∑ j, fluxCoeff I b c i j
      ((extChartAt I c).symm ((T).symm y)) *
      gradientFieldChartReading I b c G j ((T).symm y) *
      withinPartial φ i y) ν) :
    Integrable (fun q ↦ G q (ContGrad.grad I f q))
      ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b).restrict
        (chartAt (EuclideanHalfSpace 2) c).source) := by
  let eg : M → ℝ := fun q ↦ G q (ContGrad.grad I f q)
  let raw : CoordinatePlane → ℝ := fun y ↦ ∑ i, ∑ j, fluxCoeff I b c i j
    ((extChartAt I c).symm ((T).symm y)) *
    gradientFieldChartReading I b c G j ((T).symm y) *
    withinPartial φ i y
  have hDU : D ⊆ upperHalfPlane := planeTarget_subset_upper e C P
  have hrawD : Integrable raw (volume.restrict D) :=
    hflux.mono_measure (Measure.restrict_mono hDU le_rfl)
  have hup : ∀ᵐ y ∂ν, y ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  have hupD : ∀ᵐ y ∂(volume.restrict D), y ∈ openUpperHalfPlane :=
    hup.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
  have heq : raw =ᵐ[volume.restrict D]
      (fun y ↦ RiemannianChartArea.area I b c (pt y) * eg (pt y)) := by
    filter_upwards [ae_restrict_mem (measurableSet_planeTarget e P.modelPoint c), hupD]
      with y hyT hyU
    by_cases hyD : y ∈ domain e C P
    · exact flux_eq_area_covector_grad e C P G f φ hφd hyD hyU
    · have hnot : y ∉ tsupport φ := fun hy ↦ hyD (hφD hy)
      have he : φ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hφ0 (i : Fin 2) : withinPartial φ i y = 0 := by
        simp [withinPartial, he.fderivWithin_eq_of_nhds]
      have hg0 : ContGrad.grad I f (pt y) = 0 := by
        apply ContGrad.grad_eq_zero_of_notMem_tsupport I
        intro hp
        have hread := reading_mem_domain e C P (hfS hp)
        rw [point_eq_inverse e P.modelPoint c hyT,
          (extChartAt I c).right_inv (inverse_mem_target e P.modelPoint c hyT),
          Homeomorph.apply_symm_apply] at hread
        exact hyD hread
      simp only [raw, hφ0, mul_zero, Finset.sum_const_zero, eg, hg0, map_zero]
  have harea : Integrable
      (fun y ↦ RiemannianChartArea.area I b c (pt y) * eg (pt y))
      (volume.restrict D) := hrawD.congr heq
  apply (integrable_riemannian_basisHaar_iff e P.modelPoint c eg).mpr
  apply (integrable_area_iff e P.modelPoint c (fun y ↦ eg (pt y))).mpr
  exact harea

end SteklovLean.RiemannianPhysicalTestFlux

/-- info: 'SteklovLean.RiemannianPhysicalTestFlux.flux_eq_area_covector_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalTestFlux.flux_eq_area_covector_grad

/-- info: 'SteklovLean.RiemannianPhysicalTestFlux.integral_flux_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalTestFlux.integral_flux_eq_physical

/-- info: 'SteklovLean.RiemannianPhysicalTestFlux.integrable_physical_of_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalTestFlux.integrable_physical_of_flux
