module

public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.CompatibleInteriorTargetWeak
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-! # The genuine weak derivatives of geometric flux on the original carrier
The original compatible weak scalar, covector and Hessian provide all local
Sobolev hypotheses. The area-weighted inverse metric supplies the C1 multiplier.
No weak divergence equation or smooth approximation of the input is assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.CompatibleWeakFlux
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold CompatibleInteriorCanonicalReadings
open ImmersionMetricDerivatives ImmersionFluxDerivatives ImmersionChartFluxCalculus
open InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)
  (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)

/-- The actual inverse-metric flux acts on the original intrinsic weak covector. -/
def flux (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) * first I μ b F rho δ hE C c u j z

/-- The candidate derivative is the ordinary C1 Leibniz expression with the old weak second reading. -/
def fluxDerivative (i : Fin 2) (z : E) : ℝ :=
  ∑ j, (fluxCoeff F b c i j ((extChartAt I c).symm z) * second I μ b F rho δ hE C c u j i z +
    first I μ b F rho δ hE C c u j z *
      fderiv ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) z (b i))

/-- Both flux and its derived weak derivative are locally L2 on the original open chart. -/
theorem weak_flux (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 μ (flux I μ b F rho δ hE C c u i)
      (fluxDerivative I μ b F rho δ hE C c u i) (b i) (chartU I c) := by
  have H (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (first I μ b F rho δ hE C c u j) (second I μ b F rho δ hE C c u j i)
      (b i) (chartU I c) := by
    have h := CompatibleInteriorTargetWeak.weak_second_on_chart I μ b F rho δ hE C c u
      hrho hpos j i
    exact ⟨h.1.2, fun K hK hKU ↦ ⟨(h.2 K hK hKU).2.1, (h.2 K hK hKU).2.2⟩⟩
  have Hmul (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn (H j) (isOpen_chartU I c)
    (contDiffOn_fluxCoeff F b c i j)
  apply ((Hmul 0).add (Hmul 1)).congr_on
  · intro z _
    simp only [flux, Fin.sum_univ_two, Function.comp_apply]
  · intro z _
    simp only [fluxDerivative, Fin.sum_univ_two, Function.comp_apply]

/-- The old raw second reading consists of its intrinsic Hessian and the actual Levi correction. -/
theorem second_eq_hessian_add {z : E} (hz : z ∈ chartU I c) (j i : Fin 2) :
    second I μ b F rho δ hE C c u j i z =
      (InvariantWeakW22T.raw I μ b u.1).hessian ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) (b j))
        (chartFrameFib I c ((extChartAt I c).symm z) (b i)) +
      ∑ k, gamma F b c k j i ((extChartAt I c).symm z) * first I μ b F rho δ hE C c u k z := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  unfold second
  dsimp only
  congr 1
  simp only [chartFrameFib, chartFrame_eq_symmL I hp]
  let L : E →ₗ[ℝ] ℝ := ((InvariantWeakW22T.raw I μ b u.1).gradient
    ((extChartAt I c).symm z)).toLinearMap.comp
      ((trivializationAt E (TangentSpace I) c).symmL ℝ ((extChartAt I c).symm z)).toLinearMap
  change L (inducedLeviChristoffel F c ((extChartAt I c).symm z) (b j) (b i)) = _
  conv_lhs => rw [← b.sum_repr (inducedLeviChristoffel F c ((extChartAt I c).symm z) (b j) (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply, gamma, first, chartFrameFib,
    chartFrame_eq_symmL I hp]
  rfl

/-- The sum of the proved weak flux derivatives is exactly the original Hessian contraction.
The reversed order of raw second derivatives is handled by symmetry of the metric inverse. -/
theorem sum_fluxDerivative {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fluxDerivative I μ b F rho δ hE C c u i z) =
      ∑ i, ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
        (InvariantWeakW22T.raw I μ b u.1).hessian ((extChartAt I c).symm z)
          (chartFrameFib I c ((extChartAt I c).symm z) (b i))
          (chartFrameFib I c ((extChartAt I c).symm z) (b j)) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  have hd0 := divergence_fluxCoeff_interior F b c hz 0
  have hd1 := divergence_fluxCoeff_interior F b c hz 1
  simp only [fluxDerivative, second_eq_hessian_add I μ b F rho δ hE C c u hz,
    Fin.sum_univ_two, fluxCoeff_symm F b c _ hp 1 0,
    gamma_symm F b c _ hp 0 1 0, gamma_symm F b c _ hp 1 1 0] at hd0 hd1 ⊢
  linear_combination (first I μ b F rho δ hE C c u 0 z) * hd0 +
    (first I μ b F rho δ hE C c u 1 z) * hd1

variable (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
  {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
  (hφU : tsupport φ ⊆ chartU I c)

include hrho hpos hφ hφc hφU

/-- Both row pairings with a compact C1 test have actual integrability. -/
theorem integrable_row_pairings (i : Fin 2) :
    Integrable (fun z ↦ flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i)) μ ∧
      Integrable (fun z ↦ fluxDerivative I μ b F rho δ hE C c u i z * φ z) μ := by
  have H := (weak_flux I μ b F rho δ hE C c u hrho hpos i).2 (tsupport φ) hφc hφU
  exact ⟨WeakC1Tests.integrable_mul_fderiv_test (b i) H.1 hφ hφc Subset.rfl,
    integrable_mul_test_of_memLp_restrict H.2 hφ.continuous hφc Subset.rfl⟩

/-- The full flux/test and divergence/test pairings are integrable in the original chart measure. -/
theorem integrable_pairings :
    Integrable (fun z ↦ ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i)) μ ∧
      Integrable (fun z ↦ (∑ i, fluxDerivative I μ b F rho δ hE C c u i z) * φ z) μ := by
  have h0 := integrable_row_pairings I μ b F rho δ hE C c u hrho hpos hφ hφc hφU 0
  have h1 := integrable_row_pairings I μ b F rho δ hE C c u hrho hpos hφ hφc hφU 1
  constructor
  · apply (h0.1.add h1.1).congr
    exact Eventually.of_forall fun z ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]
  · apply (h0.2.add h1.2).congr
    exact Eventually.of_forall fun z ↦ by simp only [Fin.sum_univ_two, Pi.add_apply, add_mul]

/-- Genuine weak divergence against every compact C1 test on the original chartU. -/
theorem integral_flux :
    (∫ z, ∑ i, flux I μ b F rho δ hE C c u i z * fderiv ℝ φ z (b i) ∂μ) =
      -(∫ z, (∑ i, fluxDerivative I μ b F rho δ hE C c u i z) * φ z ∂μ) := by
  have H (i : Fin 2) := WeakC1Tests.weak_identity
    (weak_flux I μ b F rho δ hE C c u hrho hpos i) (isOpen_chartU I c) hφ hφc hφU
  have h0 := integrable_row_pairings I μ b F rho δ hE C c u hrho hpos hφ hφc hφU 0
  have h1 := integrable_row_pairings I μ b F rho δ hE C c u hrho hpos hφ hφc hφU 1
  simp only [Fin.sum_univ_two, add_mul]
  rw [integral_add h0.1 h1.1, integral_add h0.2 h1.2, H 0, H 1]
  ring

end SteklovLean.CompatibleWeakFlux

/-- info: 'SteklovLean.CompatibleWeakFlux.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.flux

/-- info: 'SteklovLean.CompatibleWeakFlux.fluxDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.fluxDerivative

/-- info: 'SteklovLean.CompatibleWeakFlux.weak_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.weak_flux

/-- info: 'SteklovLean.CompatibleWeakFlux.second_eq_hessian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.second_eq_hessian_add

/-- info: 'SteklovLean.CompatibleWeakFlux.sum_fluxDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.sum_fluxDerivative

/-- info: 'SteklovLean.CompatibleWeakFlux.integrable_row_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.integrable_row_pairings

/-- info: 'SteklovLean.CompatibleWeakFlux.integrable_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.integrable_pairings

/-- info: 'SteklovLean.CompatibleWeakFlux.integral_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakFlux.integral_flux
