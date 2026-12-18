module

public import SteklovLean.RiemannianCompatibleInteriorTargetWeak
public import SteklovLean.RiemannianFluxDerivatives
public import SteklovLean.WeakC1Multiplier
public import SteklovLean.IntrinsicChartNorm
public import SteklovLean.RiemannianModelFluxEquation
public import SteklovLean.RiemannianCoordinateLoadL2

@[expose] public section

/-!
# Intrinsic weak derivatives of the Riemannian coordinate flux

This is the immersion-free weak-flux identity for a compatible intrinsic
weak-W²,² carrier.  The genuine target-chart weak second derivatives are
multiplied by the actual area-weighted inverse metric.  Differentiating the
coefficients and using the intrinsic Christoffel identity cancels every
first-order connection term, leaving the metric contraction of the retained
covariant Hessian.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal

namespace SteklovLean.RiemannianCompatibleWeakFlux

open GenuineWeakW22 InvariantWeakW22 WeakDeriv ClosableManifold
open RiemannianCompatibleInteriorCanonicalReadings
open RiemannianCompatibleInteriorTargetWeak
open RiemannianChartFlux RiemannianFluxDerivatives
open RiemannianMetricChristoffel RiemannianChristoffelIdentification
open IntrinsicHessianTrace RiemannianGradient RiemannianChartArea

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)
  (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I))

/-- The actual intrinsic inverse-metric flux of the canonical weak covector
in an arbitrary interior chart. -/
def flux (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
    first I μ b rho δ hE C c u j z

/-- The weak derivative supplied by the ordinary C¹ Leibniz rule. -/
def fluxDerivative (i : Fin 2) (z : E) : ℝ :=
  ∑ j, (fluxCoeff I b c i j ((extChartAt I c).symm z) *
      second I μ b rho δ hE C c u j i z +
    first I μ b rho δ hE C c u j z *
      fderiv ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) z (b i))

/-- Each intrinsic flux row has the displayed genuine weak derivative and
compact-local L² control on the chart test domain. -/
theorem weak_flux (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 μ (flux I μ b rho δ hE C c u i)
      (fluxDerivative I μ b rho δ hE C c u i) (b i) (chartU I c) := by
  have H (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (first I μ b rho δ hE C c u j)
      (second I μ b rho δ hE C c u j i) (b i) (chartU I c) := by
    have h := weak_second_on_chart I μ b rho δ hE C c u hrho hpos j i
    exact ⟨h.1.2, fun K hK hKU ↦
      ⟨(h.2 K hK hKU).2.1, (h.2 K hK hKU).2.2⟩⟩
  have Hmul (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn
    (H j) (isOpen_chartU I c)
      ((RiemannianFluxRegularity.regular I b c i j).mono
        (chartU_subset_target I c))
  apply ((Hmul 0).add (Hmul 1)).congr_on
  · intro z _
    simp only [flux, Fin.sum_univ_two, Function.comp_apply]
  · intro z _
    simp only [fluxDerivative, Fin.sum_univ_two, Function.comp_apply]

/-- The raw target-chart second derivative is the intrinsic Hessian plus
the actual Levi-Civita correction in that chart. -/
theorem second_eq_hessian_add {z : E} (hz : z ∈ chartU I c)
    (j i : Fin 2) :
    second I μ b rho δ hE C c u j i z =
      (InvariantWeakW22T.raw I μ b u.1).hessian
        ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) (b j))
        (chartFrameFib I c ((extChartAt I c).symm z) (b i)) +
      ∑ k, component I b c ((extChartAt I c).symm z) k j i *
        first I μ b rho δ hE C c u k z := by
  let p := (extChartAt I c).symm z
  have hp : p ∈ (chartAt H c).source := by
    simpa only [p, extChartAt_source] using (extChartAt I c).map_target hz.1
  have hy : extChartAt I c p ∈ chartU I c := by
    simpa only [p, (extChartAt I c).right_inv hz.1] using hz
  unfold second
  dsimp only
  rw [coefficients_apply_basis_eq_onBasis I b c p hp hy j i]
  congr 1
  unfold first
  dsimp only
  change ((InvariantWeakW22T.raw I μ b u.1).gradient p)
      (chartFrame I c p (onBasis I b c p j i)) =
    ∑ k, component I b c p k j i *
      ((InvariantWeakW22T.raw I μ b u.1).gradient p)
        (chartFrame I c p (b k))
  let frame : E →L[ℝ] TangentSpace I p := chartFrame I c p
  let L : E →ₗ[ℝ] ℝ :=
    ((InvariantWeakW22T.raw I μ b u.1).gradient p).toLinearMap.comp
      frame.toLinearMap
  change L (onBasis I b c p j i) =
    ∑ k, component I b c p k j i * L (b k)
  unfold onBasis
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_smul, smul_eq_mul]

/-- The sum of the two weak flux derivatives is exactly the metric
contraction of the original intrinsic covariant Hessian. -/
theorem sum_fluxDerivative {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fluxDerivative I μ b rho δ hE C c u i z) =
      ∑ i, ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
        (InvariantWeakW22T.raw I μ b u.1).hessian
          ((extChartAt I c).symm z)
          (chartFrameFib I c ((extChartAt I c).symm z) (b i))
          (chartFrameFib I c ((extChartAt I c).symm z) (b j)) := by
  have h0 := divergence_fluxCoeff_interior I b c hz 0
  have h1 := divergence_fluxCoeff_interior I b c hz 1
  simp only [fluxDerivative,
    second_eq_hessian_add I μ b rho δ hE C c u hz,
    Fin.sum_univ_two,
    component_symm I b c ((extChartAt I c).symm z) 0 1,
    component_symm I b c ((extChartAt I c).symm z) 1 1] at h0 h1 ⊢
  rw [fluxCoeff_symm I b c ((extChartAt I c).symm z) 1 0] at h0 h1 ⊢
  linear_combination
    (first I μ b rho δ hE C c u 0 z) * h0 +
      (first I μ b rho δ hE C c u 1 z) * h1

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)] in
/-- The intrinsic weak Hessian trace is its inverse-Gram contraction in every
valid interior chart.  This statement uses the installed Riemannian metric
directly and has no ambient-immersion hypothesis. -/
theorem weakTrace_eq (A : WeakW22Atlas (M := M) I) (c p : M)
    (hp : p ∈ (chartAt H c).source) (v : WeakW22Raw I A) :
    weakIntrinsicHessianTrace I A v p =
      ∑ i, ∑ j, (chartGram I b c p)⁻¹ i j *
        v.hessian p (chartFrameFib I c p (b i))
          (chartFrameFib I c p (b j)) := by
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hpbase : p ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  have ht := IntrinsicChartNorm.inverseGram_trace_eq_intrinsicTrace
    (trivializationAt E (TangentSpace I) c) b hpbase (v.hessian p)
  change intrinsicTrace (v.hessian p) = _
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [RiemannianChartFlux.inverse_gramOp_apply I b c p hp]
  simp only [Matrix.mulVec, dotProduct, frame,
    chartFrameFib, chartFrame_eq_symmL I hp]
  rfl

/-- The divergence of the actual intrinsic weak flux is the Riemannian area
density times the retained weak Hessian trace. -/
theorem sum_fluxDerivative_eq_area_trace {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fluxDerivative I μ b rho δ hE C c u i z) =
      area I b c ((extChartAt I c).symm z) *
        weakIntrinsicHessianTrace I (C.fullAtlas I)
          (InvariantWeakW22T.raw I μ b u.1) ((extChartAt I c).symm z) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  rw [weakTrace_eq I b (C.fullAtlas I) c _ hp]
  simpa only [fluxCoeff, Finset.mul_sum, mul_assoc] using
    sum_fluxDerivative I μ b rho δ hE C c u hz

/-- A coordinate weak Poisson pairing identifies the area-weighted intrinsic
Hessian trace almost everywhere.  The source here is already expressed in
raw chart measure; the geometric specialization is `area * physicalLoad`. -/
theorem area_mul_weakTrace_eq_neg_source_ae
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (source : E → ℝ) (hsource : LocallyIntegrableOn source (chartU I c) μ)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ chartU I c →
      (∫ z, (∑ i, flux I μ b rho δ hE C c u i z *
        fderiv ℝ φ z (b i)) ∂μ) = ∫ z, source z * φ z ∂μ) :
    ∀ᵐ z ∂μ, z ∈ chartU I c →
      area I b c ((extChartAt I c).symm z) *
          weakIntrinsicHessianTrace I (C.fullAtlas I)
            (InvariantWeakW22T.raw I μ b u.1) ((extChartAt I c).symm z) =
        -source z := by
  have hflux (i : Fin 2) := weak_flux I μ b rho δ hE C c u hrho hpos i
  have hD : LocallyIntegrableOn
      (fun z ↦ ∑ i, fluxDerivative I μ b rho δ hE C c u i z)
      (chartU I c) μ := by
    simp only [Fin.sum_univ_two]
    change LocallyIntegrableOn
      (fluxDerivative I μ b rho δ hE C c u 0 +
        fluxDerivative I μ b rho δ hE C c u 1) (chartU I c) μ
    exact (hflux 0).locallyIntegrableOn (isOpen_chartU I c) |>.add
      ((hflux 1).locallyIntegrableOn (isOpen_chartU I c))
  have hzero : ∀ᵐ z ∂μ, z ∈ chartU I c →
      (∑ i, fluxDerivative I μ b rho δ hE C c u i z) + source z = 0 := by
    apply (isOpen_chartU I c).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.add hsource)
    intro φ hφ hφc hφU
    have hpair (i : Fin 2) := (hflux i).1 φ hφ hφc hφU
    have hfi (i : Fin 2) : Integrable
        (fun z ↦ flux I μ b rho δ hE C c u i z * fderiv ℝ φ z (b i)) μ :=
      integrable_mul_fderiv_test_of_memLp_restrict (b i)
        ((hflux i).2 (tsupport φ) hφc hφU).1 hφ hφc Subset.rfl
    have hDi (i : Fin 2) : Integrable
        (fun z ↦ fluxDerivative I μ b rho δ hE C c u i z * φ z) μ :=
      integrable_mul_test_of_memLp_restrict
        ((hflux i).2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
    have hsourcei : Integrable (fun z ↦ source z * φ z) μ := by
      apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
      · exact (hsource.integrableOn_compact_subset hφU hφc).mul_continuousOn
          hφ.continuous.continuousOn hφc
      · intro z hz
        by_contra hzφ
        exact hz (mul_eq_zero_of_right _
          (image_eq_zero_of_notMem_tsupport hzφ))
    have he := hequation φ hφ hφc hφU
    simp only [Fin.sum_univ_two] at he ⊢
    rw [integral_add (hfi 0) (hfi 1)] at he
    simp only [Pi.add_apply, smul_eq_mul]
    rw [show (fun z ↦ φ z *
        (fluxDerivative I μ b rho δ hE C c u 0 z +
          fluxDerivative I μ b rho δ hE C c u 1 z + source z)) =
        (fun z ↦ fluxDerivative I μ b rho δ hE C c u 0 z * φ z +
          fluxDerivative I μ b rho δ hE C c u 1 z * φ z + source z * φ z) by
          funext z; ring]
    have houter : (∫ z,
        (fluxDerivative I μ b rho δ hE C c u 0 z * φ z +
          fluxDerivative I μ b rho δ hE C c u 1 z * φ z) +
            source z * φ z ∂μ) =
        (∫ z, fluxDerivative I μ b rho δ hE C c u 0 z * φ z +
          fluxDerivative I μ b rho δ hE C c u 1 z * φ z ∂μ) +
        ∫ z, source z * φ z ∂μ :=
      integral_add ((hDi 0).add (hDi 1)) hsourcei
    rw [houter, integral_add (hDi 0) (hDi 1)]
    linarith only [hpair 0, hpair 1, he]
  filter_upwards [hzero] with z hz hzU
  rw [← sum_fluxDerivative_eq_area_trace I μ b rho δ hE C c u hzU]
  linarith only [hz hzU]

/-- For a physical load, whose chart source is `area * load`, positivity of
the Riemannian area density removes the density and gives `trace = -load`
almost everywhere in the interior chart. -/
theorem weakTrace_eq_neg_load_ae
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (load : E → ℝ)
    (hload : LocallyIntegrableOn
      (fun z ↦ area I b c ((extChartAt I c).symm z) * load z)
      (chartU I c) μ)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ chartU I c →
      (∫ z, (∑ i, flux I μ b rho δ hE C c u i z *
        fderiv ℝ φ z (b i)) ∂μ) =
          ∫ z, area I b c ((extChartAt I c).symm z) * load z * φ z ∂μ) :
    ∀ᵐ z ∂μ, z ∈ chartU I c →
      weakIntrinsicHessianTrace I (C.fullAtlas I)
        (InvariantWeakW22T.raw I μ b u.1) ((extChartAt I c).symm z) =
          -load z := by
  have h := area_mul_weakTrace_eq_neg_source_ae I μ b rho δ hE C c u
    hrho hpos (fun z ↦ area I b c ((extChartAt I c).symm z) * load z)
      hload hequation
  filter_upwards [h] with z hz hzU
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hzU.1
  have ha := area_pos I b c ((extChartAt I c).symm z) hp
  apply mul_left_cancel₀ ha.ne'
  rw [mul_neg, hz hzU]

/-- The physical compact Poisson equation therefore identifies the retained
intrinsic Hessian trace with the negative physical load in every interior
chart.  The explicit local-integrability premise is the exact remaining
measure-theoretic input supplied, in applications, by the smooth compact
load. -/
theorem weakTrace_eq_neg_physicalLoad_ae
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (load : M → ℝ)
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
        (ContGrad.grad I (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
        (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b))
    (hload : LocallyIntegrableOn
      (fun z ↦ area I b c ((extChartAt I c).symm z) *
        load ((extChartAt I c).symm z)) (chartU I c) μ) :
    ∀ᵐ z ∂μ, z ∈ chartU I c →
      weakIntrinsicHessianTrace I (C.fullAtlas I)
        (InvariantWeakW22T.raw I μ b u.1) ((extChartAt I c).symm z) =
          -load ((extChartAt I c).symm z) := by
  apply weakTrace_eq_neg_load_ae I μ b rho δ hE C c u hrho hpos
    (fun z ↦ load ((extChartAt I c).symm z)) hload
  intro φ hφ hφc hφU
  have h := RiemannianModelFluxEquation.equation I μ b c load
    (InvariantWeakW22T.raw I μ b u.1).gradient Hweak φ
      (hφ.of_le (by norm_num)) hφc hφU
  simpa only [flux, RiemannianWeakFluxL2.flux, first,
    InvariantFieldChartLimits.gradientFieldChartReading] using h.2.2

/-- On a compact physical manifold, an `L²` load supplies automatically the
local chart integrability used by `weakTrace_eq_neg_physicalLoad_ae`. -/
theorem weakTrace_eq_neg_physicalLoad_ae_of_memLp [CompactSpace M]
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (load : M → ℝ)
    (hload : MemLp load 2
      ((Pointwise.riemannianMeasure I μ b).restrict Set.univ))
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
        (ContGrad.grad I (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
        (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b)) :
    ∀ᵐ z ∂μ, z ∈ chartU I c →
      weakIntrinsicHessianTrace I (C.fullAtlas I)
        (InvariantWeakW22T.raw I μ b u.1) ((extChartAt I c).symm z) =
          -load ((extChartAt I c).symm z) := by
  apply weakTrace_eq_neg_physicalLoad_ae I μ b rho δ hE C c u
    hrho hpos load Hweak
  rw [locallyIntegrableOn_iff (isOpen_chartU I c).isLocallyClosed]
  intro K hKU hK
  let : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hcoord := RiemannianCoordinateLoadL2.on_compact I μ b
    (S := Set.univ) isCompact_univ hload c hK
      (hKU.trans (chartU_subset_target I c))
  change Integrable
    (fun z ↦ area I b c ((extChartAt I c).symm z) *
      load ((extChartAt I c).symm z)) (μ.restrict K)
  simpa only [Set.indicator_univ] using hcoord.integrable (by norm_num)

end SteklovLean.RiemannianCompatibleWeakFlux

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.weak_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.weak_flux

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.second_eq_hessian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.second_eq_hessian_add

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.sum_fluxDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.sum_fluxDerivative

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.sum_fluxDerivative_eq_area_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.sum_fluxDerivative_eq_area_trace

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.area_mul_weakTrace_eq_neg_source_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.area_mul_weakTrace_eq_neg_source_ae

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_load_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_load_ae

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_physicalLoad_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_physicalLoad_ae

/-- info: 'SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_physicalLoad_ae_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakFlux.weakTrace_eq_neg_physicalLoad_ae_of_memLp

end AxiomCheck
