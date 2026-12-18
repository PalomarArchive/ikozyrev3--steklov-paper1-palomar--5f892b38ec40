module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndCoordinateLiteralIntegrability
public import SteklovLean.StrongW22
public import SteklovLean.ImmersionCoordinates

@[expose] public section

/-!
# From literal regular-graph coordinate estimates to the existing strong W22 carrier

The existing `StrongW22T` is global and manifold-typed: it requires an actual scalar function,
its differentiable metric gradient, and the invariant Hessian of the supplied connection.  It is
therefore impossible to coerce three scalar integrals on a graph-cylinder model directly into
that type.

This file gives the precise non-circular seam.  One geometric end transport records a
homeomorphism, one unweighted Riemannian-area identity with the conventional `2π` angular mass,
the radial weight identity, and exact
pullbacks of the actual value, differential norm, and invariant Hessian norm.  The three weighted
measure identities and end integrals are then derived.  A compact core and an explicit cover give
global weighted slots; `C²` regularity supplies the strong derivative witnesses and hence an
actual element of the repository's existing `StrongW22T` and its completion.

No global weighted membership, Sobolev membership, or Laplacian membership is a premise.  The
geometric transport fields are the residual identifications that cannot be expressed between the
literal graph carrier and an arbitrary global manifold without additional geometry.
-/

open Bundle MeasureTheory Set
open scoped ENNReal Manifold Topology ContDiff

noncomputable section

namespace SteklovLean.RegularEndCoordinateStrongW22

open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.GraphInducedAreaBridge
open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndWeightedTransport
open SteklovLean.SecondOrderPre
open SteklovLean.Pointwise

/-- The literal graph-area factor is continuous on the positive cylinder for a `C¹` height. -/
theorem continuous_positiveLiteralGraphAreaFactor
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : positiveExteriorCylinderDomain R ↦
      literalGraphCylinderNormalizedAreaFactor hR f p.1) := by
  unfold literalGraphCylinderNormalizedAreaFactor
  apply Continuous.mul
  · fun_prop
  · have hbase : Continuous (fun p : positiveExteriorCylinderDomain R ↦
        (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ))) := by
      have hval : Continuous (fun x : exteriorBase R ↦
          (x : WithLp 2 (ℝ × ℝ))) := continuous_subtype_val
      exact hval.comp ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)
    exact (continuous_graphCartesianCoordinateAreaDensity hf).comp hbase

/-- The direct combined density used by the literal integrability theorem is exactly the actual
literal graph-area measure with the radial density `rho^s`. -/
theorem positiveLiteralGraphWeightedMeasure_eq_area_withDensity
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    positiveLiteralGraphWeightedMeasure hR f s =
      (positiveLiteralGraphAreaMeasure hR f).withDensity (wt positiveExteriorRadius s) := by
  unfold positiveLiteralGraphWeightedMeasure positiveLiteralGraphAreaMeasure
  have harea : Measurable (fun p : positiveExteriorCylinderDomain R ↦
      (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p.1) : ENNReal)) :=
    (continuous_real_toNNReal.comp
      (continuous_positiveLiteralGraphAreaFactor hR hf)).measurable.coe_nnreal_ennreal
  have hradius : Measurable (positiveExteriorRadius : positiveExteriorCylinderDomain R → ℝ) := by
    unfold positiveExteriorRadius
    fun_prop
  have hweight : Measurable (wt positiveExteriorRadius s) := measurable_wt hradius _
  rw [← withDensity_mul _ harea hweight]
  apply withDensity_congr_ae
  filter_upwards [] with p
  simp only [Pi.mul_apply, wt_apply]
  have hfactor : 0 ≤ literalGraphCylinderNormalizedAreaFactor hR f p.1 := by
    unfold literalGraphCylinderNormalizedAreaFactor
    exact mul_nonneg (Real.exp_nonneg _)
      (le_trans zero_le_one (one_le_graphCartesianCoordinateAreaDensity f _))
  have hrho : 0 ≤ positiveExteriorRadius p ^ s := Real.rpow_nonneg (Real.exp_nonneg _) _
  rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq]
  rw [Real.coe_toNNReal _ (mul_nonneg hfactor hrho), Real.coe_toNNReal _ hfactor]
  rw [positiveExteriorRadius]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
  rw [← ENNReal.ofReal_mul hfactor]

/-- The conventional geometric weighted source is the conventional geometric area with the
radial density.  Both sides contain the same exact `2π` correction from probability Haar. -/
theorem positiveLiteralGraphGeometricWeightedMeasure_eq_area_withDensity
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    positiveLiteralGraphGeometricWeightedMeasure hR f s =
      (positiveLiteralGraphGeometricAreaMeasure hR f).withDensity
        (wt positiveExteriorRadius s) := by
  unfold positiveLiteralGraphGeometricWeightedMeasure
    positiveLiteralGraphGeometricAreaMeasure
  rw [withDensity_smul_measure,
    positiveLiteralGraphWeightedMeasure_eq_area_withDensity hR hf]

section GeometricSurface

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- Exact residual geometry identifying one literal positive graph cylinder with one global end.
There is one unweighted measure premise and three separately stated field pullbacks. -/
structure LiteralGraphEndTransport
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (rho : M → ℝ) (value gradientNorm hessianNorm : M → ℂ)
    (endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ) where
  endSet : Set M
  endSet_measurable : MeasurableSet endSet
  chart : positiveExteriorCylinderDomain R ≃ₜ endSet
  rho_chart : ∀ p, rho (chart p : M) = positiveExteriorRadius p
  riemannianMeasure_restrict :
    (riemannianMeasure (M := M) I μ b).restrict endSet =
      Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (chart p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f)
  value_pullback : ∀ p, value (chart p : M) = endValue p
  gradient_pullback : ∀ p, gradientNorm (chart p : M) = endGradientNorm p
  hessian_pullback : ∀ p, hessianNorm (chart p : M) = endHessianNorm p

theorem LiteralGraphEndTransport.measurable_ambientChart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {rho : M → ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    Measurable (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M)) :=
  continuous_subtype_val.measurable.comp T.chart.continuous.measurable

theorem LiteralGraphEndTransport.measurableEmbedding_ambientChart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {rho : M → ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    MeasurableEmbedding (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M)) := by
  simpa only [Function.comp_def] using
    (MeasurableEmbedding.subtype_coe T.endSet_measurable).comp T.chart.measurableEmbedding

/-- One unweighted area identity and `rho=exp(t)` generate every weighted end-measure identity. -/
theorem LiteralGraphEndTransport.weightedMeasure_restrict
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) (s : ℝ) :
    ((riemannianMeasure (M := M) I μ b).withDensity (wt rho s)).restrict T.endSet =
      Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        (positiveLiteralGraphGeometricWeightedMeasure hR f s) := by
  rw [restrict_withDensity T.endSet_measurable]
  calc
    ((riemannianMeasure (M := M) I μ b).restrict T.endSet).withDensity (wt rho s) =
        (Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
          (positiveLiteralGraphGeometricAreaMeasure hR f)).withDensity (wt rho s) := by
      rw [T.riemannianMeasure_restrict]
    _ = Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        ((positiveLiteralGraphGeometricAreaMeasure hR f).withDensity
          (wt rho s ∘ (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M)))) := by
      symm
      exact map_withDensity_comp_of_measurableEmbedding
        (T.measurableEmbedding_ambientChart I μ b) _ _
    _ = Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        ((positiveLiteralGraphGeometricAreaMeasure hR f).withDensity
          (wt positiveExteriorRadius s)) := by
      congr 2
      funext p
      simp only [wt_apply, Function.comp_apply, T.rho_chart]
    _ = Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        (positiveLiteralGraphGeometricWeightedMeasure hR f s) := by
      rw [positiveLiteralGraphGeometricWeightedMeasure_eq_area_withDensity hR hf]

theorem LiteralGraphEndTransport.mu0_restrict
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {δ : ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu0 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        (positiveLiteralGraphGeometricWeightedMeasure hR f (2 * δ)) :=
  T.weightedMeasure_restrict I μ b hf (2 * δ)

theorem LiteralGraphEndTransport.mu1_restrict
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {δ : ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu1 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        (positiveLiteralGraphGeometricWeightedMeasure hR f (2 * δ + 2)) :=
  T.weightedMeasure_restrict I μ b hf (2 * δ + 2)

theorem LiteralGraphEndTransport.mu2_restrict
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {δ : ℝ} {value gradientNorm hessianNorm : M → ℂ}
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    (MS.mu2 I μ b rho δ).restrict T.endSet =
      Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (T.chart p : M))
        (positiveLiteralGraphGeometricWeightedMeasure hR f (2 * δ + 4)) :=
  T.weightedMeasure_restrict I μ b hf (2 * δ + 4)

/-- Literal graph weighted slots transport to the three actual global-manifold slots on the end. -/
theorem actualSurfaceWeightedSlots_on_literalGraphEnd
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {δ : ℝ} {value gradientNorm hessianNorm : M → ℂ}
    (hvalue : Continuous value) (hgradient : Continuous gradientNorm)
    (hhessian : Continuous hessianNorm)
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (hs : LiteralGraphCoordinateWeightedSlots hR f δ endValue endGradientNorm endHessianNorm)
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm) :
    IntegrableOn (fun p ↦ ‖value p‖ ^ 2) T.endSet (MS.mu0 I μ b rho δ) ∧
      IntegrableOn (fun p ↦ ‖gradientNorm p‖ ^ 2) T.endSet (MS.mu1 I μ b rho δ) ∧
        IntegrableOn (fun p ↦ ‖hessianNorm p‖ ^ 2) T.endSet (MS.mu2 I μ b rho δ) := by
  have hchart := T.measurable_ambientChart I μ b
  constructor
  · rw [IntegrableOn, T.mu0_restrict I μ b hf]
    apply (integrable_map_measure (((hvalue.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    unfold positiveLiteralGraphGeometricWeightedMeasure
    have hscaled := hs.value.smul_measure
      (c := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top
    apply hscaled.congr
    filter_upwards [] with p
    simp only [Function.comp_apply, Pi.pow_apply, T.value_pullback]
  constructor
  · rw [IntegrableOn, T.mu1_restrict I μ b hf]
    apply (integrable_map_measure (((hgradient.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    unfold positiveLiteralGraphGeometricWeightedMeasure
    have hscaled := hs.gradient.smul_measure
      (c := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top
    apply hscaled.congr
    filter_upwards [] with p
    simp only [Function.comp_apply, Pi.pow_apply, T.gradient_pullback]
  · rw [IntegrableOn, T.mu2_restrict I μ b hf]
    apply (integrable_map_measure (((hhessian.norm).pow 2).aestronglyMeasurable)
      hchart.aemeasurable).2
    unfold positiveLiteralGraphGeometricWeightedMeasure
    have hscaled := hs.hessian.smul_measure
      (c := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top
    apply hscaled.congr
    filter_upwards [] with p
    simp only [Function.comp_apply, Pi.pow_apply, T.hessian_pullback]

/-- A compact core and one literal graph end, together with the explicit cover, give the three
global weighted scalar slots.  Global integrability is derived, not assumed. -/
theorem compactCore_and_literalGraphEnd_globalWeightedSlots
    [T2Space M]
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K)
    {value gradientNorm hessianNorm : M → ℂ}
    (hvalue : Continuous value) (hgradient : Continuous gradientNorm)
    (hhessian : Continuous hessianNorm)
    {endValue endGradientNorm endHessianNorm : positiveExteriorCylinderDomain R → ℂ}
    (hs : LiteralGraphCoordinateWeightedSlots hR f δ endValue endGradientNorm endHessianNorm)
    (T : LiteralGraphEndTransport I μ b hR f rho value gradientNorm hessianNorm
      endValue endGradientNorm endHessianNorm)
    (hcover : K ∪ T.endSet = Set.univ) :
    Integrable (fun p ↦ ‖value p‖ ^ 2) (MS.mu0 I μ b rho δ) ∧
      Integrable (fun p ↦ ‖gradientNorm p‖ ^ 2) (MS.mu1 I μ b rho δ) ∧
        Integrable (fun p ↦ ‖hessianNorm p‖ ^ 2) (MS.mu2 I μ b rho δ) := by
  have hcore := CoordinateWeightedIntegrability.compactCore_exactWeightedSlots
    I μ b (δ := δ) hrho hrhop hK hvalue hgradient hhessian
  have hend := actualSurfaceWeightedSlots_on_literalGraphEnd
    I μ b hf hvalue hgradient hhessian hs T
  constructor
  · have hall := hcore.1.union hend.1
    rw [hcover, integrableOn_univ] at hall
    exact hall
  constructor
  · have hall := hcore.2.1.union hend.2.1
    rw [hcover, integrableOn_univ] at hall
    exact hall
  · have hall := hcore.2.2.union hend.2.2
    rw [hcover, integrableOn_univ] at hall
    exact hall

/-- Three global weighted square integrals of an actual `C²` scalar field assemble into the
repository's existing strong supplied-connection `W22` pre-carrier.  The differentiable gradient
and its `C¹` regularity are derived from `C²`; no derivative witness or Sobolev membership is a
premise. -/
theorem exists_strongW22T_of_globalWeightedSlots
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hslots :
      Integrable (fun p ↦ ‖((u p : ℝ) : ℂ)‖ ^ 2) (MS.mu0 I μ b rho δ) ∧
      Integrable (fun p ↦ ‖((Pointwise.dfNorm I u p : ℝ) : ℂ)‖ ^ 2)
        (MS.mu1 I μ b rho δ) ∧
      Integrable (fun p ↦ ‖((hessianHilbertSchmidtNorm I hE cov u p : ℝ) : ℂ)‖ ^ 2)
        (MS.mu2 I μ b rho δ)) :
    ∃ v : StrongW22T I μ b rho δ cov hE hcov,
      StrongW22T.fn I μ b rho δ cov hE hcov v = u := by
  have hu1 : ContMDiff I 𝓘(ℝ, ℝ) 1 u := hu.of_le (by norm_num)
  have hgrad := ContGrad.contMDiff_grad_of_contMDiff_two I hu
  have hdiff := ContGrad.hasDiffGrad_of_contMDiff_two I hu
  have hmem0 : MemLp u 2 (MS.mu0 I μ b rho δ) := by
    apply (memLp_two_iff_integrable_sq_norm hu.continuous.aestronglyMeasurable).2
    simpa [Complex.norm_real, Real.norm_eq_abs] using hslots.1
  have hdfcont : Continuous (Pointwise.dfNorm I u) :=
    ContGrad.continuous_dfNorm_of_contMDiff I hu1
  have hmem1 : MemLp (Pointwise.dfNorm I u) 2 (MS.mu1 I μ b rho δ) := by
    apply (memLp_two_iff_integrable_sq_norm hdfcont.aestronglyMeasurable).2
    simpa [Complex.norm_real, Real.norm_eq_abs] using hslots.2.1
  have hhcont : Continuous (hessianHilbertSchmidtNorm I hE cov u) :=
    hessianHilbertSchmidtNorm_continuous I hE cov hcov hgrad
  have hmem2 : MemLp (hessianHilbertSchmidtNorm I hE cov u) 2
      (MS.mu2 I μ b rho δ) := by
    apply (memLp_two_iff_integrable_sq_norm hhcont.aestronglyMeasurable).2
    simpa [Complex.norm_real, Real.norm_eq_abs] using hslots.2.2
  have hhessian : MemHessianHilbertSchmidtLp I μ b rho δ cov u :=
    (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
      I μ b rho δ hE cov u).2 hmem2
  let data : StrongHilbertSchmidtData I μ b rho δ cov u :=
    ⟨⟨hdiff, ⟨hmem0, hmem1⟩, hhessian⟩, hgrad⟩
  exact ⟨⟨u, data⟩, rfl⟩

/-- Direct coordinate consumer.  The source-shaped regular-end residual and slope estimates give
the literal graph slots; the explicit geometric transport and compact cover give global slots;
and the actual `C²` immersion coordinate then defines an element of the existing `StrongW22T`.
No global membership or Laplacian slot is assumed. -/
theorem exists_immersionCoordinate_strongW22T_of_literalRegularGraphEnd
    [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : ImmersionCoordinates.C2Immersion (M := M) I) (i : Fin 3)
    {R a b0 A0 A2 Cslope : ℝ} {C : ℝ × ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
    (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hCslope : 0 ≤ Cslope)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hresValue : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b0 C x.1| ≤
        A0 / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (hresHessian : ∀ x : exteriorBase R, ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b0 C) x.1 m| ≤
        A2 * ‖m 0‖ * ‖m 1‖ / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 4)
    (hslope : ∀ p : exteriorCylinderDomain R,
      ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ Cslope)
    {K : Set M} (hK : IsCompact K)
    (T : LiteralGraphEndTransport I μ b hR f rho
      (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i))
    (hcover : K ∪ T.endSet = Set.univ) :
    ∃ v : StrongW22T I μ b rho δ cov hE hcov,
      StrongW22T.fn I μ b rho δ cov hE hcov v = F.immersionCoordinate i := by
  have hcoord2 := F.immersionCoordinate_contMDiff_two i
  have hcoord1 : ContMDiff I 𝓘(ℝ, ℝ) 1 (F.immersionCoordinate i) :=
    hcoord2.of_le (by norm_num)
  have hgrad1 := ContGrad.contMDiff_grad_of_contMDiff_two I hcoord2
  have hvalue : Continuous (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hcoord2.continuous
  have hgradient : Continuous
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (ContGrad.continuous_dfNorm_of_contMDiff I hcoord1)
  have hhessian : Continuous
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hessianHilbertSchmidtNorm_continuous I hE cov hcov hgrad1)
  have hlocal := actualCoordinateLiteralGraphWeightedSlots
    hR hδ hA0 hA2 hCslope hf hresValue hresHessian hslope i
  have hglobal := compactCore_and_literalGraphEnd_globalWeightedSlots
    I μ b (f := f) (rho := rho) (δ := δ)
      (hf.of_le (by norm_num)) hrho hrhop hK hvalue hgradient hhessian hlocal T hcover
  exact exists_strongW22T_of_globalWeightedSlots I μ b cov hE hcov hcoord2 hglobal

end GeometricSurface

end SteklovLean.RegularEndCoordinateStrongW22

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.positiveLiteralGraphWeightedMeasure_eq_area_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.positiveLiteralGraphWeightedMeasure_eq_area_withDensity

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.positiveLiteralGraphGeometricWeightedMeasure_eq_area_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.positiveLiteralGraphGeometricWeightedMeasure_eq_area_withDensity

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.LiteralGraphEndTransport.weightedMeasure_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.LiteralGraphEndTransport.weightedMeasure_restrict

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.actualSurfaceWeightedSlots_on_literalGraphEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.actualSurfaceWeightedSlots_on_literalGraphEnd

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.compactCore_and_literalGraphEnd_globalWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.compactCore_and_literalGraphEnd_globalWeightedSlots

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.exists_strongW22T_of_globalWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.exists_strongW22T_of_globalWeightedSlots

/-- info: 'SteklovLean.RegularEndCoordinateStrongW22.exists_immersionCoordinate_strongW22T_of_literalRegularGraphEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateStrongW22.exists_immersionCoordinate_strongW22T_of_literalRegularGraphEnd

end AxiomCheck
