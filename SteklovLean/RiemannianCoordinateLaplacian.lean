module

public import SteklovLean.CoordinateConformalLaplacian
public import SteklovLean.RiemannianSmoothChartFlux

@[expose] public section

/-!
# Coordinate formula for the intrinsic Riemannian Laplacian

This module identifies the arbitrary matrix-field divergence expression from
`CoordinateConformalLaplacian` with the intrinsic trace of the Levi--Civita Hessian for one
installed Riemannian metric.  It is the metric-independent bridge needed before comparing two
conformally related metric structures.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCoordinateLaplacian

open ClosableManifold RiemannianChartArea RiemannianChartFlux

set_option autoImplicit false
set_option linter.style.haveILetI false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The metric matrix field in the model coordinates of a fixed manifold chart. -/
def chartMetric (z : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  chartGram I b c ((extChartAt I c).symm z)

/-- The choice-free intrinsic trace used by the smooth flux API is the trace of the
Levi--Civita covariant Hessian. -/
theorem laplacianField_eq_covariantLaplacian {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) :
    RiemannianSmoothChartFlux.laplacianField I f p =
      CovariantHessian.laplacian I
        (RiemannianLeviCivita.connection (M := M) I) f p := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  unfold RiemannianSmoothChartFlux.laplacianField CovariantHessian.laplacian
    IntrinsicHessianTrace.intrinsicTrace
  apply congrArg (LinearMap.trace ℝ (TangentSpace I p))
  ext v
  apply (InnerProductSpace.toDual ℝ (TangentSpace I p)).injective
  ext w
  change inner ℝ
      ((InnerProductSpace.toDual ℝ (TangentSpace I p)).symm
        (RiemannianChartHessian.hessianField I f p v)) w =
    inner ℝ
      (CovariantHessian.hessian I
        (RiemannianLeviCivita.connection (M := M) I) f p v) w
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [RiemannianChartHessian.hessianField_apply]
  exact (RiemannianHessianSymmetry.inner_hessian_symm I hf p v w).symm

/-- On the interior of a genuine chart, the arbitrary coordinate metric expression is exactly
the intrinsic Levi--Civita Laplacian of the original scalar. -/
theorem metricLaplacian_chartRep_eq_covariantLaplacian {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {z : E} (hz : z ∈ chartU I c) :
    CoordinateConformalLaplacian.metricLaplacian b
        (chartMetric I b c) (chartRep I c f) z =
      CovariantHessian.laplacian I
        (RiemannianLeviCivita.connection (M := M) I) f
          ((extChartAt I c).symm z) := by
  have hdiv := RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace
    I b c hf hz
  have harea : 0 < area I b c ((extChartAt I c).symm z) := by
    apply area_pos I b c
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  unfold CoordinateConformalLaplacian.metricLaplacian
    CoordinateConformalLaplacian.laplacian chartMetric
  change (area I b c ((extChartAt I c).symm z))⁻¹ *
      ∑ i, fderiv ℝ
        (fun y ↦ area I b c ((extChartAt I c).symm y) *
          ∑ j, (chartGram I b c ((extChartAt I c).symm y))⁻¹ i j *
            fderiv ℝ (chartRep I c f) y (b j)) z (b i) = _
  have hflux (i : Fin 2) :
      (fun y ↦ area I b c ((extChartAt I c).symm y) *
        ∑ j, (chartGram I b c ((extChartAt I c).symm y))⁻¹ i j *
          fderiv ℝ (chartRep I c f) y (b j)) =
        RiemannianSmoothChartFlux.flux I b c f i := by
    funext y
    unfold RiemannianSmoothChartFlux.flux fluxCoeff
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hflux]
  rw [hdiv, laplacianField_eq_covariantLaplacian I hf]
  field_simp

end SteklovLean.RiemannianCoordinateLaplacian

namespace SteklovLean.RiemannianCoordinateLaplacian

open ClosableManifold

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic Levi--Civita Laplacian attached to an explicitly supplied smooth metric.
Packaging the metric as data permits two different metrics to occur in one statement without
asking typeclass inference to install both simultaneously. -/
def intrinsicLaplacianOf
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (f : M → ℝ) (p : M) : ℝ := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian I
    (RiemannianLeviCivita.connection (M := M) I) f p

/-- Installing an explicitly supplied smooth metric makes the chart-flux
Laplacian literally equal to `intrinsicLaplacianOf`.  This is the direct
bridge between the Green-identity API, which uses `laplacianField`, and the
literal harmonic-space predicate, which carries its metric as data. -/
theorem laplacianField_eq_intrinsicLaplacianOf
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    RiemannianSmoothChartFlux.laplacianField I f p =
      intrinsicLaplacianOf I g f p := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact laplacianField_eq_covariantLaplacian I hf p

/-- The intrinsic Laplacian attached to an explicit metric depends only on the
germ of a `C²` scalar field at the point. -/
theorem intrinsicLaplacianOf_congr_of_eventuallyEq
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {p : M} (heq : f =ᶠ[𝓝 p] h) :
    intrinsicLaplacianOf I g f p = intrinsicLaplacianOf I g h p := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let cov := RiemannianLeviCivita.connection (M := M) I
  have grad_congr {u v : M → ℝ} {x : M} (huv : u =ᶠ[𝓝 x] v) :
      ContGrad.grad I u x = ContGrad.grad I v x := by
    have hmv : mvfderiv I u x = mvfderiv I v x := by
      unfold mvfderiv
      rw [huv.mfderiv_eq, huv.self_of_nhds]
      rfl
    apply ext_inner_right ℝ
    intro w
    rw [← ContGrad.mvfderiv_eq_inner_grad I u x w,
      ← ContGrad.mvfderiv_eq_inner_grad I v x w, hmv]
  have hgrad : ∀ᶠ x in 𝓝 p,
      ContGrad.grad I f x = ContGrad.grad I h x := by
    rcases mem_nhds_iff.mp heq with ⟨U, hUeq, hUopen, hpU⟩
    filter_upwards [hUopen.mem_nhds hpU] with x hx
    apply grad_congr
    filter_upwards [hUopen.mem_nhds hx] with y hy
    exact hUeq hy
  have hgradTotal : (T% (ContGrad.grad I f)) =ᶠ[𝓝 p]
      (T% (ContGrad.grad I h)) :=
    hgrad.mono fun x hx ↦ congrArg (TotalSpace.mk' E x) hx
  have hdiffF :=
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf p).mdifferentiableAt one_ne_zero
  have hdiffH : MDiffAt (T% (ContGrad.grad I h)) p :=
    hdiffF.congr_of_eventuallyEq hgradTotal.symm
  have hcovEq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hdiffF hdiffH
    (by simp) hgrad
  unfold intrinsicLaplacianOf CovariantHessian.laplacian CovariantHessian.hessian
  change LinearMap.trace ℝ (TangentSpace I p) (cov (ContGrad.grad I f) p).toLinearMap =
    LinearMap.trace ℝ (TangentSpace I p) (cov (ContGrad.grad I h) p).toLinearMap
  rw [hcovEq]

/-- Coordinate Gram matrix field attached to an explicitly supplied smooth metric. -/
def chartMetricOf
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (b : Basis (Fin 2) ℝ E) (c : M) (z : E) : Matrix (Fin 2) (Fin 2) ℝ := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  exact chartGram I b c ((extChartAt I c).symm z)

/-- Explicit-metric version of the coordinate/intrinsic bridge. -/
theorem metricLaplacian_chartRep_eq_intrinsicLaplacianOf
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (b : Basis (Fin 2) ℝ E) (c : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {z : E} (hz : z ∈ chartU I c) :
    CoordinateConformalLaplacian.metricLaplacian b
        (chartMetricOf I g b c) (chartRep I c f) z =
      intrinsicLaplacianOf I g f ((extChartAt I c).symm z) := by
  unfold chartMetricOf intrinsicLaplacianOf
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact metricLaplacian_chartRep_eq_covariantLaplacian I b c hf hz

/-- A pointwise conformal relation between explicit metrics gives the corresponding scalar
multiple relation between their coordinate Gram matrices. -/
theorem chartMetricOf_conformal
    (g gbar : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (phi : M → ℝ)
    (hconf : ∀ p v w, gbar.inner p v w = phi p * g.inner p v w)
    (b : Basis (Fin 2) ℝ E) (c : M) :
    chartMetricOf I gbar b c =
      fun z ↦ phi ((extChartAt I c).symm z) • chartMetricOf I g b c z := by
  funext z
  ext i j
  unfold chartMetricOf
  simp only [chartGram_apply, Matrix.smul_apply, smul_eq_mul]
  exact hconf _ _ _

/-- Genuine two-metric conformal covariance of the intrinsic surface Laplacian.  Both arbitrary
smooth metrics are supplied as data, and the conclusion compares their separately constructed
Levi--Civita Laplacians at every interior point. -/
theorem intrinsicLaplacianOf_conformal
    (g gbar : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (phi : M → ℝ) (hphi : ∀ p, 0 < phi p)
    (hconf : ∀ p v w, gbar.inner p v w = phi p * g.inner p v w)
    (b : Basis (Fin 2) ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    {p : M} (hp : I.IsInteriorPoint p) :
    intrinsicLaplacianOf I gbar f p =
      (phi p)⁻¹ * intrinsicLaplacianOf I g f p := by
  let z := extChartAt I p p
  have hz : z ∈ chartU I p :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I p p
      (mem_extChartAt_source p)).mpr hp
  have hsource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hleft : (extChartAt I p).symm z = p := (extChartAt I p).left_inv hsource
  rw [← hleft]
  rw [← metricLaplacian_chartRep_eq_intrinsicLaplacianOf I gbar b p hf hz,
    ← metricLaplacian_chartRep_eq_intrinsicLaplacianOf I g b p hf hz]
  rw [chartMetricOf_conformal I g gbar phi hconf b p]
  exact CoordinateConformalLaplacian.metricLaplacian_conformal b
    (chartMetricOf I g b p) (fun y ↦ phi ((extChartAt I p).symm y))
      (chartRep I p f) z (fun y ↦ hphi _)

end SteklovLean.RiemannianCoordinateLaplacian

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf

/-- info: 'SteklovLean.RiemannianCoordinateLaplacian.metricLaplacian_chartRep_eq_covariantLaplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLaplacian.metricLaplacian_chartRep_eq_covariantLaplacian

/-- info: 'SteklovLean.RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLaplacian.intrinsicLaplacianOf_congr_of_eventuallyEq

/-- info: 'SteklovLean.RiemannianCoordinateLaplacian.intrinsicLaplacianOf_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLaplacian.intrinsicLaplacianOf_conformal

end AxiomCheck
