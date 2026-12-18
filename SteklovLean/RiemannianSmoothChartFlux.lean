module

public import SteklovLean.RiemannianFluxDerivatives
public import SteklovLean.ClassicalWeakSecondChartDerivative
public import SteklovLean.IntrinsicChartNorm
public import SteklovLean.RiemannianHessianSymmetry

@[expose] public section

/-! # Coordinate flux of a smooth scalar for an intrinsic metric

The divergence of `sqrt(det g) g⁻¹ du` is identified with the area density
times the intrinsic Hessian trace, without an immersion.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianSmoothChartFlux

open ClosableManifold RiemannianChartFlux RiemannianFluxDerivatives
open RiemannianMetricChristoffel InducedLeviChristoffelTransition

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The area-weighted coordinate gradient flux of a scalar. -/
def flux (f : M → ℝ) (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
    fderiv ℝ (chartRep I c f) z (b j)

/-- The classical second coordinate derivative splits into the intrinsic
Hessian and the Levi--Civita correction. -/
theorem second_eq_hessian_add {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {z : E} (hz : z ∈ chartU I c)
    (j i : Fin 2) :
    fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z (b i) =
      RiemannianChartHessian.hessianField I f ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) (b j))
        (chartFrameFib I c ((extChartAt I c).symm z) (b i)) +
      ∑ k, component I b c ((extChartAt I c).symm z) k j i *
        fderiv ℝ (chartRep I c f) z (b k) := by
  let p := (extChartAt I c).symm z
  have hp : p ∈ (chartAt H c).source := by
    simpa only [p, extChartAt_source] using (extChartAt I c).map_target hz.1
  have hright : extChartAt I c p = z := (extChartAt I c).right_inv hz.1
  have hy : extChartAt I c p ∈ chartU I c := by rwa [hright]
  have hfOn : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f Set.univ :=
    fun q _ ↦ (hf q).contMDiffWithinAt
  have hc := RiemannianChartHessian.component I c isOpen_univ hfOn
    p hp (mem_univ p) hy (b j) (b i)
  rw [hright] at hc
  have hcoeff :=
    RiemannianChristoffelIdentification.coefficients_apply_basis_eq_onBasis
      I b c p hp hy j i
  rw [hcoeff] at hc
  unfold onBasis at hc
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul] at hc
  change
    fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z (b i) =
      RiemannianChartHessian.hessianField I f p
        (chartConstantField (I := I) c (b j) p)
        (chartConstantField (I := I) c (b i) p) +
      ∑ k, component I b c p k j i * fderiv ℝ (chartRep I c f) z (b k)
  linarith

/-- Ordinary divergence of the smooth coordinate flux is the
area-weighted inverse-metric contraction of the intrinsic Hessian. -/
theorem divergence_eq_contraction {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fderiv ℝ (flux I b c f i) z (b i)) =
      ∑ i, ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
        RiemannianChartHessian.hessianField I f ((extChartAt I c).symm z)
          (chartFrameFib I c ((extChartAt I c).symm z) (b i))
          (chartFrameFib I c ((extChartAt I c).symm z) (b j)) := by
  have hfchart : ContDiffAt ℝ 2 (chartRep I c f) z :=
    ClassicalWeakSecondChartDerivative.contDiffAt_chartRep I c isOpen_univ
      (fun q _ ↦ (hf q).contMDiffWithinAt) ⟨hz, mem_univ _⟩
  have hd (j : Fin 2) : DifferentiableAt ℝ
      (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z :=
    (hfchart.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num) |>.clm_apply (differentiableAt_const _)
  have hA (i j : Fin 2) :=
    (((RiemannianFluxRegularity.regular I b c i j).mono
      (chartU_subset_target I c)).contDiffAt
      ((isOpen_chartU I c).mem_nhds hz)).differentiableAt (by norm_num)
  have hprod (i : Fin 2) : fderiv ℝ (flux I b c f i) z (b i) =
      ∑ j, (fderiv ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) z (b i) *
          fderiv ℝ (chartRep I c f) z (b j) +
        fluxCoeff I b c i j ((extChartAt I c).symm z) *
          fderiv ℝ (fun w ↦ fderiv ℝ (chartRep I c f) w (b j)) z (b i)) := by
    unfold flux
    have hs := fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ (hA i j).mul (hd j))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hs
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul (hA i j) (hd j)]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  simp_rw [hprod, second_eq_hessian_add I b c hf hz]
  have h0 := divergence_fluxCoeff_interior I b c hz 0
  have h1 := divergence_fluxCoeff_interior I b c hz 1
  simp only [Fin.sum_univ_two] at h0 h1 ⊢
  simp only [RiemannianMetricChristoffel.component_symm I b c _ 0 1,
    RiemannianMetricChristoffel.component_symm I b c _ 1 1] at h0 h1 ⊢
  let p := (extChartAt I c).symm z
  have hflux : fluxCoeff I b c 1 0 p = fluxCoeff I b c 0 1 p :=
    RiemannianChartFlux.fluxCoeff_symm I b c p 1 0
  have hhess :
      RiemannianChartHessian.hessianField I f p
          (chartFrameFib I c p (b 1)) (chartFrameFib I c p (b 0)) =
        RiemannianChartHessian.hessianField I f p
          (chartFrameFib I c p (b 0)) (chartFrameFib I c p (b 1)) := by
    simp only [RiemannianChartHessian.hessianField_apply]
    exact RiemannianHessianSymmetry.inner_hessian_symm I hf p
      (chartFrameFib I c p (b 0)) (chartFrameFib I c p (b 1))
  dsimp only [p] at hflux
  simp only [p] at hhess
  rw [hflux] at h0 h1 ⊢
  rw [hhess]
  linear_combination
    (fderiv ℝ (chartRep I c f) z (b 0)) * h0 +
    (fderiv ℝ (chartRep I c f) z (b 1)) * h1

/-- Pointwise intrinsic Laplacian of a smooth scalar, defined as the metric
trace of its covariant Hessian. -/
def laplacianField (f : M → ℝ) (p : M) : ℝ := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  exact IntrinsicHessianTrace.intrinsicTrace
    (RiemannianChartHessian.hessianField I f p)

/-- The classical intrinsic Laplacian is additive on globally `C²`
scalars. -/
theorem laplacianField_add {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (p : M) :
    laplacianField I (f + g) p =
      laplacianField I f p + laplacianField I g p := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hh : RiemannianChartHessian.hessianField I (f + g) p =
      RiemannianChartHessian.hessianField I f p +
        RiemannianChartHessian.hessianField I g p := by
    ext v w
    simp only [RiemannianChartHessian.hessianField_apply, add_apply]
    rw [CovariantHessian.hessian_add I
      (RiemannianLeviCivita.connection (M := M) I)
      (hf.mdifferentiable (by norm_num)) (hg.mdifferentiable (by norm_num))
      (fun x ↦ (ContGrad.contMDiff_grad_of_contMDiff_two I hf x).mdifferentiableAt
        one_ne_zero)
      (fun x ↦ (ContGrad.contMDiff_grad_of_contMDiff_two I hg x).mdifferentiableAt
        one_ne_zero) p]
    exact inner_add_left _ _ _
  unfold laplacianField
  rw [hh, IntrinsicHessianTrace.intrinsicTrace_add]

/-- The intrinsic Laplacian of the zero scalar vanishes. -/
@[simp] theorem laplacianField_zero (p : M) :
    laplacianField I (0 : M → ℝ) p = 0 := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  unfold laplacianField RiemannianChartHessian.hessianField
  rw [CovariantHessian.hessian_zero]
  simp [IntrinsicHessianTrace.intrinsicTrace,
    IntrinsicHessianTrace.rieszEndomorphism]

/-- The classical intrinsic Laplacian commutes with finite sums of globally
`C²` scalars. -/
theorem laplacianField_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 2 (f i)) (p : M) :
    laplacianField I (∑ i ∈ s, f i) p =
      ∑ i ∈ s, laplacianField I (f i) p := by
  classical
  have h (t : Finset ι) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (∑ i ∈ t, f i) ∧
        laplacianField I (∑ i ∈ t, f i) p =
          ∑ i ∈ t, laplacianField I (f i) p := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Pi.zero_def]
      exact ⟨contMDiff_const, laplacianField_zero I p⟩
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      rw [laplacianField_add I (hf i) ih.1 p, ih.2]
  exact (h s).2

/-- Coordinate divergence is exactly the area density times the intrinsic
Laplacian, understood as the metric trace of the covariant Hessian. -/
theorem divergence_eq_area_mul_intrinsicTrace {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {z : E} (hz : z ∈ chartU I c) :
    (∑ i, fderiv ℝ (flux I b c f i) z (b i)) =
      RiemannianChartArea.area I b c ((extChartAt I c).symm z) *
        laplacianField I f ((extChartAt I c).symm z) := by
  let p := (extChartAt I c).symm z
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hp : p ∈ (chartAt H c).source := by
    simpa only [p, extChartAt_source] using (extChartAt I c).map_target hz.1
  have ht := IntrinsicChartNorm.inverseGram_trace_eq_intrinsicTrace
    (trivializationAt E (TangentSpace I) c) b
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hp)
    (RiemannianChartHessian.hessianField I f p)
  simp_rw [RiemannianChartFlux.inverse_gramOp_apply I b c p hp] at ht
  rw [divergence_eq_contraction I b c hf hz]
  change (∑ i, ∑ j,
    (RiemannianChartArea.area I b c p * (chartGram I b c p)⁻¹ i j) *
      RiemannianChartHessian.hessianField I f p
        (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) =
    RiemannianChartArea.area I b c p *
      laplacianField I f p
  unfold laplacianField
  rw [← ht]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, chartFrameFib,
    chartFrame_eq_symmL I hp, RiemannianGradient.frame]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  rfl

end SteklovLean.RiemannianSmoothChartFlux

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianSmoothChartFlux.second_eq_hessian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChartFlux.second_eq_hessian_add

/-- info: 'SteklovLean.RiemannianSmoothChartFlux.laplacianField_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChartFlux.laplacianField_add

/-- info: 'SteklovLean.RiemannianSmoothChartFlux.laplacianField_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChartFlux.laplacianField_sum

/-- info: 'SteklovLean.RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace
