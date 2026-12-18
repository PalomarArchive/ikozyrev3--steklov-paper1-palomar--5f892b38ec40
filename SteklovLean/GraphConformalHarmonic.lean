module

public import SteklovLean.ConformalSecondTrace
public import SteklovLean.ConformalInverseTrace
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! # The original minimal graph equation in a genuine conformal chart

The graph height and both inverse base coordinates become classically
harmonic. This is a pointwise calculation with the original height and actual
chart derivatives, without any weighted-space or weak-kernel premise.
-/
noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology Laplacian RealInnerProductSpace
namespace SteklovLean.GraphConformalHarmonic
open RegularEndGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem derivative_right_inverse (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    {y : E} (hy : y ∈ e.target) (v : E) :
    fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v := by
  have h := ((he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt
    (by norm_num)).hasFDerivAt.comp y
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
  have heq : (id : E → E) =ᶠ[𝓝 y] e ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (e.right_inv hz).symm
  have hd := (h.congr_of_eventuallyEq heq).fderiv
  rw [fderiv_id] at hd
  exact (congrArg (fun L ↦ L v) hd).symm

/-- An actual C2 conformal chart for the given graph carries its original
minimal graph equation to true harmonicity of its inverse base and height. -/
theorem harmonic_inverse_and_height (b : OrthonormalBasis (Fin 2) ℝ E)
    (f : E → ℝ) (e : OpenPartialHomeomorph E E)
    (hf : ContDiffOn ℝ 2 f e.source)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    (c : E → ℝ) (hc : ∀ x ∈ e.source, 0 < c x)
    (hm : ∀ x ∈ e.source, ∀ a d,
      inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) = c x * graphPullbackMetric (fderiv ℝ f x) a d)
    (hminimal : ∀ x ∈ e.source,
      (1 + (fderiv ℝ f x (b 1)) ^ 2) * fderiv ℝ (fderiv ℝ f) x (b 0) (b 0) -
        2 * fderiv ℝ f x (b 0) * fderiv ℝ f x (b 1) * fderiv ℝ (fderiv ℝ f) x (b 0) (b 1) +
        (1 + (fderiv ℝ f x (b 0)) ^ 2) * fderiv ℝ (fderiv ℝ f) x (b 1) (b 1) = 0) :
    HarmonicOnNhd e.symm e.target ∧ HarmonicOnNhd (f ∘ e.symm) e.target := by
  let X := graphMap f ∘ e.symm
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let P₀ : WithLp 2 (E × ℝ) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp A.toContinuousLinearMap
  let P₁ : WithLp 2 (E × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp A.toContinuousLinearMap
  have hfg : ContDiffOn ℝ 2 (f ∘ e.symm) e.target := hf.comp hi (fun _ h ↦ e.map_target h)
  have hX : ContDiffOn ℝ 2 X e.target :=
    A.symm.contDiff.contDiffOn.comp (hi.prodMk hfg) (mapsTo_univ _ _)
  have hDX {y : E} (hy : y ∈ e.target) :
      fderiv ℝ X y = (graphDifferential (fderiv ℝ f (e.symm y))).comp (fderiv ℝ e.symm y) := by
    have H := (hasFDerivAt_graphMap
      ((hf.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt
        (by norm_num)).hasFDerivAt).comp y
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    exact H.fderiv
  have hKL {y : E} (hy : y ∈ e.target) (v : E) :
      fderiv ℝ e.symm y (fderiv ℝ e (e.symm y) v) = v := by
    have h := derivative_right_inverse e.symm hi he (e.map_target hy) v
    simpa only [OpenPartialHomeomorph.symm_symm, e.right_inv hy] using h
  have hmetric {y : E} (hy : y ∈ e.target) (a d : E) :
      inner ℝ (fderiv ℝ X y a) (fderiv ℝ X y d) = (c (e.symm y))⁻¹ * inner ℝ a d := by
    rw [hDX hy]
    change graphPullbackMetric (fderiv ℝ f (e.symm y)) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y d) = _
    have h := hm (e.symm y) (e.map_target hy) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y d)
    rw [derivative_right_inverse e he hi hy, derivative_right_inverse e he hi hy] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (hc _ (e.map_target hy)).ne', one_mul]
  have hzero : ∀ y ∈ e.target, (Δ (e.symm : E → E)) y = 0 ∧ (Δ (f ∘ e.symm)) y = 0 := by
    intro y hy
    have hfy := hf.contDiffAt (e.open_source.mem_nhds (e.map_target hy))
    have hiy := hi.contDiffAt (e.open_target.mem_nhds hy)
    have hXy := hX.contDiffAt (e.open_target.mem_nhds hy)
    have htrace := ConformalInverseTrace.trace_eq_zero b (fderiv ℝ f (e.symm y))
      (fderiv ℝ (fderiv ℝ f) (e.symm y)) (hfy.isSymmSndFDerivAt (by norm_num))
      (fderiv ℝ e (e.symm y)) (fderiv ℝ e.symm y) (hKL hy) (c (e.symm y))
      (by simpa only [graphPullbackMetric_apply] using hm (e.symm y) (e.map_target hy))
      (hminimal _ (e.map_target hy))
    have hheight : (Δ (f ∘ e.symm)) y = fderiv ℝ f (e.symm y) ((Δ (e.symm : E → E)) y) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e.symm) b,
        laplacian_eq_iteratedFDeriv_orthonormalBasis e.symm b]
      simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [LaplacianComposition.second_chain hfy hiy, LaplacianComposition.second_chain hfy hiy, map_add]
      linarith
    have hP₀ : P₀ ((Δ X) y) = (Δ (e.symm : E → E)) y := hXy.laplacian_CLM_comp_left.symm
    have hP₁ : P₁ ((Δ X) y) = (Δ (f ∘ e.symm)) y := hXy.laplacian_CLM_comp_left.symm
    have htangent : (Δ X) y = graphDifferential (fderiv ℝ f (e.symm y)) ((Δ (e.symm : E → E)) y) := by
      apply A.injective
      apply Prod.ext
      · exact hP₀
      · exact hP₁.trans hheight
    have hn := ConformalSecondTrace.inner_laplacian_fderiv_eq_zero b hXy
      (by filter_upwards [e.open_target.mem_nhds hy] with z hz; exact ⟨_, hmetric hz⟩)
      (fderiv ℝ e (e.symm y) ((Δ (e.symm : E → E)) y))
    rw [hDX hy] at hn
    change inner ℝ ((Δ X) y)
      (graphDifferential (fderiv ℝ f (e.symm y))
        (fderiv ℝ e.symm y (fderiv ℝ e (e.symm y) ((Δ (e.symm : E → E)) y)))) = 0 at hn
    rw [hKL hy, ← htangent] at hn
    have hZ : (Δ X) y = 0 := inner_self_eq_zero.mp hn
    have hbase : (Δ (e.symm : E → E)) y = 0 := hP₀.symm.trans (by rw [hZ, map_zero])
    exact ⟨hbase, by rw [hheight, hbase, map_zero]⟩
  constructor
  · intro y hy
    refine ⟨hi.contDiffAt (e.open_target.mem_nhds hy), ?_⟩
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (hzero z hz).1
  · intro y hy
    refine ⟨hfg.contDiffAt (e.open_target.mem_nhds hy), ?_⟩
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (hzero z hz).2

end SteklovLean.GraphConformalHarmonic

/-- info: 'SteklovLean.GraphConformalHarmonic.harmonic_inverse_and_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GraphConformalHarmonic.harmonic_inverse_and_height
