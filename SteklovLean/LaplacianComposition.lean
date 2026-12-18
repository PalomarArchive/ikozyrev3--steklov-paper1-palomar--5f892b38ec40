module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Actual second derivatives under a change of coordinates

The chain rule is proved for Fréchet derivatives, and the Laplacian uses the
actual inner product. In particular the source of a coordinate change cannot
be replaced by a product carrying a different norm.
-/
noncomputable section
open Filter InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace SteklovLean.LaplacianComposition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual second derivative chain rule, requiring smoothness only near
the point and its image. -/
theorem second_chain {f : F → G} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (a b : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x a b =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x a) (fderiv ℝ g x b) +
        fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x a b) := by
  have heq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x]
      (fun y ↦ (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.preimage_mem_nhds (hf.eventually (by simp))] with y hy hfy
    change ContDiffAt ℝ 2 f (g y) at hfy
    exact fderiv_comp y (hfy.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num))
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hDf.hasFDerivAt.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hDg.hasFDerivAt
  have hsecond := (heq.fderiv_eq (𝕜 := ℝ)).trans h.fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, add_comm] using congrArg (fun L ↦ L a b) hsecond

section Isometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An isometry of the domain preserves the genuine Laplacian, with no
global smoothness hypothesis. -/
theorem laplacian_isometry (e : E ≃ₗᵢ[ℝ] F) (f : F → G) (x : E) :
    (Δ (f ∘ e)) x = (Δ f) (e x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map e)]
  apply Finset.sum_congr rfl
  intro i _
  have h := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
    (s := Set.univ) uniqueDiffOn_univ (x := x) (Set.mem_univ _) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ 2 (f ∘ e) x = _ at h
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

end Isometry

private theorem complex_bilinear_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z z + B (z * Complex.I) (z * Complex.I) =
      ‖z‖ ^ 2 * (B 1 1 + B Complex.I Complex.I) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.re_add_im]
  have hzI : z * Complex.I = (-z.im) • (1 : ℂ) + z.re • Complex.I := by
    apply Complex.ext <;> simp
  rw [Complex.sq_norm, Complex.normSq_apply, hzI]
  conv_lhs => arg 1; rw [hz]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The genuine Laplacian chain rule for an analytic planar coordinate map.
The derivative factor is computed from that map, not supplied as a premise. -/
theorem laplacian_analytic {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (g z)) (hg : AnalyticAt ℂ g z) :
    (Δ (f ∘ g)) z = ‖deriv g z‖ ^ 2 * (Δ f) (g z) := by
  have hgR : ContDiffAt ℝ 2 g z := hg.contDiffAt.restrict_scalars ℝ
  have hd := hg.differentiableAt.hasDerivAt.complexToReal_fderiv.fderiv
  have h1 : fderiv ℝ g z 1 = deriv g z := by rw [hd]; simp
  have hI : fderiv ℝ g z Complex.I = deriv g z * Complex.I := by
    rw [hd]; simp [smul_eq_mul]
  have hzero : fderiv ℝ (fderiv ℝ g) z 1 1 +
      fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I = 0 := by
    have h := hg.harmonicAt.2.self_of_nhds
    simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply] using h
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [second_chain hf hgR, second_chain hf hgR, h1, hI]
  calc
    _ = (fderiv ℝ (fderiv ℝ f) (g z) (deriv g z) (deriv g z) +
        fderiv ℝ (fderiv ℝ f) (g z) (deriv g z * Complex.I) (deriv g z * Complex.I)) +
        fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z 1 1 +
          fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I) := by rw [map_add]; ring
    _ = _ := by rw [hzero, map_zero, add_zero, complex_bilinear_trace]

end SteklovLean.LaplacianComposition

/-- info: 'SteklovLean.LaplacianComposition.second_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LaplacianComposition.second_chain

/-- info: 'SteklovLean.LaplacianComposition.laplacian_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LaplacianComposition.laplacian_isometry

/-- info: 'SteklovLean.LaplacianComposition.laplacian_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LaplacianComposition.laplacian_analytic
