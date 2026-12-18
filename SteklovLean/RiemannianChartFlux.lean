module

public import SteklovLean.RiemannianChartArea
public import SteklovLean.ChartDirectionalDerivative
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! # The actual inverse-metric flux of an intrinsic Riemannian surface
The Gram matrix and area are the ones already defining Riemannian volume.
Their inverse contracts the existing intrinsic gradient, and the resulting
area-weighted coefficient matrix is symmetric, positive and has determinant one.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Function
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianChartFlux
open RiemannianChartArea ImmersionChartConormal ChartDirectionalDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The volume Gram matrix equals the Gram matrix of the actual chart frame. -/
theorem chartGram_eq_frame_gram (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    chartGram I b c p i j =
      RiemannianGradient.gram (trivializationAt E (TangentSpace I) c) b i j p := by
  simp only [chartGram_apply, chartFrameFib, chartFrame_eq_symmL I hp,
    RiemannianGradient.gram, RiemannianGradient.frame]
  rfl

theorem gram_symm (p : M) : (chartGram I b c p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, chartGram_apply]
  exact real_inner_comm _ _

theorem inverse_gram_symm (p : M) (i j : Fin 2) :
    (chartGram I b c p)⁻¹ i j = (chartGram I b c p)⁻¹ j i :=
  ((gram_symm I b c p).inv.apply i j).symm

/-- Positivity follows from the genuine fibre metric and invertible chart frame. -/
theorem gram_posDef (p : M) (hp : p ∈ (chartAt H c).source) :
    (chartGram I b c p).PosDef := by
  have hg : chartGram I b c p =
      Matrix.gram ℝ (fun i ↦ chartFrameFib I c p (b i)) := by
    ext i j
    exact chartGram_apply I b c p i j
  have hsemi : (chartGram I b c p).PosSemidef := by
    rw [hg]
    exact Matrix.posSemidef_gram ℝ _
  exact hsemi.posDef_iff_det_ne_zero.mpr
    (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).ne'

theorem area_sq (p : M) (hp : p ∈ (chartAt H c).source) :
    area I b c p ^ 2 = (chartGram I b c p).det :=
  Real.sq_sqrt (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).le

/-- The actual coefficient in the intrinsic weak divergence equation. -/
def fluxCoeff (i j : Fin 2) (p : M) : ℝ :=
  area I b c p * (chartGram I b c p)⁻¹ i j

def fluxMatrix (p : M) : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ fluxCoeff I b c i j p

theorem fluxCoeff_symm (p : M) (i j : Fin 2) :
    fluxCoeff I b c i j p = fluxCoeff I b c j i p := by
  unfold fluxCoeff
  rw [inverse_gram_symm I b c p i j]

theorem fluxCoeff_eq_adjugate_div (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    fluxCoeff I b c i j p = (chartGram I b c p).adjugate i j / area I b c p := by
  have ha := (area_pos I b c p hp).ne'
  rw [fluxCoeff, Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← area_sq I b c p hp]
  field_simp

/-- Ellipticity is derived from the metric, not required as separate input. -/
theorem flux_posDef (p : M) (hp : p ∈ (chartAt H c).source) :
    (fluxMatrix I b c p).PosDef :=
  ((gram_posDef I b c p hp).inv).smul (area_pos I b c p hp)

theorem quadratic_pos (p : M) (hp : p ∈ (chartAt H c).source)
    (ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, ξ i * fluxCoeff I b c i j p * ξ j := by
  have h := (flux_posDef I b c p hp).dotProduct_mulVec_pos hξ
  simpa only [fluxMatrix, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_assoc] using h

/-- In dimension two the genuine area-weighted inverse has determinant one. -/
theorem det_fluxMatrix (p : M) (hp : p ∈ (chartAt H c).source) :
    (fluxMatrix I b c p).det = 1 := by
  change (area I b c p • (chartGram I b c p)⁻¹).det = 1
  rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Fintype.card_fin, area_sq I b c p hp]
  exact mul_inv_cancel₀ (det_chartGram_pos I b
    (by simpa only [extChartAt_source] using hp)).ne'

/-- The existing Gram operator is multiplication by this same metric matrix. -/
theorem gramOp_apply (p : M) (hp : p ∈ (chartAt H c).source) (v : Fin 2 → ℝ) :
    RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p v =
      (chartGram I b c p).mulVec v := by
  funext i
  rw [RiemannianGradient.gramOp_apply]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartGram_eq_frame_gram I b c p hp i j]

theorem inverse_gramOp_apply (p : M) (hp : p ∈ (chartAt H c).source) (v : Fin 2 → ℝ) :
    Ring.inverse (RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p) v =
      (chartGram I b c p)⁻¹.mulVec v := by
  let G := RiemannianGradient.gramOp (trivializationAt E (TangentSpace I) c) b p
  have hG : IsUnit G := RiemannianGradient.isUnit_gramOp _ b (by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp)
  have hdet : IsUnit (chartGram I b c p).det := isUnit_iff_ne_zero.mpr
    (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).ne'
  have hi : Injective (chartGram I b c p).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)
  apply hi
  rw [← gramOp_apply I b c p hp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  change G (Ring.inverse G v) = v
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hG]
  rfl

variable [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The same matrix contracts any cotangent with the existing intrinsic gradient. -/
theorem covector_grad_eq (p : M) (hp : p ∈ (chartAt H c).source)
    (α : TangentSpace I p →L[ℝ] ℝ) (f : M → ℝ) :
    α (ContGrad.grad I f p) =
      ∑ i, ∑ j, (chartGram I b c p)⁻¹ i j * α (chartFrameFib I c p (b j)) * D I b c i f p := by
  have hpbase : p ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  rw [ContGrad.grad_eq_frame_sum_inverse_gramOp_mvfderiv I
    (trivializationAt E (TangentSpace I) c) b hpbase,
    inverse_gramOp_apply I b c p hp]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inverse_gram_symm I b c p j i]
  simp only [D, RiemannianGradient.frame, chartFrameFib, chartFrame_eq_symmL I hp, axis]
  ring_nf
  rfl

end SteklovLean.RiemannianChartFlux

/-- info: 'SteklovLean.RiemannianChartFlux.flux_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartFlux.flux_posDef

/-- info: 'SteklovLean.RiemannianChartFlux.det_fluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartFlux.det_fluxMatrix

/-- info: 'SteklovLean.RiemannianChartFlux.covector_grad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartFlux.covector_grad_eq
