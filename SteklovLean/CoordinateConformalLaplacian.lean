module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Conformal scaling of a coordinate Laplace--Beltrami operator

In a two-dimensional coordinate chart the Laplace--Beltrami operator has
divergence form

`rho⁻¹ ∂ᵢ (rho * aⁱʲ * ∂ⱼ f)`,

where `rho = sqrt(det g)` and `a = g⁻¹`.  Under `g ↦ phi * g`, the
two-dimensional density and inverse metric transform as
`rho ↦ phi * rho` and `a ↦ phi⁻¹ * a`; hence the entire flux inside
the derivative is unchanged.  This module formalizes that cancellation for
arbitrary coefficient fields.  Relating this coordinate operator to two
intrinsic `RiemannianBundle` instances is a separate geometric bridge.
-/

noncomputable section

open scoped BigOperators

namespace SteklovLean.CoordinateConformalLaplacian

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι]

/-- A coordinate divergence-form Laplace--Beltrami expression.  The basis
vectors and the inverse metric coefficients are explicit so the definition
does not install a second norm or inner-product instance on the model space. -/
def laplacian (basis : ι → E) (rho : E → ℝ)
    (inverseMetric : ι → ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (rho x)⁻¹ * ∑ i, fderiv ℝ
    (fun y ↦ rho y * ∑ j, inverseMetric i j y * fderiv ℝ f y (basis j))
    x (basis i)

/-- In dimension two, simultaneous scaling of the volume density by `phi`
and of the inverse metric by `phi⁻¹` multiplies the coordinate
Laplace--Beltrami operator by `phi⁻¹`.  No differentiability assumption on
`phi` is needed after the pointwise flux cancellation. -/
theorem laplacian_conformal
    (basis : ι → E) (rho phi : E → ℝ)
    (inverseMetric : ι → ι → E → ℝ) (f : E → ℝ) (x : E)
    (hphi : ∀ y, phi y ≠ 0) :
    laplacian basis (fun y ↦ phi y * rho y)
        (fun i j y ↦ (phi y)⁻¹ * inverseMetric i j y) f x =
      (phi x)⁻¹ * laplacian basis rho inverseMetric f x := by
  have hflux (i : ι) :
      (fun y ↦ (phi y * rho y) *
        ∑ j, (phi y)⁻¹ * inverseMetric i j y *
          fderiv ℝ f y (basis j)) =
      (fun y ↦ rho y *
        ∑ j, inverseMetric i j y * fderiv ℝ f y (basis j)) := by
    funext y
    calc
      (phi y * rho y) *
          ∑ j, (phi y)⁻¹ * inverseMetric i j y *
            fderiv ℝ f y (basis j) =
        (phi y * rho y) * ((phi y)⁻¹ *
          ∑ j, inverseMetric i j y * fderiv ℝ f y (basis j)) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = rho y *
          ∑ j, inverseMetric i j y * fderiv ℝ f y (basis j) := by
            field_simp [hphi y]
  unfold laplacian
  simp_rw [hflux]
  rw [mul_inv, mul_assoc]

/-- Zero-set version used for conformal invariance of harmonicity. -/
theorem laplacian_conformal_eq_zero_iff
    (basis : ι → E) (rho phi : E → ℝ)
    (inverseMetric : ι → ι → E → ℝ) (f : E → ℝ) (x : E)
    (hphi : ∀ y, phi y ≠ 0) :
    laplacian basis (fun y ↦ phi y * rho y)
        (fun i j y ↦ (phi y)⁻¹ * inverseMetric i j y) f x = 0 ↔
      laplacian basis rho inverseMetric f x = 0 := by
  rw [laplacian_conformal basis rho phi inverseMetric f x hphi, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (hphi x))

/-- In two dimensions the determinant of a conformally scaled metric matrix
acquires the square of the conformal factor. -/
theorem det_smul_fin_two (c : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • g).det = c ^ 2 * g.det := by
  convert Matrix.det_smul g c using 1
  norm_num

/-- For a positive conformal factor the Riemannian coordinate density
`sqrt(det g)` scales by the factor itself. -/
theorem sqrt_det_smul_fin_two (c : ℝ) (hc : 0 < c)
    (g : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (c • g).det = c * Real.sqrt g.det := by
  rw [det_smul_fin_two c g, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- The nonsingular-inverse operation scales by the reciprocal conformal factor.  The identity
also holds when the matrix is singular, because both nonsingular inverses then vanish. -/
theorem inv_smul_fin_two (c : ℝ) (hc : c ≠ 0)
    (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
  by_cases hg : IsUnit g.det
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa using Matrix.inv_smul g c hg
  · have hdet : g.det = 0 := by
      by_contra hn
      exact hg (isUnit_iff_ne_zero.mpr hn)
    have hscaled : ¬ IsUnit (c • g).det := by
      rw [det_smul_fin_two, hdet]
      simp
    rw [Matrix.nonsing_inv_apply_not_isUnit g hg,
      Matrix.nonsing_inv_apply_not_isUnit (c • g) hscaled, smul_zero]

/-- The ordinary coordinate formula associated with an arbitrary
non-singular two-dimensional metric matrix field. -/
def metricLaplacian (basis : Fin 2 → E)
    (g : E → Matrix (Fin 2) (Fin 2) ℝ) (f : E → ℝ) (x : E) : ℝ :=
  laplacian basis (fun y ↦ Real.sqrt (g y).det)
    (fun i j y ↦ (g y)⁻¹ i j) f x

/-- Arbitrary-metric coordinate form of the two-dimensional identity
`Δ_(phi g) f = phi⁻¹ Δ_g f`. -/
theorem metricLaplacian_conformal (basis : Fin 2 → E)
    (g : E → Matrix (Fin 2) (Fin 2) ℝ) (phi : E → ℝ)
    (f : E → ℝ) (x : E) (hphi : ∀ y, 0 < phi y) :
    metricLaplacian basis (fun y ↦ phi y • g y) f x =
      (phi x)⁻¹ * metricLaplacian basis g f x := by
  have hrho :
      (fun y ↦ Real.sqrt ((phi y • g y).det)) =
        (fun y ↦ phi y * Real.sqrt (g y).det) := by
    funext y
    exact sqrt_det_smul_fin_two (phi y) (hphi y) (g y)
  have hinv :
      (fun i j y ↦ (phi y • g y)⁻¹ i j) =
        (fun i j y ↦ (phi y)⁻¹ * (g y)⁻¹ i j) := by
    funext i j y
    have h := inv_smul_fin_two (phi y) (hphi y).ne' (g y)
    exact congrFun (congrFun h i) j
  unfold metricLaplacian
  rw [hrho, hinv]
  exact laplacian_conformal basis (fun y ↦ Real.sqrt (g y).det) phi
    (fun i j y ↦ (g y)⁻¹ i j) f x (fun y ↦ (hphi y).ne')

end SteklovLean.CoordinateConformalLaplacian

section AxiomCheck

/-- info: 'SteklovLean.CoordinateConformalLaplacian.laplacian_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateConformalLaplacian.laplacian_conformal

/-- info: 'SteklovLean.CoordinateConformalLaplacian.laplacian_conformal_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateConformalLaplacian.laplacian_conformal_eq_zero_iff

/-- info: 'SteklovLean.CoordinateConformalLaplacian.metricLaplacian_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateConformalLaplacian.metricLaplacian_conformal

end AxiomCheck
