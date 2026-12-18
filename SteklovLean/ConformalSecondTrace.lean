module

public import SteklovLean.LaplacianComposition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! # The Laplacian of a genuine conformal parametrization is normal

Differentiating the actual metric identities cancels the tangential part of
the second derivative trace. No differentiability of a supplied conformal
factor, and no minimality or harmonicity of the map, is assumed.
-/
noncomputable section
open Filter InnerProductSpace
open scoped ContDiff Topology Laplacian RealInnerProductSpace
namespace SteklovLean.ConformalSecondTrace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The true second derivative trace of a C2 conformal map from a Euclidean
plane is orthogonal to every actual first derivative. -/
theorem inner_laplacian_fderiv_eq_zero (b : OrthonormalBasis (Fin 2) ℝ E)
    {X : E → V} {x : E} (hX : ContDiffAt ℝ 2 X x)
    (hm : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, ∀ a d : E,
      inner ℝ (fderiv ℝ X y a) (fderiv ℝ X y d) = c * inner ℝ a d) (v : E) :
    inner ℝ ((Δ X) x) (fderiv ℝ X x v) = 0 := by
  let D := fderiv ℝ X x
  let B := fderiv ℝ (fderiv ℝ X) x
  have hD := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hi (i : Fin 2) := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
  have hdiag : (fun y ↦ inner ℝ (fderiv ℝ X y (b 0)) (fderiv ℝ X y (b 0))) =ᶠ[𝓝 x]
      (fun y ↦ inner ℝ (fderiv ℝ X y (b 1)) (fderiv ℝ X y (b 1))) := by
    filter_upwards [hm] with y hy
    obtain ⟨c, hc⟩ := hy
    rw [hc, hc, b.inner_eq_one, b.inner_eq_one]
  have hcross : (fun y ↦ inner ℝ (fderiv ℝ X y (b 0)) (fderiv ℝ X y (b 1))) =ᶠ[𝓝 x]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hm] with y hy
    obtain ⟨c, hc⟩ := hy
    rw [hc, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  have hderiv (i j : Fin 2) (a : E) :
      fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ X y (b i)) (fderiv ℝ X y (b j))) x a =
        inner ℝ (B a (b i)) (D (b j)) + inner ℝ (D (b i)) (B a (b j)) := by
    have h := (hi i).inner (𝕜 := ℝ) (hi j)
    simpa [D, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      real_inner_comm, add_comm] using congrArg (fun L ↦ L a) h.fderiv
  have hd0 := congrArg (fun L ↦ L (b 0)) (hdiag.fderiv_eq (𝕜 := ℝ))
  have hd1 := congrArg (fun L ↦ L (b 1)) (hdiag.fderiv_eq (𝕜 := ℝ))
  have hc0 := congrArg (fun L ↦ L (b 0)) (hcross.fderiv_eq (𝕜 := ℝ))
  have hc1 := congrArg (fun L ↦ L (b 1)) (hcross.fderiv_eq (𝕜 := ℝ))
  simp only [hderiv] at hd0 hd1 hc0 hc1
  have hz : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  rw [hz, zero_apply] at hc0 hc1
  have hsym : B (b 1) (b 0) = B (b 0) (b 1) :=
    hX.isSymmSndFDerivAt (by norm_num) _ _
  rw [hsym] at hd1 hc1
  have h0 : inner ℝ (B (b 0) (b 0) + B (b 1) (b 1)) (D (b 0)) = 0 := by
    simp only [inner_add_left, real_inner_comm] at hd0 hc1 ⊢
    linarith
  have h1 : inner ℝ (B (b 0) (b 0) + B (b 1) (b 1)) (D (b 1)) = 0 := by
    simp only [inner_add_left, real_inner_comm] at hd1 hc0 ⊢
    linarith
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis X b]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change inner ℝ (B (b 0) (b 0) + B (b 1) (b 1)) (D v) = 0
  rw [← b.sum_repr v]
  simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_right, real_inner_smul_right, h0, h1,
    mul_zero, add_zero]

end SteklovLean.ConformalSecondTrace

/-- info: 'SteklovLean.ConformalSecondTrace.inner_laplacian_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSecondTrace.inner_laplacian_fderiv_eq_zero
