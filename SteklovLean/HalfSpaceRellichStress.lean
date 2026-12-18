module

public import SteklovLean.HalfSpaceDivergenceExpansion

@[expose] public section

/-!
# The pointwise Rellich stress identity in boundary coordinates

This is the calculus core of the boundary multiplier estimate.  Its right
hand side contains the divergence forcing and coefficient derivatives times
only first derivatives of the scalar.  In particular, it does not introduce
the second-order coefficient error produced by freezing the operator.
-/

noncomputable section

open Set Module
open scoped ContDiff BigOperators

namespace SteklovLean.HalfSpaceRellichStress

open PlanarFluxReflection HalfSpaceDivergenceExpansion

local notation "b" => Basis.finTwoProd ℝ

def rderiv (f : Plane → ℝ) (i : Fin 2) (z : Plane) : ℝ :=
  fderiv ℝ f z (b i)

/-- The Rellich stress associated with the normal coordinate direction. -/
def stress (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (f : Plane → ℝ) (i : Fin 2) (z : Plane) : ℝ :=
  2 * (rderiv f 0 z * flux A f i z) -
    if i = 0 then ∑ j, ∑ k, A z j k * rderiv f j z * rderiv f k z else 0

/-- Pointwise divergence identity for the Rellich stress.  Symmetry cancels
all second derivatives, leaving only the equation and a first-jet coefficient
error. -/
theorem sum_rderiv_stress_eq
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (f : Plane → ℝ) (z : Plane)
    (hf : ContDiffAt ℝ 2 f z)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) z)
    (hsymm : ∀ i j, A z i j = A z j i) :
    (∑ i, rderiv (stress A f i) i z) =
      2 * rderiv f 0 z * (∑ i, rderiv (flux A f i) i z) -
        ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp (i : Fin 2) : DifferentiableAt ℝ (rderiv f i) z := by
    exact hfd.clm_apply (differentiableAt_const _)
  have hrderiv (i j : Fin 2) :
      rderiv (rderiv f i) j z = fderiv ℝ (fderiv ℝ f) z (b j) (b i) := by
    unfold rderiv
    have h := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) z)).fderiv
    simpa using DFunLike.congr_fun h (b j)
  have hsecond (i j : Fin 2) :
      fderiv ℝ (fderiv ℝ f) z (b i) (b j) =
        fderiv ℝ (fderiv ℝ f) z (b j) (b i) :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq (b i) (b j)
  have hflux (i : Fin 2) : DifferentiableAt ℝ (flux A f i) z := by
    unfold flux
    fun_prop
  have hprod (i : Fin 2) :
      rderiv (fun y ↦ 2 * (rderiv f 0 y * flux A f i y)) i z =
        2 * rderiv f 0 z * rderiv (flux A f i) i z +
          2 * rderiv (rderiv f 0) i z * flux A f i z := by
    unfold rderiv
    change (fderiv ℝ ((fun _ : Plane ↦ (2 : ℝ)) *
      ((rderiv f 0) * flux A f i)) z) (b i) = _
    rw [fderiv_mul (differentiableAt_const (c := (2 : ℝ)))
      ((hp 0).mul (hflux i))]
    rw [fderiv_mul (hp 0) (hflux i)]
    simp only [_root_.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hc : fderiv ℝ (fun _ : Plane ↦ (2 : ℝ)) z = 0 := by simp
    rw [hc]
    simp only [zero_apply, Pi.mul_apply, mul_zero, add_zero,
      rderiv]
    rw [show rderiv f 0 = fun z ↦ (fderiv ℝ f z) (b 0) by rfl]
    ring
  have henergy :
      rderiv (fun y ↦ ∑ j, ∑ k, A y j k * rderiv f j y * rderiv f k y) 0 z =
        ∑ j, ∑ k,
          (rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z +
            A z j k * rderiv (rderiv f j) 0 z * rderiv f k z +
            A z j k * rderiv f j z * rderiv (rderiv f k) 0 z) := by
    unfold rderiv
    simp only [Fin.sum_univ_two]
    repeat' rw [fderiv_fun_add]
    all_goals try fun_prop
    repeat' rw [fderiv_fun_mul]
    all_goals try fun_prop
    simp only [_root_.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hrsub (g h : Plane → ℝ) (i : Fin 2)
      (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
      rderiv (fun y ↦ g y - h y) i z = rderiv g i z - rderiv h i z := by
    unfold rderiv
    rw [fderiv_fun_sub hg hh]
    rfl
  have hs0 : rderiv (stress A f 0) 0 z =
      (2 * rderiv f 0 z * rderiv (flux A f 0) 0 z +
        2 * rderiv (rderiv f 0) 0 z * flux A f 0 z) -
      ∑ j, ∑ k,
        (rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z +
          A z j k * rderiv (rderiv f j) 0 z * rderiv f k z +
          A z j k * rderiv f j z * rderiv (rderiv f k) 0 z) := by
    rw [show stress A f 0 = fun y ↦
        2 * (rderiv f 0 y * flux A f 0 y) -
          ∑ j, ∑ k, A y j k * rderiv f j y * rderiv f k y by
      funext y
      simp [stress]]
    rw [hrsub]
    · rw [hprod, henergy]
    · fun_prop
    · fun_prop
  have hs1 : rderiv (stress A f 1) 1 z =
      2 * rderiv f 0 z * rderiv (flux A f 1) 1 z +
        2 * rderiv (rderiv f 0) 1 z * flux A f 1 z := by
    rw [show stress A f 1 = fun y ↦ 2 * (rderiv f 0 y * flux A f 1 y) by
      funext y
      simp [stress]]
    exact hprod 1
  simp only [Fin.sum_univ_two, hs0, hs1]
  simp only [rderiv] at hrderiv ⊢
  simp_rw [hrderiv]
  simp only [flux, Fin.sum_univ_two]
  rw [hsecond 1 0]
  simp only [hsymm 1 0]
  ring

/-- For a symmetric coefficient matrix the normal boundary stress has no
mixed term: it is the normal energy minus the tangential energy. -/
theorem stress_zero_eq (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (f : Plane → ℝ) (z : Plane) (hsymm : A z 1 0 = A z 0 1) :
    stress A f 0 z =
      A z 0 0 * rderiv f 0 z ^ 2 - A z 1 1 * rderiv f 1 z ^ 2 := by
  unfold rderiv
  simp only [stress, flux, Fin.sum_univ_two, ↓reduceIte]
  rw [hsymm]
  simp only [rderiv]
  ring

end SteklovLean.HalfSpaceRellichStress

/-- info: 'SteklovLean.HalfSpaceRellichStress.sum_rderiv_stress_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichStress.sum_rderiv_stress_eq

/-- info: 'SteklovLean.HalfSpaceRellichStress.stress_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichStress.stress_zero_eq
