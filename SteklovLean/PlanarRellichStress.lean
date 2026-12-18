module

public import SteklovLean.HalfSpaceRellichStress
public import SteklovLean.PlanarCarlemanPotential

@[expose] public section

/-! # Rellich stress with an arbitrary variable multiplier field

This extends the existing normal-coordinate Rellich calculation to a variable
vector field. The right side contains only first derivatives of the scalar,
except for its original divergence equation. Matrix derivatives remain explicit.
-/

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarRellichStress

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct (energy)
open PlanarTransportIntegration (direction divField)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- The deformation of the multiplier field paired against the scalar gradient. -/
def deformation (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (v : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, ∑ k, flux A v i x * rderiv (V k) i x * rderiv v k x

/-- The actual first derivative of the coefficient matrix along the multiplier. -/
def coefficientDrift (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (v : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ k, ∑ i, ∑ j, V k x * rderiv (fun y ↦ A y i j) k x * rderiv v i x * rderiv v j x

/-- The vector Rellich stress; for V = (1,0) this is the previous normal stress. -/
def stress (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (v : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  2 * (direction V v x * flux A v i x) - V i x * energy A v v x

theorem stress_normal_eq (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → ℝ) (i : Fin 2) (x : Plane) :
    stress A (fun j _ ↦ if j = 0 then 1 else 0) v i x =
      HalfSpaceRellichStress.stress A v i x := by
  fin_cases i <;> simp [stress, HalfSpaceRellichStress.stress, direction, energy,
    flux, rderiv, Fin.sum_univ_two] <;> ring

/-- The full pointwise Rellich identity. All Hessian terms cancel using the
symmetry of the true coefficient and the C2 Hessian of v. -/
theorem divField_stress_eq
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (V : Fin 2 → Plane → ℝ)
    (v : Plane → ℝ) (x : Plane) (hv : ContDiffAt ℝ 2 v x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hV : ∀ i, DifferentiableAt ℝ (V i) x) (hs : (A x).IsSymm) :
    divField (stress A V v) x =
      2 * direction V v x * divergence A v x + 2 * deformation A V v x -
        divField V x * energy A v v x - coefficientDrift A V v x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp (i : Fin 2) : DifferentiableAt ℝ (rderiv v i) x :=
    hfd.clm_apply (differentiableAt_const _)
  have hr (i j : Fin 2) : rderiv (rderiv v i) j x =
      fderiv ℝ (fderiv ℝ v) x (b j) (b i) := by
    unfold rderiv
    have h := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).fderiv
    simpa using DFunLike.congr_fun h (b j)
  have hsecond : rderiv (rderiv v 1) 0 x = rderiv (rderiv v 0) 1 x := by
    rw [hr, hr]
    exact (hv.isSymmSndFDerivAt (by norm_num)).eq (b 0) (b 1)
  have hflux (i : Fin 2) : DifferentiableAt ℝ (flux A v i) x := by
    unfold flux
    fun_prop
  have hdir : DifferentiableAt ℝ (direction V v) x := by
    change DifferentiableAt ℝ (fun y ↦ ∑ i, V i y * rderiv v i y) x
    fun_prop
  have hefun : energy A v v = fun y ↦ ∑ j, ∑ k, A y j k * rderiv v j y * rderiv v k y := by
    funext y
    simp only [energy, flux, rderiv, Fin.sum_univ_two]
    ring
  have henergy : DifferentiableAt ℝ (energy A v v) x := by
    rw [hefun]
    fun_prop
  have hdir' (i : Fin 2) : rderiv (direction V v) i x =
      ∑ k, (rderiv (V k) i x * rderiv v k x + V k x * rderiv (rderiv v k) i x) := by
    change fderiv ℝ (fun y ↦ ∑ k, V k y * rderiv v k y) x (b i) = _
    simp only [Fin.sum_univ_two]
    have hd (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ V k y * rderiv v k y) x := (hV k).mul (hp k)
    rw [fderiv_fun_add (hd 0) (hd 1),
      fderiv_fun_mul (hV 0) (hp 0), fderiv_fun_mul (hV 1) (hp 1)]
    simp only [rderiv, add_apply, smul_apply, smul_eq_mul]
    ring
  have henergy' (i : Fin 2) : rderiv (energy A v v) i x =
      ∑ j, ∑ k, (rderiv (fun y ↦ A y j k) i x * rderiv v j x * rderiv v k x +
        A x j k * rderiv (rderiv v j) i x * rderiv v k x +
        A x j k * rderiv v j x * rderiv (rderiv v k) i x) := by
    rw [hefun]
    unfold rderiv
    simp only [Fin.sum_univ_two]
    repeat' rw [fderiv_fun_add]
    all_goals try fun_prop
    repeat' rw [fderiv_fun_mul]
    all_goals try fun_prop
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hrow (i : Fin 2) : rderiv (stress A V v i) i x =
      2 * (rderiv (direction V v) i x * flux A v i x +
        direction V v x * rderiv (flux A v i) i x) -
        rderiv (V i) i x * energy A v v x - V i x * rderiv (energy A v v) i x := by
    change fderiv ℝ (fun y ↦ 2 * (direction V v y * flux A v i y) - V i y * energy A v v y)
      x (b i) = _
    have hd : DifferentiableAt ℝ (fun y ↦ direction V v y * flux A v i y) x := hdir.mul (hflux i)
    have he : DifferentiableAt ℝ (fun y ↦ V i y * energy A v v y) x := (hV i).mul henergy
    rw [fderiv_fun_sub (hd.const_mul 2) he, fderiv_const_mul hd 2,
      fderiv_fun_mul hdir (hflux i), fderiv_fun_mul (hV i) henergy]
    simp only [rderiv, sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  change (∑ i, rderiv (stress A V v i) i x) = _
  simp_rw [hrow, hdir', henergy']
  change _ = 2 * direction V v x * (∑ i, rderiv (flux A v i) i x) + _ - _ - _
  simp only [deformation, coefficientDrift, direction, divField, energy, Fin.sum_univ_two]
  simp only [flux, Fin.sum_univ_two]
  simp only [rderiv] at hsecond ⊢
  rw [hsecond]
  have hs10 : A x 1 0 = A x 0 1 := hs.apply 0 1
  rw [hs10]
  ring

end SteklovLean.PlanarRellichStress

/-- info: 'SteklovLean.PlanarRellichStress.divField_stress_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichStress.divField_stress_eq
