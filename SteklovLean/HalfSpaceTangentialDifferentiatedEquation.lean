module

public import SteklovLean.HalfSpaceWeakFirstGreen
public import SteklovLean.WeakMixedDerivativeRecovery

@[expose] public section

/-! # Tangential differentiation of a half-space weak equation

The flat boundary is invariant in the tangential coordinate.  Consequently
the tangential derivative of a smooth zero-Dirichlet test is again an
admissible zero-Dirichlet test.  Applying the original equation to that test
and the first-order Green identity to every flux component gives the weak
equation for the tangential derivatives of the flux and load.  All fields are
actual L² data supplied by first-order approximations.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal BigOperators

namespace SteklovLean.HalfSpaceTangentialDifferentiatedEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstGreen

local notation "ν" => volume.restrict upperHalfPlane

private theorem tangential_derivative_boundary_zero
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ t, φ (boundaryPoint t) = 0) (t : ℝ) :
    fderiv ℝ φ (boundaryPoint t) (coordinateAxis 1) = 0 := by
  have hp : HasDerivAt boundaryPoint (coordinateAxis 1) t := by
    have he : boundaryPoint = fun s : ℝ ↦ s • coordinateAxis 1 := by
      funext s i
      fin_cases i <;> simp [boundaryPoint, coordinateAxis_apply]
    rw [he]
    simpa using (hasDerivAt_id t).smul_const (coordinateAxis 1)
  have hd := (hφ.differentiable (by simp) (boundaryPoint t)).hasFDerivAt.comp_hasDerivAt t hp
  have he : φ ∘ boundaryPoint = (fun _ : ℝ ↦ (0 : ℝ)) := funext hzero
  have hh := hd.deriv
  rw [he] at hh
  simpa using hh.symm

variable {A : Fin 2 → CoordinatePlane → ℝ}
  {dA : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  {ρ : CoordinatePlane → ℝ} {dρ : Fin 2 → CoordinatePlane → ℝ}

/-- Tangential differentiation of a divergence-form weak equation on the
closed half-plane.  The conclusion has exactly the flux/load form consumed
by the boundary energy cycle. -/
theorem equation
    (fluxData : ∀ i, Approx (A i) (dA i))
    (loadData : Approx ρ dρ)
    (U : Set CoordinatePlane)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i : Fin 2,
          A i x * fderiv ℝ ψ x (coordinateAxis i) ∂ν) =
        ∫ x, ρ x * ψ x ∂ν)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hzero : ∀ t, φ (boundaryPoint t) = 0)
    (hsupport : tsupport φ ∩ upperHalfPlane ⊆ U) :
    (∫ x, ∑ i : Fin 2,
        dA i 1 x * fderiv ℝ φ x (coordinateAxis i) ∂ν) =
      ∫ x, dρ 1 x * φ x ∂ν := by
  let ψ : CoordinatePlane → ℝ :=
    fun x ↦ fderiv ℝ φ x (coordinateAxis 1)
  have hψ : ContDiff ℝ ∞ ψ :=
    EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis 1)
  have hψc : HasCompactSupport ψ :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis 1)
  have hψzero : ∀ t, ψ (boundaryPoint t) = 0 :=
    tangential_derivative_boundary_zero hφ hzero
  have hψsupport : tsupport ψ ∩ upperHalfPlane ⊆ U := by
    intro x hx
    exact hsupport ⟨(tsupport_fderiv_apply_subset ℝ (coordinateAxis 1)) hx.1, hx.2⟩
  have ho := horig ψ hψ hψc hψzero hψsupport
  have hφd (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2 ν :=
    (((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))).restrict _)
  have hψd (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ ψ x (coordinateAxis i)) 2 ν :=
    (((EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))).restrict _)
  have hleftInt (i : Fin 2) : Integrable
      (fun x ↦ A i x * fderiv ℝ ψ x (coordinateAxis i)) ν :=
    (fluxData i).value_memLp.integrable_mul (hψd i)
  have hrightInt (i : Fin 2) : Integrable
      (fun x ↦ dA i 1 x * fderiv ℝ φ x (coordinateAxis i)) ν :=
    ((fluxData i).first_memLp 1).integrable_mul (hφd i)
  have hi (i : Fin 2) :
      (∫ x, A i x * fderiv ℝ ψ x (coordinateAxis i) ∂ν) =
        -(∫ x, dA i 1 x * fderiv ℝ φ x (coordinateAxis i) ∂ν) := by
    have hg := firstGreen (fluxData i) 1
      (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i))
      (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))
    calc
      (∫ x, A i x * fderiv ℝ ψ x (coordinateAxis i) ∂ν) =
          ∫ x, A i x * fderiv ℝ
            (fun y ↦ fderiv ℝ φ y (coordinateAxis i)) x
              (coordinateAxis 1) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ congrArg (A i x * ·)
          (WeakMixedDerivativeRecovery.test_commute φ hφ
            (coordinateAxis 1) (coordinateAxis i) x)
      _ = -(∫ x, dA i 1 x * fderiv ℝ φ x (coordinateAxis i) ∂ν) := by
        simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_zero,
          zero_sub] using hg
  have hleft :
      (∫ x, ∑ i : Fin 2,
          A i x * fderiv ℝ ψ x (coordinateAxis i) ∂ν) =
        -(∫ x, ∑ i : Fin 2,
          dA i 1 x * fderiv ℝ φ x (coordinateAxis i) ∂ν) := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hleftInt i),
      integral_finsetSum Finset.univ (fun i _ ↦ hrightInt i),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  have hload := firstGreen loadData 1 hφ hφc
  have hright : (∫ x, ρ x * ψ x ∂ν) =
      -(∫ x, dρ 1 x * φ x ∂ν) := by
    simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_zero,
      zero_sub, ψ] using hload
  rw [hleft, hright] at ho
  exact neg_injective ho

end SteklovLean.HalfSpaceTangentialDifferentiatedEquation

/-- info: 'SteklovLean.HalfSpaceTangentialDifferentiatedEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialDifferentiatedEquation.equation
