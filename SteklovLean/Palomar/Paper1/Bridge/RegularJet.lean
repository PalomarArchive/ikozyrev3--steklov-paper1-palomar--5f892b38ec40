module

public import SteklovLean.Palomar.Paper1.Bridge.HarmonicSpace

@[expose] public section

/-! Literal order-one Euclidean mode labels and the signed regular jet. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalVariableOrderAsymptoticData ConformalRegularCoefficientExtraction

def modeIndexEquiv : ModeIndex Unit (fun _ ↦ 1) ≃ Fin 3 where
  toFun i := i.2
  invFun i := ⟨(), i⟩
  left_inv := by rintro ⟨u, i⟩; cases u; rfl
  right_inv _ := rfl

def coefficientIsometry : EuclideanCoefficients Unit (fun _ ↦ 1) ≃ₗᵢ[ℝ] Coeff :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ modeIndexEquiv

@[simp] theorem coefficientIsometry_apply (c : EuclideanCoefficients Unit (fun _ ↦ 1))
    (i : Fin 3) : coefficientIsometry c i = c ⟨(), i⟩ := rfl

@[simp] theorem coefficientIsometry_symm_apply (c : Coeff) (i : ModeIndex Unit (fun _ ↦ 1)) :
    coefficientIsometry.symm c i = c i.2 := rfl

theorem regularCoefficients_one_one (v : ℂ → ℝ) :
    regularCoefficients 1 v 1 = fderiv ℝ v 0 (1 : ℂ) := by
  rw [show (1 : Fin 3) = HigherOrderPuncturePrincipalParts.realIndex (0 : Fin 1) from rfl,
    regularCoefficients_real]
  simp [regularJet, complexPartial]

theorem regularCoefficients_one_two (v : ℂ → ℝ) :
    regularCoefficients 1 v 2 = -fderiv ℝ v 0 Complex.I := by
  rw [show (2 : Fin 3) = HigherOrderPuncturePrincipalParts.imaginaryIndex (0 : Fin 1) from rfl,
    regularCoefficients_imaginary]
  simp [regularJet, complexPartial]

end Palomar.Paper1.Bridge
