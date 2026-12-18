module

public import SteklovLean.Palomar.Paper1.Bridge.NormalizationParameters

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Palomar.Paper1.Bridge

def publicParameter (N : LibraryCoeff →ₗ[ℝ] LibraryCoeff) : Coeff →ₗ[ℝ] Coeff :=
  coefficientIsometry.toLinearEquiv.toLinearMap.comp
    (N.comp coefficientIsometry.symm.toLinearEquiv.toLinearMap)

@[simp] theorem libraryParameter_publicParameter (N : LibraryCoeff →ₗ[ℝ] LibraryCoeff) :
    libraryParameter (publicParameter N) = N := by
  ext x
  simp [libraryParameter, publicParameter]

@[simp] theorem publicParameter_libraryParameter (N : Coeff →ₗ[ℝ] Coeff) :
    publicParameter (libraryParameter N) = N := by
  ext x
  simp [libraryParameter, publicParameter]

theorem publicParameter_symmetric (N : LibraryCoeff →ₗ[ℝ] LibraryCoeff) (hN : N.IsSymmetric) :
    (publicParameter N).IsSymmetric := by
  intro x y
  have h := hN (coefficientIsometry.symm x) (coefficientIsometry.symm y)
  have h1 := coefficientIsometry.inner_map_map (N (coefficientIsometry.symm x)) (coefficientIsometry.symm y)
  have h2 := coefficientIsometry.inner_map_map (coefficientIsometry.symm x) (N (coefficientIsometry.symm y))
  simpa [publicParameter]  using h1.trans (h.trans h2.symm)

end Palomar.Paper1.Bridge
