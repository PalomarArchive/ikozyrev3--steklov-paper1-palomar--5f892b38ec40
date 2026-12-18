module

public import SteklovLean.Palomar.Paper1.Bridge.NormalDerivative

@[expose] public section

/-! Symmetric parameters in the public coefficient carrier preserve every normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalVariableOrderAsymptoticData ConformalPhysicalLagrangianNormalization
open ConformalPhysicalInteractionMap
abbrev LibraryCoeff := EuclideanCoefficients Unit (fun _ ↦ 1)

def libraryParameter (M₀ : Coeff →ₗ[ℝ] Coeff) : LibraryCoeff →ₗ[ℝ] LibraryCoeff :=
  coefficientIsometry.symm.toLinearEquiv.toLinearMap.comp
    (M₀.comp coefficientIsometry.toLinearEquiv.toLinearMap)

theorem libraryParameter_symmetric (M₀ : Coeff →ₗ[ℝ] Coeff) (hM : M₀.IsSymmetric) :
    (libraryParameter M₀).IsSymmetric := by
  intro c d
  have h := hM (coefficientIsometry c) (coefficientIsometry d)
  have he1 := coefficientIsometry.inner_map_map (libraryParameter M₀ c) d
  have he2 := coefficientIsometry.inner_map_map c (libraryParameter M₀ d)
  simpa only [libraryParameter, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply] using
      he1.symm.trans (h.trans he2)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P))

theorem publicInteractionMap_conj (c : Coeff) : publicInteractionMap S P D c =
    coefficientIsometry (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D
      (coefficientIsometry.symm c)) := rfl

theorem publicInteractionMap_symmetric : (publicInteractionMap S P D).IsSymmetric := by
  intro c d
  have h := euclideanInteractionMap_symmetric (fun _ : Unit ↦ 1) (punctureGeometry S P) D
    (fun _ ↦ by norm_num) (coefficientIsometry.symm c) (coefficientIsometry.symm d)
  have he1 := coefficientIsometry.inner_map_map
    (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D
      (coefficientIsometry.symm c)) (coefficientIsometry.symm d)
  have he2 := coefficientIsometry.inner_map_map (coefficientIsometry.symm c)
    (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D
      (coefficientIsometry.symm d))
  simpa only [coefficientIsometry.apply_symm_apply, ← publicInteractionMap_conj] using
    he1.trans (h.trans he2.symm)

theorem data_mem_normalization_iff (M₀ : Coeff →ₗ[ℝ] Coeff) (u : publicHarmonicSpace S P) :
    euclideanDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u ∈
      ConformalLagrangianDictionary.normalization
        (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D) (libraryParameter M₀) ↔
    publicDataMap S P u ∈ ConformalLagrangianDictionary.normalization (publicInteractionMap S P D) M₀ := by
  rw [ConformalLagrangianDictionary.mem_normalization, ConformalLagrangianDictionary.mem_normalization]
  rw [← coefficientIsometry.injective.eq_iff]
  simp only [libraryParameter, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, map_smul, LinearIsometryEquiv.apply_symm_apply]
  change (publicDataMap S P u).1 = (-(2 * Real.pi)) •
      M₀ (coefficientIsometry
        ((euclideanDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u).2 -
          euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D
            (euclideanDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u).1)) ↔ _
  rw [map_sub]
  rfl

theorem normalization_parameter_exists
    (hbij : Function.Bijective (kernelPrincipalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P)))
    (L : Submodule ℝ DataSpace) (hL : Normalization S P L) :
    ∃! M₀ : Coeff →ₗ[ℝ] Coeff, M₀.IsSymmetric ∧
      L = ConformalLagrangianDictionary.normalization (publicInteractionMap S P D) M₀ := by
  apply (ConformalLagrangianDictionary.lagrangian_dictionary (publicInteractionMap S P D)
    (publicInteractionMap_symmetric S P D) L).mp
  exact (normalization_iff_lagrangian_complement S P _ (kernelData_eq_graph S P D hbij) L).mp hL

end Palomar.Paper1.Bridge
