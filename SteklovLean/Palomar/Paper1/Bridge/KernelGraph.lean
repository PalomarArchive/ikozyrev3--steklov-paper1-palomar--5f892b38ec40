module

public import SteklovLean.Palomar.Paper1.Bridge.KernelData

@[expose] public section

/-! The true kernel image is the graph of the transported interaction map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalInteractionMap
open ConformalVariableOrderAsymptoticData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

def plainCoefficientEquiv : Coefficients Unit (fun _ ↦ 1) ≃ₗ[ℝ] Coeff :=
  (coefficientLinearEquiv Unit (fun _ ↦ 1)).symm.trans coefficientIsometry.toLinearEquiv

@[simp] theorem plainCoefficientEquiv_apply (c : Coefficients Unit (fun _ ↦ 1))
    (i : Fin 3) : plainCoefficientEquiv c i = c () i := rfl

def publicInteractionMap (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) :
    Coeff →ₗ[ℝ] Coeff :=
  plainCoefficientEquiv.toLinearMap.comp
    ((interactionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D).comp
      plainCoefficientEquiv.symm.toLinearMap)

theorem kernelData_eq_graph
    (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P))
    (hbij : Function.Bijective
      (kernelPrincipalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P))) :
    kernelData S P = (publicInteractionMap S P D).graph := by
  have hg := range_kernelData_eq_graph (fun _ : Unit ↦ 1) (punctureGeometry S P) D hbij
  rw [kernelData_eq_range]
  ext y
  constructor
  · rintro ⟨ku, rfl⟩
    have hx : asymptoticDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
        (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku) ∈
        (interactionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D).graph := by
      exact (Set.ext_iff.mp hg _).mp ⟨ku, rfl⟩
    change _ = _ at hx ⊢
    change plainCoefficientEquiv
      (regularCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
        (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)) = _
    change plainCoefficientEquiv
      (regularCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
        (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)) =
      plainCoefficientEquiv ((interactionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D)
        (plainCoefficientEquiv.symm (plainCoefficientEquiv
          (principalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
            (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)))))
    rw [plainCoefficientEquiv.symm_apply_apply]
    exact congrArg plainCoefficientEquiv hx
  · intro hy
    let x : Data Unit (fun _ ↦ 1) :=
      (plainCoefficientEquiv.symm y.1, plainCoefficientEquiv.symm y.2)
    have hx : x ∈ (interactionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D).graph := by
      change plainCoefficientEquiv.symm y.2 = _
      apply plainCoefficientEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hy
    obtain ⟨ku, hku⟩ := (Set.ext_iff.mp hg x).mpr hx
    refine ⟨ku, ?_⟩
    apply Prod.ext
    · change plainCoefficientEquiv
        (asymptoticDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
          (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)).1 = y.1
      exact (congrArg (fun a : Data Unit (fun _ ↦ 1) ↦ plainCoefficientEquiv a.1) hku).trans
        (plainCoefficientEquiv.apply_symm_apply y.1)
    · change plainCoefficientEquiv
        (asymptoticDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
          (kernelToHarmonic (fun _ : Unit ↦ 1) (punctureGeometry S P) ku)).2 = y.2
      exact (congrArg (fun a : Data Unit (fun _ ↦ 1) ↦ plainCoefficientEquiv a.2) hku).trans
        (plainCoefficientEquiv.apply_symm_apply y.2)

theorem exists_publicInteraction_kernel_graph : ∃ Q : Coeff →ₗ[ℝ] Coeff,
    kernelData S P = Q.graph := by
  obtain ⟨D, hbij, _, _⟩ := exists_interactionMap_with_kernel_graph (fun _ : Unit ↦ 1)
    (fun _ ↦ P.chart) (fun _ ↦ P.radius) (punctureGeometry S P) S.component_boundary
  exact ⟨publicInteractionMap S P D, kernelData_eq_graph S P D hbij⟩

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.exists_publicInteraction_kernel_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.exists_publicInteraction_kernel_graph
