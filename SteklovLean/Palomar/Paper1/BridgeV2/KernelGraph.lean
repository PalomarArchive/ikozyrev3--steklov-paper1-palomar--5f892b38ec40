module
public import SteklovLean.Palomar.Paper1.BridgeV2.KernelData
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalInteractionMap
open ConformalVariableOrderAsymptoticData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)

def plainCoefficientEquiv : Coefficients (Fin L) order ≃ₗ[ℝ] V2.Coefficients order :=
  (coefficientLinearEquiv (Fin L) order).symm

def publicInteractionMap (D : CorrectedModes order (analyticGeometry G)) :
    V2.Coefficients order →ₗ[ℝ] V2.Coefficients order :=
  (plainCoefficientEquiv order).toLinearMap.comp
    ((interactionMap order (analyticGeometry G) D).comp
      (plainCoefficientEquiv order).symm.toLinearMap)

theorem kernelData_eq_graph
    (D : CorrectedModes order (analyticGeometry G))
    (hbij : Function.Bijective
      (kernelPrincipalCoefficientMap order (analyticGeometry G))) :
    V2.kernelData G order = (publicInteractionMap G order D).graph := by
  have hg := range_kernelData_eq_graph order (analyticGeometry G) D hbij
  rw [kernelData_eq_range]
  ext y
  constructor
  · rintro ⟨ku, rfl⟩
    have hx : asymptoticDataMap order (analyticGeometry G)
        (kernelToHarmonic order (analyticGeometry G) ku) ∈
        (interactionMap order (analyticGeometry G) D).graph := by
      exact (Set.ext_iff.mp hg _).mp ⟨ku, rfl⟩
    change _ = _ at hx ⊢
    change (plainCoefficientEquiv order)
      (regularCoefficientMap order (analyticGeometry G)
        (kernelToHarmonic order (analyticGeometry G) ku)) = _
    change (plainCoefficientEquiv order)
      (regularCoefficientMap order (analyticGeometry G)
        (kernelToHarmonic order (analyticGeometry G) ku)) =
      (plainCoefficientEquiv order) ((interactionMap order (analyticGeometry G) D)
        ((plainCoefficientEquiv order).symm ((plainCoefficientEquiv order)
          (principalCoefficientMap order (analyticGeometry G)
            (kernelToHarmonic order (analyticGeometry G) ku)))))
    rw [(plainCoefficientEquiv order).symm_apply_apply]
    exact congrArg (plainCoefficientEquiv order) hx
  · intro hy
    let x : Data (Fin L) order :=
      ((plainCoefficientEquiv order).symm y.1, (plainCoefficientEquiv order).symm y.2)
    have hx : x ∈ (interactionMap order (analyticGeometry G) D).graph := by
      change (plainCoefficientEquiv order).symm y.2 = _
      apply (plainCoefficientEquiv order).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hy
    obtain ⟨ku, hku⟩ := (Set.ext_iff.mp hg x).mpr hx
    refine ⟨ku, ?_⟩
    apply Prod.ext
    · change (plainCoefficientEquiv order)
        (asymptoticDataMap order (analyticGeometry G)
          (kernelToHarmonic order (analyticGeometry G) ku)).1 = y.1
      exact (congrArg (fun a : Data (Fin L) order ↦ (plainCoefficientEquiv order) a.1) hku).trans
        ((plainCoefficientEquiv order).apply_symm_apply y.1)
    · change (plainCoefficientEquiv order)
        (asymptoticDataMap order (analyticGeometry G)
          (kernelToHarmonic order (analyticGeometry G) ku)).2 = y.2
      exact (congrArg (fun a : Data (Fin L) order ↦ (plainCoefficientEquiv order) a.2) hku).trans
        ((plainCoefficientEquiv order).apply_symm_apply y.2)

theorem exists_publicInteraction_kernel_graph : ∃ Q : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order,
    V2.kernelData G order = Q.graph := by
  obtain ⟨D, hbij, _, _⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  exact ⟨publicInteractionMap G order D, kernelData_eq_graph G order D hbij⟩

end Palomar.Paper1.BridgeV2

