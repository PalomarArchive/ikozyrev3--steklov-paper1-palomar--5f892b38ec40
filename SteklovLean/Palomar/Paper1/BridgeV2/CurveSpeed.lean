module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryLength
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)

theorem constant_real_tangent_section : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞
    (fun t : ℝ ↦ (⟨t,1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
  letI : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
  have hpair : ContMDiff (M' := ModelProd ℝ ℝ) 𝓘(ℝ,ℝ)
      ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℝ)) ∞ (fun t : ℝ ↦ ((t,1) : ModelProd ℝ ℝ)) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  exact ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,ℝ) (⊤ : ℕ∞)).symm.contMDiff).comp hpair

theorem speed_continuousAt (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
    (hγ : V2.RegularCurve γ) {t : ℝ} (ht : t ∈ γ.source) :
    ContinuousAt (V2.speed G γ) t := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(nativeMetric G.metric).toRiemannianMetric⟩
  have hβ := (hγ.1 t ht).contMDiffAt (γ.open_source.mem_nhds ht)
  have hV : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent 0
      (fun s : ℝ ↦ tangentMap 𝓘(ℝ,ℝ) I (fun r : ℝ ↦ (γ r : M)) ⟨s,1⟩) t :=
    (hβ.contMDiffAt_tangentMap (m := 0) (by simp)).comp t
      (constant_real_tangent_section.contMDiffAt.of_le (by simp))
  have hi := ContMDiffAt.inner_bundle (IB := I) (IM := 𝓘(ℝ,ℝ))
    (F := Plane) (E := TangentSpace I) (b := fun s : ℝ ↦ (γ s : M))
    (v := fun s ↦ V2.velocity γ s) (w := fun s ↦ V2.velocity γ s) hV hV
  exact hi.continuousAt.sqrt

theorem speed_continuousOn (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
    (hγ : V2.RegularCurve γ) : ContinuousOn (V2.speed G γ) γ.source :=
  fun _ ht ↦ (speed_continuousAt G γ hγ ht).continuousWithinAt

theorem speed_pos (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
    (hγ : V2.RegularCurve γ) {t : ℝ} (ht : t ∈ γ.source) : 0 < V2.speed G γ t :=
  Real.sqrt_pos.mpr (G.metric.positive _ _ (hγ.2 t ht))
end Palomar.Paper1.BridgeV2
