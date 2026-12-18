module
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateRealizations
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem full_rank_unique_normalization (horder : ∀ j, 1 ≤ order j)
    (hfull : V2.coordinateRank G order S = V2.modeCount order) :
    ∃! W : Submodule ℝ (V2.Data order), V2.Normalization G order W ∧
      ∃ A, V2.Realizes G order (boundaryMeasure G) W A ∧
        V2.Compatible G order (boundaryMeasure G) S A := by
  classical
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  let Q := publicInteractionMap G order D
  let V := coordinateDataSpace G order S
  have hQ := publicInteractionMap_symmetric G order D horder
  have hg := kernelData_eq_graph G order D hbij
  have ht : Disjoint Q.graph V := by
    apply Submodule.disjoint_def.mpr
    intro q hq hv
    have hm : q ∈ (coordinateDataSpace G order S : Set _) ∩ V2.kernelData G order := by
      rw [hg]
      exact ⟨hv,hq⟩
    rw [coordinateDataSpace_kernel_inter G order S horder] at hm
    exact Set.mem_singleton_iff.mp hm
  have hd : Module.finrank ℝ V = Fintype.card (V2.Modes order) := by
    rw [coordinateDataSpace_finrank G order S horder,hfull]
    simp [V2.Modes,V2.modeCount,Fintype.card_sigma]
  obtain ⟨hc,hl,hunique⟩ := ConformalNormalizationFamily.unique_normalization_of_full_dimension
    Q hQ V (coordinateDataSpace_isotropic G order S horder) ht hd
  have hV : V2.Normalization G order V :=
    (normalization_iff_lagrangian_complement order G Q hg V).mpr ⟨hc,hl⟩
  obtain ⟨A,hA,hcomp⟩ := (coordinate_contains_iff_compatible_realization G order S horder V hV).mp le_rfl
  refine ⟨V,⟨hV,A,hA,hcomp⟩,?_⟩
  rintro W ⟨hW,B,hB,hBC⟩
  have hVW := (realizes_compatible_iff G order S horder W hW B hB).mp hBC
  obtain ⟨hcompl,hlag⟩ := (normalization_iff_lagrangian_complement order G Q hg W).mp hW
  exact hunique W hcompl hlag hVW
end Palomar.Paper1.BridgeV2
