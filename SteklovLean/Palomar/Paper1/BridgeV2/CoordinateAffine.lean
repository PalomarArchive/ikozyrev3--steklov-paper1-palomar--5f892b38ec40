module
public import SteklovLean.Palomar.Paper1.BridgeV2.CoordinateGeometry
public import SteklovLean.Palomar.Paper1.BridgeV2.NormalizationParameters
public import SteklovLean.Palomar.Paper1.BridgeV2.AffineEndParameters
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalLagrangianDictionary ConformalPhysicalInteractionMap
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)

theorem matrixRelation_iff (Q B : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)
    (W : Submodule ℝ (V2.Data order)) :
    V2.MatrixRelation order Q B W ↔ W = normalization Q B := by
  constructor
  · intro h
    ext q
    exact (h q).trans (mem_normalization Q B q).symm
  · rintro rfl q
    exact mem_normalization Q B q

theorem coordinate_affine_family (horder : ∀ j, 1 ≤ order j) :
    ∃ Q : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order,
      V2.Symmetric order Q ∧ V2.kernelData G order = {q | q.2 = Q q.1} ∧
      ∃ F : AffineSubspace ℝ (V2.Coefficients order →ₗ[ℝ] V2.Coefficients order),
        (F : Set (V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)).Nonempty ∧
        Module.finrank ℝ F.direction =
          (V2.modeCount order - V2.coordinateRank G order S) *
            (V2.modeCount order - V2.coordinateRank G order S + 1) / 2 ∧
        (∀ B, B ∈ F ↔ V2.Symmetric order B ∧ ∃ W,
          V2.Normalization G order W ∧ coordinateDataSpace G order S ≤ W ∧
            V2.MatrixRelation order Q B W) ∧
        (∀ W, (V2.Normalization G order W ∧ coordinateDataSpace G order S ≤ W) ↔
          ∃! B, B ∈ F ∧ V2.MatrixRelation order Q B W) := by
  classical
  obtain ⟨D,hbij,_,_⟩ := exists_interactionMap_with_kernel_graph order
    (endCharts G) (endRadii G) (analyticGeometry G) G.component_boundary
  let Q := publicInteractionMap G order D
  have hQ := publicInteractionMap_symmetric G order D horder
  have hg := kernelData_eq_graph G order D hbij
  have ht : Disjoint Q.graph (coordinateDataSpace G order S) := by
    apply Submodule.disjoint_def.mpr
    intro q hq hv
    have hm : q ∈ (coordinateDataSpace G order S : Set _) ∩ V2.kernelData G order := by
      rw [hg]
      exact ⟨hv,hq⟩
    rw [coordinateDataSpace_kernel_inter G order S horder] at hm
    exact Set.mem_singleton_iff.mp hm
  obtain ⟨F,hF,hmem,hdim,hdict⟩ := affine_end_parameters Q hQ
    (coordinateDataSpace G order S) (coordinateDataSpace_isotropic G order S horder) ht
  refine ⟨Q,hQ,hg,F,hF,?_,?_,?_⟩
  · have hmodes : Fintype.card (V2.Modes order) = V2.modeCount order := by
      simp [V2.Modes,V2.modeCount,Fintype.card_sigma]
    rw [coordinateDataSpace_finrank G order S horder,hmodes] at hdim
    exact hdim
  · intro B
    constructor
    · intro hB
      obtain ⟨hs,hv⟩ := (hmem B).mp hB
      exact ⟨hs,normalization Q B,
        publicNormalization_normalization G order D horder hbij B hs,
        hv,(matrixRelation_iff order Q B _).mpr rfl⟩
    · rintro ⟨hs,W,hW,hv,hrel⟩
      exact (hmem B).mpr ⟨hs,(matrixRelation_iff order Q B W).mp hrel ▸ hv⟩
  · intro W
    rw [normalization_iff_lagrangian_complement order G Q hg W]
    simpa only [matrixRelation_iff,and_assoc] using hdict W
end Palomar.Paper1.BridgeV2
