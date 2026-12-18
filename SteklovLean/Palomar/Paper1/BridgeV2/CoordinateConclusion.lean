module
public import SteklovLean.Palomar.Paper1.BridgeV2.FullRankNormalization
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
theorem coordinateConclusion (horder : ∀ j, 1 ≤ order j) :
    V2.CoordinateConclusion G order (boundaryMeasure G) S := by
  let V := coordinateDataSpace G order S
  refine ⟨X_carrier G order S,Xzero_carrier G order S,V,
    coordinateDataSpace_carrier G order S,coordinateDataSpace_finrank G order S horder,
    coordinateDataSpace_omega G order S horder,coordinateDataSpace_kernel_inter G order S horder,
    coordinateRank_le_modes G order S horder,coordinateRank_le_ambient G order S horder,
    coordinateDataSpace_lagrangian_iff G order S horder,?_,?_,?_⟩
  · intro hn hlag
    have he := (coordinateDataSpace_lagrangian_iff G order S horder).mp hlag
    have hb := coordinateRank_le_ambient G order S horder
    omega
  · exact coordinate_contains_iff_compatible_realization G order S horder
  · obtain ⟨Q,hQ,hgraph,F,hF,hdim,hmem,hdict⟩ := coordinate_affine_family G order S horder
    refine ⟨Q,hQ,hgraph,F,hF,hdim,hmem,hdict,?_,?_⟩
    · intro W hW hv A hA
      exact every_compatible_realization_rank_bound G order S horder W hW hv A hA
    · intro hfull
      exact ⟨full_rank_unique_normalization G order S horder hfull,
        every_compatible_full_rank_negative G order S horder hfull⟩
end Palomar.Paper1.BridgeV2
