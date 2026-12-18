module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryLocalMeasure
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : V2.RegularCurve γ)

include hγ in
theorem exists_local_boundary_measure {t : ℝ} (ht : t ∈ γ.source)
     :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ⊆ γ.source ∧
      Measure.map γ ((volume.restrict U).withDensity
        (fun s ↦ ENNReal.ofReal (V2.speed G γ s))) =
      (boundaryMeasure G).restrict (γ '' U) := by
  obtain ⟨U, hU, htU, hsub, hmap⟩ := exists_local_physical_measure G γ hγ ht
  refine ⟨U, hU, htU, hsub, ?_⟩
  let η := (volume.restrict U).withDensity
    (fun s ↦ ENNReal.ofReal (V2.speed G γ s))
  have hγm : AEMeasurable γ η :=
    (γ.continuousOn.mono hsub).aemeasurable hU.measurableSet
      |>.mono_ac (withDensity_absolutelyContinuous _ _)
  let j : Boundary (M := M) → M := Subtype.val
  have hj := boundary_inclusion_measurableEmbedding (M := M)
  apply hj.map_injective
  have hcomp : Measure.map j (Measure.map γ η) = Measure.map (j ∘ γ) η :=
    hj.measurable.aemeasurable.map_map_of_aemeasurable hγm
  rw [hcomp]
  have hr : Measure.map j ((boundaryMeasure G).restrict (γ '' U)) =
      (physicalMeasure G).restrict (j '' (γ '' U)) := by
    have hh := hj.restrict_map (boundaryMeasure G) (j '' (γ '' U))
    simpa only [j, map_boundaryMeasure G, Set.preimage_image_eq _ hj.injective] using hh.symm
  rw [hr]
  have hi : j '' (γ '' U) = (fun s ↦ (γ s : M)) '' U := by
    rw [Set.image_image]
  rw [hi]
  exact hmap

end Palomar.Paper1.BridgeV2
