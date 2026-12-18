module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryLocalMeasure

@[expose] public section

/-! Local arclength on the actual boundary subtype is the canonical restricted measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.Bridge
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : ContDiffOn ℝ ∞ (boundaryPosition S ∘ γ) γ.source)

include hγ in
theorem exists_local_boundary_measure {t : ℝ} (ht : t ∈ γ.source)
    (hreg : deriv (boundaryPosition S ∘ γ) t ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ⊆ γ.source ∧
      Measure.map γ ((volume.restrict U).withDensity
        (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖)) =
      (boundaryMeasure S).restrict (γ '' U) := by
  obtain ⟨U, hU, htU, hsub, hmap⟩ := exists_local_physical_measure S γ hγ ht hreg
  refine ⟨U, hU, htU, hsub, ?_⟩
  let η := (volume.restrict U).withDensity
    (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖)
  have hγm : AEMeasurable γ η :=
    (γ.continuousOn.mono hsub).aemeasurable hU.measurableSet
      |>.mono_ac (withDensity_absolutelyContinuous _ _)
  let j : Boundary (M := M) → M := Subtype.val
  have hj := boundary_inclusion_measurableEmbedding (M := M)
  apply hj.map_injective
  have hcomp : Measure.map j (Measure.map γ η) = Measure.map (j ∘ γ) η :=
    hj.measurable.aemeasurable.map_map_of_aemeasurable hγm
  rw [hcomp]
  have hr : Measure.map j ((boundaryMeasure S).restrict (γ '' U)) =
      (physicalMeasure S).restrict (j '' (γ '' U)) := by
    have hh := hj.restrict_map (boundaryMeasure S) (j '' (γ '' U))
    simpa only [j, map_boundaryMeasure S, Set.preimage_image_eq _ hj.injective] using hh.symm
  rw [hr]
  have hi : j '' (γ '' U) = (fun s ↦ (γ s : M)) '' U := by
    rw [Set.image_image]
  rw [hi]
  exact hmap

end Palomar.Paper1.Bridge
