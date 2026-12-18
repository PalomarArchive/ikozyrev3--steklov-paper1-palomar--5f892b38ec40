module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryLocalSubtype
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

def boundaryParameterMeasure (U : Set ℝ) : Measure ℝ :=
  (volume.restrict U).withDensity (fun s ↦ ENNReal.ofReal (V2.speed G γ s))

theorem parameterMeasure_aemeasurable : AEMeasurable γ (boundaryParameterMeasure G γ γ.source) :=
  γ.continuousOn.aemeasurable γ.open_source.measurableSet
    |>.mono_ac (withDensity_absolutelyContinuous _ _)

theorem parameterMap_restrict_image {U : Set ℝ} (hU : IsOpen U) (hsub : U ⊆ γ.source) :
    (Measure.map γ (boundaryParameterMeasure G γ γ.source)).restrict (γ '' U) =
      Measure.map γ (boundaryParameterMeasure G γ U) := by
  have hi : γ ⁻¹' (γ '' U) ∩ γ.source = U := by
    ext t
    constructor
    · rintro ⟨⟨s, hs, he⟩, ht⟩
      exact γ.injOn (hsub hs) ht he ▸ hs
    · exact fun ht ↦ ⟨⟨t, ht, rfl⟩, hsub ht⟩
  rw [Measure.restrict_map_of_aemeasurable (parameterMeasure_aemeasurable G γ)
    (γ.isOpen_image_of_subset_source hU hsub).measurableSet]
  unfold boundaryParameterMeasure
  rw [restrict_withDensity', Measure.restrict_restrict' γ.open_source.measurableSet, hi]

theorem parameterMap_supported :
    (Measure.map γ (boundaryParameterMeasure G γ γ.source)).restrict γ.target =
      Measure.map γ (boundaryParameterMeasure G γ γ.source) := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (parameterMeasure_aemeasurable G γ) γ.open_target.measurableSet).mpr
  have hs : ∀ᵐ s ∂boundaryParameterMeasure G γ γ.source, s ∈ γ.source :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem γ.open_source.measurableSet)
  exact hs.mono (fun _ ht ↦ γ.map_source ht)

theorem boundaryMeasure_isLength : V2.IsLength G (boundaryMeasure G) := by
  intro γ hγ
  have hlocal := fun t : γ.source ↦ exists_local_boundary_measure G γ hγ t.property
  choose U hU htU hsub hmap using hlocal
  obtain ⟨r, hr, hcover⟩ := (HereditarilyLindelofSpace.isLindelof γ.source).elim_countable_subcover
    U hU (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, htU ⟨t, ht⟩⟩)
  have htarget : (⋃ t ∈ r, γ '' U t) = γ.target := by
    apply Subset.antisymm
    · intro q hq
      obtain ⟨t, _, s, hs, rfl⟩ := mem_iUnion₂.mp hq
      exact γ.map_source (hsub t hs)
    · intro q hq
      have hs := hcover (γ.map_target hq)
      obtain ⟨t, ht, hs⟩ := mem_iUnion₂.mp hs
      exact mem_iUnion₂.mpr ⟨t, ht, γ.symm q, hs, γ.right_inv hq⟩
  have he : (Measure.map γ (boundaryParameterMeasure G γ γ.source)).restrict γ.target =
      (boundaryMeasure G).restrict γ.target := by
    rw [← htarget]
    apply (Measure.restrict_biUnion_congr hr).mpr
    intro t ht
    rw [parameterMap_restrict_image G γ (hU t) (hsub t)]
    exact hmap t
  exact he.symm.trans (parameterMap_supported G γ)

end Palomar.Paper1.BridgeV2

