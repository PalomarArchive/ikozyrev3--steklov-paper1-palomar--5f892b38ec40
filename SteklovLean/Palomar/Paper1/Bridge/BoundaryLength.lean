module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryLocalSubtype

@[expose] public section

/-! B5.14: the canonical physical measure satisfies every public arclength chart. -/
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

def boundaryParameterMeasure (U : Set ℝ) : Measure ℝ :=
  (volume.restrict U).withDensity (fun s ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) s‖)

theorem parameterMeasure_aemeasurable : AEMeasurable γ (boundaryParameterMeasure S γ γ.source) :=
  γ.continuousOn.aemeasurable γ.open_source.measurableSet
    |>.mono_ac (withDensity_absolutelyContinuous _ _)

theorem parameterMap_restrict_image {U : Set ℝ} (hU : IsOpen U) (hsub : U ⊆ γ.source) :
    (Measure.map γ (boundaryParameterMeasure S γ γ.source)).restrict (γ '' U) =
      Measure.map γ (boundaryParameterMeasure S γ U) := by
  have hi : γ ⁻¹' (γ '' U) ∩ γ.source = U := by
    ext t
    constructor
    · rintro ⟨⟨s, hs, he⟩, ht⟩
      exact γ.injOn (hsub hs) ht he ▸ hs
    · exact fun ht ↦ ⟨⟨t, ht, rfl⟩, hsub ht⟩
  rw [Measure.restrict_map_of_aemeasurable (parameterMeasure_aemeasurable S γ)
    (γ.isOpen_image_of_subset_source hU hsub).measurableSet]
  unfold boundaryParameterMeasure
  rw [restrict_withDensity', Measure.restrict_restrict' γ.open_source.measurableSet, hi]

theorem parameterMap_supported :
    (Measure.map γ (boundaryParameterMeasure S γ γ.source)).restrict γ.target =
      Measure.map γ (boundaryParameterMeasure S γ γ.source) := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (parameterMeasure_aemeasurable S γ) γ.open_target.measurableSet).mpr
  have hs : ∀ᵐ s ∂boundaryParameterMeasure S γ γ.source, s ∈ γ.source :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem γ.open_source.measurableSet)
  exact hs.mono (fun _ ht ↦ γ.map_source ht)

theorem boundaryMeasure_isLength : IsLength S (boundaryMeasure S) := by
  intro γ hγ hreg
  have hlocal := fun t : γ.source ↦ exists_local_boundary_measure S γ hγ t.property (hreg t t.property)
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
  have he : (Measure.map γ (boundaryParameterMeasure S γ γ.source)).restrict γ.target =
      (boundaryMeasure S).restrict γ.target := by
    rw [← htarget]
    apply (Measure.restrict_biUnion_congr hr).mpr
    intro t ht
    rw [parameterMap_restrict_image S γ (hU t) (hsub t)]
    exact hmap t
  exact he.symm.trans (parameterMap_supported S γ)

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundaryMeasure_isLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundaryMeasure_isLength
