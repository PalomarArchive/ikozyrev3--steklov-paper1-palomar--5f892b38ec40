module

public import SteklovLean.FullChartCutoffBoundaryLocalization
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

/-! # Literal local boundary mass and load of the physical Robin equation

An arbitrary physical boundary L2 representative pulls back to L2 on each
compact valid parameter set. A full-chart cutoff constructs such a set for
itself. Both its unweighted reading and its genuine length-density-weighted
reading therefore belong to L2 on the whole line, without any H1 assumption.
-/

noncomputable section
open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartRobinBoundaryLocalization
open BoundaryInteriorAtlas ImmersionCoordinates FullChartBoundaryParameter
open FullChartBoundaryTransition FullChartPhysicalBoundaryMeasure
open FullChartGlobalBoundaryMeasure FullChartBoundaryLength FullChartBoundaryLengthMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Actual physical L2, with no continuity assumption, gives unweighted L2
in each compact genuine boundary parameter set. -/
theorem memLp_on_compact (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c)
    {f : M → ℝ} (hf : MemLp f 2 (boundaryMeasure e C F hb)) :
    MemLp (fun t ↦ f (physicalPoint e z c t)) 2 (volume.restrict S) := by
  have hrestrict : lengthMeasure e z c F S =
      (lengthMeasure e z c F (parameterDomain e z c)).restrict S := by
    simp only [lengthMeasure, restrict_withDensity', Measure.restrict_restrict_of_subset hSD]
  have hle : lengthMeasure e z c F S ≤ lengthMeasure e z c F (parameterDomain e z c) := by
    rw [hrestrict]
    exact Measure.restrict_le_self
  have hpoint := aemeasurable_physicalPoint_length e z c F hz
  have hpointS : AEMeasurable (physicalPoint e z c) (lengthMeasure e z c F S) := by
    rw [hrestrict]
    exact hpoint.restrict
  have hmap : Measure.map (physicalPoint e z c) (lengthMeasure e z c F S) ≤
      boundaryMeasure e C F hb := by
    apply (Measure.map_mono_of_aemeasurable hle hpoint).trans
    change chartMeasure e z c F ≤ boundaryMeasure e C F hb
    rw [← (boundaryMeasure_spec e C F hb).2.2 c z hz]
    exact Measure.restrict_le_self
  exact (memLp_lengthMeasure_iff e z c F hz hS hSD).mp
    ((hf.mono_measure hmap).comp_of_map hpointS)

/-- The support of a full-chart cutoff on the boundary line has a compact
carrier contained in the actual parameter domain, constructed from geometry. -/
theorem exists_parameter_carrier (c : M) (z : E) (hz : z ∈ frontier (range I))
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hs : tsupport ψ ∩ range I ⊆ K) :
    ∃ S : Set ℝ, IsCompact S ∧ S ⊆ parameterDomain e z c ∧
      tsupport (fun t ↦ ψ (linePoint e z t)) ⊆ S := by
  let P := ((extChartAt I c).symm '' K) ∩ (I).boundary M
  have hP : IsCompact P :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)).inter_right
      ((I).isClosed_boundary (n := ∞) (by simp))
  have hPc : P ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro p ⟨⟨y, hy, rfl⟩, _⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hy)
  have hS := isCompact_coordinate_image e z c hP hPc
  refine ⟨boundaryCoordinate e z c '' P, hS, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hPc hp) hp.2
  · apply closure_minimal
    · intro t ht
      have hy : linePoint e z t ∈ K :=
        hs ⟨subset_tsupport ψ ht, linePoint_mem_range e z hz t⟩
      have hD : t ∈ parameterDomain e z c := hKT hy
      refine ⟨physicalPoint e z c t, ⟨⟨linePoint e z t, hy, rfl⟩,
        physicalPoint_isBoundaryPoint e z c hz hD⟩, ?_⟩
      exact boundaryCoordinate_physicalPoint e z c hD
    · exact hS.isClosed

/-- Both literal cutoff readings are globally L2. In particular the natural
Robin mass and load retain the true metric density, even for arbitrary L2 data. -/
theorem cutoff_memLp (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : Continuous ψ) (hs : tsupport ψ ∩ range I ⊆ K)
    {f : M → ℝ} (hf : MemLp f 2 (boundaryMeasure e C F hb)) :
    MemLp (fun t ↦ ψ (linePoint e z t) * f (physicalPoint e z c t)) 2 volume ∧
    MemLp (fun t ↦ density e z c F t *
      (ψ (linePoint e z t) * f (physicalPoint e z c t))) 2 volume := by
  obtain ⟨S, hS, hSD, hsS⟩ := exists_parameter_carrier e c z hz hK hKT ψ hs
  have hχ : Continuous (fun t ↦ ψ (linePoint e z t)) :=
    hψ.comp (contDiff_linePoint e z).continuous
  have hu := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    (memLp_on_compact e C F hb c z hz hS hSD hf) hS hχ.continuousOn
  have hden : ContinuousOn (density e z c F) S :=
    fun _ ht ↦ (contDiffAt_density e z c F hz (hSD ht)).continuousAt.continuousWithinAt
  have hm := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hu hS hden
  have hzψ (t : ℝ) (ht : t ∉ S) : ψ (linePoint e z t) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun t ↦ ψ (linePoint e z t))
      (fun h ↦ ht (hsS h))
  constructor
  · have hi : MemLp (S.indicator (fun t ↦ ψ (linePoint e z t) *
        f (physicalPoint e z c t))) 2 volume :=
      (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hu
    apply hi.ae_eq
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, hzψ t ht, zero_mul]
  · have hi : MemLp (S.indicator (fun t ↦ density e z c F t *
        (ψ (linePoint e z t) * f (physicalPoint e z c t)))) 2 volume :=
      (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hm
    apply hi.ae_eq
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, hzψ t ht, zero_mul, mul_zero]

end SteklovLean.FullChartRobinBoundaryLocalization

/-- info: 'SteklovLean.FullChartRobinBoundaryLocalization.memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinBoundaryLocalization.memLp_on_compact

/-- info: 'SteklovLean.FullChartRobinBoundaryLocalization.exists_parameter_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinBoundaryLocalization.exists_parameter_carrier

/-- info: 'SteklovLean.FullChartRobinBoundaryLocalization.cutoff_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinBoundaryLocalization.cutoff_memLp
