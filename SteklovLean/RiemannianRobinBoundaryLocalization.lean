module

public import SteklovLean.FullChartRobinBoundaryLocalization
public import SteklovLean.RiemannianCutoffBoundaryLocalization
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

/-! # Literal local boundary mass and load of the physical Robin equation

An arbitrary physical boundary L2 representative pulls back to L2 on each
compact valid parameter set. A full-chart cutoff constructs such a set for
itself. Both its unweighted reading and its genuine length-density-weighted
reading therefore belong to L2 on the whole line, without any H1 assumption.
-/

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RiemannianRobinBoundaryLocalization
open BoundaryInteriorAtlas FullChartBoundaryParameter
open FullChartBoundaryTransition RiemannianPhysicalBoundaryMeasure
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryLength RiemannianBoundaryLengthMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Actual physical L2, with no continuity assumption, gives unweighted L2
in each compact genuine boundary parameter set. -/
theorem memLp_on_compact (C : CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c)
    {f : M → ℝ} (hf : MemLp f 2 (boundaryMeasure e C g hb)) :
    MemLp (fun t ↦ f (physicalPoint e z c t)) 2 (volume.restrict S) := by
  have hrestrict : lengthMeasure e z c g S =
      (lengthMeasure e z c g (parameterDomain e z c)).restrict S := by
    simp only [lengthMeasure, restrict_withDensity', Measure.restrict_restrict_of_subset hSD]
  have hle : lengthMeasure e z c g S ≤ lengthMeasure e z c g (parameterDomain e z c) := by
    rw [hrestrict]
    exact Measure.restrict_le_self
  have hpoint := aemeasurable_physicalPoint_length e z c g hz
  have hpointS : AEMeasurable (physicalPoint e z c) (lengthMeasure e z c g S) := by
    rw [hrestrict]
    exact hpoint.restrict
  have hmap : Measure.map (physicalPoint e z c) (lengthMeasure e z c g S) ≤
      boundaryMeasure e C g hb := by
    apply (Measure.map_mono_of_aemeasurable hle hpoint).trans
    change chartMeasure e z c g ≤ boundaryMeasure e C g hb
    rw [← (boundaryMeasure_spec e C g hb).2.2 c z hz]
    exact Measure.restrict_le_self
  exact (memLp_lengthMeasure_iff e z c g hz hS hSD).mp
    ((hf.mono_measure hmap).comp_of_map hpointS)

/-- Both literal cutoff readings are globally L2. In particular the natural
Robin mass and load retain the true metric density, even for arbitrary L2 data. -/
theorem cutoff_memLp (C : CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : Continuous ψ) (hs : tsupport ψ ∩ range I ⊆ K)
    {f : M → ℝ} (hf : MemLp f 2 (boundaryMeasure e C g hb)) :
    MemLp (fun t ↦ ψ (linePoint e z t) * f (physicalPoint e z c t)) 2 volume ∧
    MemLp (fun t ↦ density e g z c t *
      (ψ (linePoint e z t) * f (physicalPoint e z c t))) 2 volume := by
  obtain ⟨S, hS, hSD, hsS⟩ := FullChartRobinBoundaryLocalization.exists_parameter_carrier e c z hz hK hKT ψ hs
  have hχ : Continuous (fun t ↦ ψ (linePoint e z t)) :=
    hψ.comp (contDiff_linePoint e z).continuous
  have hu := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    (memLp_on_compact e C g hb c z hz hS hSD hf) hS hχ.continuousOn
  have hden : ContinuousOn (density e g z c) S :=
    fun _ ht ↦ (contDiffAt_density e g z c hz (hSD ht)).continuousAt.continuousWithinAt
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
  · have hi : MemLp (S.indicator (fun t ↦ density e g z c t *
        (ψ (linePoint e z t) * f (physicalPoint e z c t)))) 2 volume :=
      (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hm
    apply hi.ae_eq
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, hzψ t ht, zero_mul, mul_zero]

end SteklovLean.RiemannianRobinBoundaryLocalization

/-- info: 'SteklovLean.RiemannianRobinBoundaryLocalization.memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinBoundaryLocalization.memLp_on_compact

/-- info: 'SteklovLean.RiemannianRobinBoundaryLocalization.cutoff_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinBoundaryLocalization.cutoff_memLp
