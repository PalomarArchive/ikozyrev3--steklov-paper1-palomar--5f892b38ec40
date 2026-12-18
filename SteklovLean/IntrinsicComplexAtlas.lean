module

public import SteklovLean.IntrinsicComplexChartTransition
public import SteklovLean.UnorientedComplexTransitionSmoothness
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.IntrinsicComplexAtlas
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]




open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation







/-- The topology and point carrier are the ORIGINAL ones. -/
@[instance_reducible]
def chartedSpace (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source) : ChartedSpace ℂ M where
  atlas := Set.range p
  chartAt := p
  mem_chart_source := hc
  chart_mem_atlas x := Set.mem_range_self x

theorem chartAt_eq (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source) (x : M) :
    letI := chartedSpace p hc
    chartAt ℂ x = p x := rfl

/-- Existing intrinsic chart smoothness transfers the identity FROM the
constructed complex model TO the original smooth structure. -/
theorem smooth_to_original (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (hi : ∀ x, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p x).symm (p x).target) :
    letI := chartedSpace p hc
    ContMDiff 𝓘(ℝ,ℂ) I ∞ (id : M → M) := by
  letI := chartedSpace p hc
  intro x
  rw [contMDiffAt_iff_source]
  have htarget := (p x).map_source (hc x)
  have h := (hi x).contMDiffAt ((p x).open_target.mem_nhds htarget)
  simpa only [mfld_simps, show chartAt ℂ x = p x from rfl] using h.contMDiffWithinAt

/-- The reverse identity is smooth as well; no equivalence of smooth
structures is supplied as an extra hypothesis. -/
theorem smooth_from_original (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (hs : ∀ x, ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p x) (p x).source) :
    letI := chartedSpace p hc
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (id : M → M) := by
  letI := chartedSpace p hc
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_id,?_⟩
  have h := (hs x).contMDiffAt ((p x).open_source.mem_nhds (hc x))
  simpa only [mfld_simps, show chartAt ℂ x = p x from rfl] using h

/-- Actual analytic/conjugate transition compatibility gives a genuine
real smooth manifold structure in complex-model charts. -/
theorem isManifold (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source)
    (ha : ∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
      V ⊆ ((p x).symm.trans (p y)).source →
      AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
        AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    letI := chartedSpace p hc
    IsManifold 𝓘(ℝ,ℂ) ∞ M := by
  letI := chartedSpace p hc
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  simpa only [mfld_simps] using
    UnorientedComplexTransitionSmoothness.real_smooth_of_connected_domains
      ((p x).symm.trans (p y)).open_source (ha x y)

/-- A genuine countable subcover of the constructed original topology. -/
theorem countable_cover (p : M → OpenPartialHomeomorph M ℂ)
    (hc : ∀ x, x ∈ (p x).source) :
    ∃ C : Set M, C.Countable ∧ (⋃ x ∈ C, (p x).source) = Set.univ := by
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, (p x).source := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hc x⟩
  obtain ⟨C,hC,hsub⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : M ↦ (p x).source) (fun x ↦ (p x).open_source) hcover
  exact ⟨C,hC,subset_antisymm (subset_univ _) hsub⟩

/-- Construct the complex-model atlas on the SAME original manifold and
SAME topology, with actual intrinsic metric and analytic overlap data. The
real smooth structures are compatible in both directions. -/
theorem exists_charted_manifold [I.Boundaryless] (b : Basis (Fin 2) ℝ E) :
    ∃ (p : M → OpenPartialHomeomorph M ℂ) (κ : M → ℂ → ℝ) (cs : ChartedSpace ℂ M),
      (∀ c : M, c ∈ (p c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p c) (p c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p c).symm (p c).target ∧
        ∀ z ∈ (p c).target, 0 < κ c z ∧ ∀ ξ η : ℂ,
          metricOn I ((p c).symm z)
            (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z η) = κ c z * inner ℝ ξ η) ∧
      (∀ x : M, letI := cs; chartAt ℂ x = p x) ∧
      (∀ x y : M, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
        V ⊆ ((p x).symm.trans (p y)).source →
        AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
          AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) ∧
      (∃ C : Set M, C.Countable ∧ (⋃ x ∈ C, (p x).source) = Set.univ) ∧
      (letI := cs;
        IsManifold 𝓘(ℝ,ℂ) ∞ M ∧
        ContMDiff 𝓘(ℝ,ℂ) I ∞ (id : M → M) ∧
        ContMDiff I 𝓘(ℝ,ℂ) ∞ (id : M → M)) := by
  obtain ⟨p,κ,hdata,hpoint,ha⟩ :=
    IntrinsicComplexChartTransition.exists_compatible_family (M := M) I b
  have hc : ∀ x : M, x ∈ (p x).source := fun x ↦ (hdata x).1
  let cs := chartedSpace p hc
  refine ⟨p,κ,cs,hdata,(fun x ↦ rfl),ha,countable_cover p hc,?_⟩
  exact ⟨isManifold p hc ha,
    smooth_to_original I p hc (fun x ↦ (hdata x).2.2.1),
    smooth_from_original I p hc (fun x ↦ (hdata x).2.1)⟩

end SteklovLean.IntrinsicComplexAtlas
/-- info: 'SteklovLean.IntrinsicComplexAtlas.chartAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.chartAt_eq
/-- info: 'SteklovLean.IntrinsicComplexAtlas.smooth_to_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.smooth_to_original
/-- info: 'SteklovLean.IntrinsicComplexAtlas.smooth_from_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.smooth_from_original
/-- info: 'SteklovLean.IntrinsicComplexAtlas.isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.isManifold

/-- info: 'SteklovLean.IntrinsicComplexAtlas.exists_charted_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.exists_charted_manifold

/-- info: 'SteklovLean.IntrinsicComplexAtlas.countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicComplexAtlas.countable_cover
