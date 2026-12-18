module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

/-! Genuine complex charts on an existing open subtype, retaining its original topology. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
namespace SteklovLean.OpenSubtypeComplexCharts
variable {M : Type*} [TopologicalSpace M] (U : TopologicalSpace.Opens M)
  (p : U → OpenPartialHomeomorph M ℂ)

/-- Restrict the selected original chart to the existing open subtype. The
point itself supplies nonemptiness, so an empty subtype is allowed globally. -/
def chart (x : U) : OpenPartialHomeomorph U ℂ := (p x).subtypeRestr ⟨x⟩

@[simp] theorem chart_apply (x y : U) : chart U p x y = p x y := rfl

/-- The preferred original source reads by the literal subtype inclusion. -/
theorem chart_source (x : U) : (chart U p x).source = (Subtype.val) ⁻¹' (p x).source :=
  (p x).subtypeRestr_source ⟨x⟩

/-- Source containment preserves the entire original target under restriction. -/
theorem chart_target (hsub : ∀ x, (p x).source ⊆ (U : Set M)) (x : U) :
    (chart U p x).target = (p x).target := by
  simp only [chart,OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact inter_eq_left.mpr (fun z hz ↦ hsub x ((p x).map_target hz))

/-- The actual restricted inverse is exactly the original inverse as a source point. -/
theorem chart_inverse (hsub : ∀ x, (p x).source ⊆ (U : Set M)) (x : U)
    {z : ℂ} (hz : z ∈ (p x).target) :
    ((chart U p x).symm z).val = (p x).symm z := by
  exact (p x).subtypeRestr_symm_apply ⟨x⟩ ((chart_target U p hsub x).symm ▸ hz)

/-- Preferred charts constructed on the existing subtype topology. No new
manifold topology is generated or compared by assumption. -/
@[instance_reducible]
def chartedSpace (hpoint : ∀ x : U, x.val ∈ (p x).source) : ChartedSpace ℂ U where
  atlas := Set.range (chart U p)
  chartAt := chart U p
  mem_chart_source x := by
    rw [chart_source]
    exact hpoint x
  chart_mem_atlas x := Set.mem_range_self x

/-- The chosen system has the prescribed restricted chart at every point. -/
theorem chartAt_eq (hpoint : ∀ x : U, x.val ∈ (p x).source) (x : U) :
    letI := chartedSpace U p hpoint
    chartAt ℂ x = chart U p x := rfl

/-- On the exact original target, the restricted transition is the literal
original transition, before any analytic or metric transport. -/
theorem transition_eq (hsub : ∀ x, (p x).source ⊆ (U : Set M)) (x y : U)
    {z : ℂ} (hz : z ∈ (p x).target) :
    (chart U p y) ((chart U p x).symm z) = (p y) ((p x).symm z) := by
  rw [chart_apply,chart_inverse U p hsub x hz]

/-- Analytic transition data transfer to the actual subtype charts by exact
equality on the open domain, with the conjugate domain kept explicit. -/
theorem analytic_transition (hsub : ∀ x, (p x).source ⊆ (U : Set M)) (x y : U)
    {V : Set ℂ} (hV : IsOpen V) (hVt : V ⊆ (p x).target)
    (ha : AnalyticOnNhd ℂ ((p y) ∘ (p x).symm) V ∨
      AnalyticOnNhd ℂ (((p y) ∘ (p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    AnalyticOnNhd ℂ ((chart U p y) ∘ (chart U p x).symm) V ∨
      AnalyticOnNhd ℂ (((chart U p y) ∘ (chart U p x).symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V) := by
  rcases ha with ha | ha
  · left
    apply AnalyticOnNhd.congr hV ha
    intro z hz
    exact (transition_eq U p hsub x y (hVt hz)).symm
  · right
    apply AnalyticOnNhd.congr (hV.preimage Complex.continuous_conj) ha
    intro z hz
    exact (transition_eq U p hsub x y (hVt hz)).symm

end SteklovLean.OpenSubtypeComplexCharts
/-- info: 'SteklovLean.OpenSubtypeComplexCharts.chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.chart_source
/-- info: 'SteklovLean.OpenSubtypeComplexCharts.chart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.chart_target
/-- info: 'SteklovLean.OpenSubtypeComplexCharts.chart_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.chart_inverse
/-- info: 'SteklovLean.OpenSubtypeComplexCharts.chartAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.chartAt_eq
/-- info: 'SteklovLean.OpenSubtypeComplexCharts.transition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.transition_eq

/-- info: 'SteklovLean.OpenSubtypeComplexCharts.analytic_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OpenSubtypeComplexCharts.analytic_transition
