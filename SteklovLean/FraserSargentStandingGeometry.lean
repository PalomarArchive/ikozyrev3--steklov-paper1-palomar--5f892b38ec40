module

public import SteklovLean.FraserSargentFullTraceRank
public import SteklovLean.ConformalArticleAsymptoticExtraction

@[expose] public section

/-! # Constructed standing and extraction geometry for the actual end -/
noncomputable section
set_option autoImplicit false
open Set Metric Manifold Bundle
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentStandingGeometry
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts FraserSargentEndChart
open FraserSargentEndChartInverse FraserSargentPunctureParametrization
open FinitePunctureCompactness FinitePunctureStandingGeometry

/-- The literal compact cylinder up to the selected chart-tail start. -/
def core (T t₀ : ℝ) : Set (HalfCylinder T) := {q | (q.1 : ℝ) ≤ t₀}

theorem core_compact (T t₀ : ℝ) : IsCompact (core T t₀) :=
  isCompact_time_truncation T t₀

theorem boundary_subset_core (T t₀ : ℝ) (hT : T ≤ t₀) :
    (𝓡∂ 2).boundary (HalfCylinder T) ⊆ core T t₀ := by
  intro q hq
  have h : (q.1 : ℝ) = T := (isBoundaryPoint_iff T q).mp hq
  change (q.1 : ℝ) ≤ t₀
  rw [h]
  exact hT

theorem outside_core_eq (T t₀ : ℝ) (hT : T ≤ t₀) :
    (core T t₀)ᶜ = ⋃ _ : Unit, (chart T t₀ hT).source := by
  ext q
  simp [core, chart_source, tail]

/-- Every positive puncture-radius truncation is compact, not just one
stored radius. The exact chart norm gives the logarithmic time bound. -/
theorem truncatedCore_compact (T t₀ : ℝ) (hT : T ≤ t₀) (ρ : ℝ) (hρ : 0 < ρ) :
    IsCompact (truncatedCore (fun _ : Unit => chart T t₀ hT) (fun _ => ρ)) := by
  apply (isCompact_time_truncation T (max t₀ (-Real.log ρ))).of_isClosed_subset
    (isClosed_truncatedCore _ _)
  intro q hq
  by_cases htail : q ∈ tail T t₀
  · have hn := hq () (by simpa only [chart_source] using htail)
    rw [norm_chart T t₀ hT q htail] at hn
    have hl := Real.log_le_log hρ hn
    rw [Real.log_exp] at hl
    exact (show (q.1 : ℝ) ≤ -Real.log ρ by linarith).trans (le_max_right _ _)
  · have ht : (q.1 : ℝ) ≤ t₀ := by
      change ¬ t₀ < (q.1 : ℝ) at htail
      exact le_of_not_gt htail
    exact ht.trans (le_max_left _ _)

/-- All topological inputs are derived from the actual half-cylinder and
its genuine chart; the chosen truncation is one unit further down the tail. -/
def standing (T t₀ : ℝ) (hT : T ≤ t₀) :
    StandingEndGeometry (fun _ : Unit => chart T t₀ hT) (fun _ => Real.exp (-t₀)) where
  radius_pos := fun _ => Real.exp_pos _
  target_eq := fun _ => chart_target T t₀ hT
  source_disjoint := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))
  core := core T t₀
  core_compact := core_compact T t₀
  boundary_subset_core := boundary_subset_core T t₀ hT
  outside_core_eq := outside_core_eq T t₀ hT
  truncationRadius := fun _ => Real.exp (-(t₀+1))
  truncationRadius_pos := fun _ => Real.exp_pos _
  truncationRadius_lt := fun _ => Real.exp_lt_exp.mpr (by linarith)
  truncatedCore_compact := truncatedCore_compact T t₀ hT _ (Real.exp_pos _)
  atInfinity := fun q _ => chart_atInfinity T t₀ hT q

/-- Complete geometric input for the existing full article coefficient map,
with the actual smooth induced metric and actual puncture factor. -/
def geometry (k l : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) :
    ConformalArticleAsymptoticExtraction.Geometry
      (fun _ : Unit => chart T t₀ hT) (fun _ => Real.exp (-t₀)) where
  standing := standing T t₀ hT
  chart_smooth := fun _ => chart_smooth T t₀ hT
  chart_inverse_smooth := fun _ => chart_symm_smooth T t₀ hT
  metric := FraserSargentIntrinsicEnd.metric k l s T hk hl hs
  factor := fun _ => punctureFactor k l s
  conformal := by
    intro _ q hq v w
    exact FraserSargentIntrinsicEnd.metric_conformal k l s T t₀ hk hl hs hT q
      (by simpa only [chart_source] using hq) v w
  factor_smooth := by
    intro _ z hz
    exact (punctureFactor_contDiffAt k l s z hz.2).contDiffWithinAt
  factor_pos := by
    intro _ z hz
    exact punctureFactor_pos k l s (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hl) hs z hz.2



/-- The genuine one-puncture filling is compact and Hausdorff. -/
theorem compactSpace_filling (T t₀ : ℝ) (hT : T ≤ t₀) :
    letI : TopologicalSpace (FinitePunctureValueGluing.Filling (M := HalfCylinder T) (J := Unit)) :=
      FinitePunctureTopology.fillingTopology (fun _ : Unit => chart T t₀ hT) (fun _ => Real.exp (-t₀))
    CompactSpace (FinitePunctureValueGluing.Filling (M := HalfCylinder T) (J := Unit)) :=
  (standing T t₀ hT).compactSpace_filling

theorem t2Space_filling (T t₀ : ℝ) (hT : T ≤ t₀) :
    letI : TopologicalSpace (FinitePunctureValueGluing.Filling (M := HalfCylinder T) (J := Unit)) :=
      FinitePunctureTopology.fillingTopology (fun _ : Unit => chart T t₀ hT) (fun _ => Real.exp (-t₀))
    T2Space (FinitePunctureValueGluing.Filling (M := HalfCylinder T) (J := Unit)) :=
  (standing T t₀ hT).t2Space_filling

/-- Full canonical q=(c,d) on the actual literal harmonic carrier, now with
all geometric inputs constructed from the surface parameters. -/
def fullDataMap (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) :=
  ConformalArticleAsymptoticExtraction.asymptoticDataMap (fun _ : Unit => N)
    (geometry k l s T t₀ hk hl hs hT)

theorem regularPartFamily_nonempty (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀)
    (u : ConformalArticleAsymptoticExtraction.HarmonicSpace (fun _ : Unit => N)
      (geometry k l s T t₀ hk hl hs hT)) :
    Nonempty (ConformalArticleAsymptoticExtraction.RegularPartFamily (fun _ : Unit => N)
      (geometry k l s T t₀ hk hl hs hT) u) :=
  ConformalArticleAsymptoticExtraction.regularPartFamily_nonempty _ _ _

end SteklovLean.FraserSargentStandingGeometry

/-- info: 'SteklovLean.FraserSargentStandingGeometry.core_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.core_compact

/-- info: 'SteklovLean.FraserSargentStandingGeometry.boundary_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.boundary_subset_core

/-- info: 'SteklovLean.FraserSargentStandingGeometry.outside_core_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.outside_core_eq

/-- info: 'SteklovLean.FraserSargentStandingGeometry.truncatedCore_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.truncatedCore_compact

/-- info: 'SteklovLean.FraserSargentStandingGeometry.compactSpace_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.compactSpace_filling

/-- info: 'SteklovLean.FraserSargentStandingGeometry.t2Space_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.t2Space_filling

/-- info: 'SteklovLean.FraserSargentStandingGeometry.regularPartFamily_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.regularPartFamily_nonempty

/-- info: 'SteklovLean.FraserSargentStandingGeometry.standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.standing

/-- info: 'SteklovLean.FraserSargentStandingGeometry.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.geometry

/-- info: 'SteklovLean.FraserSargentStandingGeometry.fullDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentStandingGeometry.fullDataMap
