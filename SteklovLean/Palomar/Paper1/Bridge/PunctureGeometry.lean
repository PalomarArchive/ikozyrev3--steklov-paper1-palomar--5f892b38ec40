module

public import SteklovLean.Palomar.Paper1.Bridge.GeometryPuncture

@[expose] public section

/-! B3.8: every public admissible puncture supplies the literal standing geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction FinitePunctureConformalHarmonicity
open FinitePunctureStandingGeometry FinitePunctureCompactness
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem puncture_cut_eq (δ : ℝ) :
    truncatedCore (fun _ : Unit ↦ P.chart) (fun _ ↦ δ) =
      P.core ∪ {q ∈ P.chart.source | δ ≤ ‖P.chart q‖} := by
  ext q
  change (∀ _ : Unit, q ∈ P.chart.source → δ ≤ ‖P.chart q‖) ↔ _
  rw [forall_const]
  rw [P.complement]
  simp only [mem_union, mem_compl_iff, mem_setOf_eq]
  tauto

def punctureStanding : StandingEndGeometry (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) :=
  StandingEndGeometry.ofArticleHypotheses (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius)
    (fun _ ↦ P.radius_pos) (fun _ ↦ P.target_eq)
    (fun {l k} h ↦ False.elim (h (Subsingleton.elim l k)))
    P.core P.core_compact (by
      intro q hq
      by_contra hn
      have hs : q ∈ P.chart.source := by rw [P.complement]; exact hn
      exact Set.disjoint_left.mp P.away_boundary hs hq)
    (by rw [Set.iUnion_const, P.complement])
    (by
      rw [puncture_cut_eq S P]
      exact P.truncations _ (half_pos P.radius_pos) (half_lt_self P.radius_pos))
    (fun q _ ↦ P.infinity q)

def punctureGeometry : Geometry (fun _ : Unit ↦ P.chart) (fun _ ↦ P.radius) where
  standing := punctureStanding S P
  chart_smooth := fun _ ↦ P.smooth
  chart_inverse_smooth := fun _ ↦ P.inverse_smooth
  metric := surfaceMetric S
  factor := fun _ z ↦ P.factor (P.chart.symm z)
  conformal := by
    intro _ q hq v w
    change (surfaceMetric S).inner q v w = P.factor (P.chart.symm (P.chart q)) *
      inner ℝ (mfderiv I 𝓘(ℝ, ℂ) P.chart q v) (mfderiv I 𝓘(ℝ, ℂ) P.chart q w)
    rw [P.chart.left_inv hq]
    exact (surfaceMetric_inner S q v w).trans (P.conformal q hq v w)
  factor_smooth := by
    intro _
    rw [← P.target_eq]
    exact (P.factor_smooth.comp P.inverse_smooth P.chart.mapsTo_symm).contDiffOn
  factor_pos := fun _ z hz ↦ P.factor_pos _ (P.chart.map_target (by rwa [P.target_eq]))

theorem punctureGeometry_metric :
    metricAtOne (punctureGeometry S P).metric = surfaceMetricOne S :=
  surfaceMetric_to_one S

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.punctureGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.punctureGeometry
