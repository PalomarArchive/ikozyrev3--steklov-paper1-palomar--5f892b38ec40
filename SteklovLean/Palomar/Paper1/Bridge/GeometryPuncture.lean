module

public import SteklovLean.Palomar.Paper1.Bridge.PunctureTruncations

@[expose] public section

/-! B3.7: the constructed geometry supplies every field of the public puncture. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction FinitePunctureConformalHarmonicity
open FinitePunctureCompactness
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) {p : Unit → OpenPartialHomeomorph M ℂ} {R : Unit → ℝ}
  (geom : Geometry p R)

theorem geometry_inner_eq (hmetric : metricAtOne geom.metric = surfaceMetricOne S) (q : M) (v w : TangentSpace I q) :
    geom.metric.inner q v w = inner ℝ (positionDifferential S q v)
      (positionDifferential S q w) := by
  change (metricAtOne geom.metric).inner q v w = _
  rw [hmetric]
  exact HigherCodimensionImmersionPullbackMetric.pullbackInner_apply (surfaceC2Immersion S) q v w

theorem geometry_single_source : (p ()).source = geom.standing.coreᶜ := by
  have h := geom.standing.outside_core_eq
  ext q
  rw [geom.standing.outside_core_eq]
  constructor
  · exact fun hq ↦ mem_iUnion.mpr ⟨(), hq⟩
  · intro hq
    obtain ⟨l, hl⟩ := mem_iUnion.mp hq
    cases l
    exact hl

theorem geometry_single_cut_eq (δ : ℝ) :
    geom.standing.core ∪ {q ∈ (p ()).source | δ ≤ ‖p () q‖} =
      truncatedCore p (fun _ ↦ δ) := by
  ext q
  rw [show q ∈ truncatedCore p (fun _ ↦ δ) ↔
      (q ∈ (p ()).source → δ ≤ ‖p () q‖) by
        constructor
        · exact fun h ↦ h ()
        · intro h l
          cases l
          exact h]
  have hs := geometry_single_source geom
  rw [← compl_compl geom.standing.core, ← hs]
  simp only [mem_union, mem_compl_iff, mem_setOf_eq]
  tauto

def geometryPuncture (hmetric : metricAtOne geom.metric = surfaceMetricOne S) : Puncture S where
  radius := R ()
  radius_pos := geom.standing.radius_pos ()
  chart := p ()
  target_eq := geom.standing.target_eq ()
  smooth := geom.chart_smooth ()
  inverse_smooth := geom.chart_inverse_smooth ()
  away_boundary := (geom.standing.endSourcesAvoidBoundary ()).symm
  core := geom.standing.core
  core_compact := geom.standing.core_compact
  complement := geometry_single_source geom
  infinity := fun q ↦ geom.standing.atInfinity q ()
  truncations := by
    intro δ hδ _
    rw [geometry_single_cut_eq geom δ]
    have hc : IsCompact (truncatedCore (fun _ : Unit ↦ p ())
        (fun _ ↦ geom.standing.truncationRadius ())) := by
      have hp : p = fun _ ↦ p () := funext (fun l ↦ by cases l; rfl)
      have hr : geom.standing.truncationRadius = fun _ ↦ geom.standing.truncationRadius () :=
        funext (fun l ↦ by cases l; rfl)
      simpa only [← hp, ← hr] using geom.standing.truncatedCore_compact
    exact single_truncation_compact (p ()) (R ()) (geom.standing.truncationRadius ())
      (geom.standing.target_eq ()) (geom.standing.truncationRadius_lt ()) hc δ hδ
  factor := fun q ↦ geom.factor () (p () q)
  factor_pos := fun q hq ↦ geom.factor_pos () _ (by
    rw [← geom.standing.target_eq ()]
    exact (p ()).map_source hq)
  factor_smooth := by
    have hs := (geom.factor_smooth ()).contMDiffOn.comp (geom.chart_smooth ())
      (fun q hq ↦ by
        rw [← geom.standing.target_eq ()]
        exact (p ()).map_source hq)
    exact hs
  conformal := by
    intro q hq v w
    exact (geometry_inner_eq S geom hmetric q v w).symm.trans (geom.conformal () q hq v w)

theorem exists_challenge_puncture : Nonempty (Puncture S) := by
  obtain ⟨A, geom, hm, _⟩ := exists_article_geometry S
  exact ⟨geometryPuncture S geom hm⟩

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.exists_challenge_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.exists_challenge_puncture
