module

public import SteklovLean.Palomar.Paper1.Bridge.ChartTransitionInverse

@[expose] public section

/-! The filled transition has a nonzero first-order holomorphic or antiholomorphic part. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric Filter
open scoped ContDiff Manifold Topology ComplexConjugate
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P Q : Puncture S)

theorem puncture_eventually_target : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ P.chart.target := by
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) P.radius_pos),
    self_mem_nhdsWithin] with z hz hz0
  rw [P.target_eq]
  exact ⟨hz, hz0⟩

theorem puncture_eventually_overlap :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q.chart.symm z ∈ P.chart.source := by
  obtain ⟨r, hr, htail⟩ := puncture_charts_cofinal S P Q 1 (by norm_num)
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with z hz hz0
  exact (htail z ⟨hz, hz0⟩).1

theorem punctureChange_eventually_local : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    punctureChange S P Q =ᶠ[𝓝 z] (fun y ↦ P.chart (Q.chart.symm y)) := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
  exact Function.update_of_ne hy _ _

theorem punctureChange_conformalGerm :
    ConformalPunctureCoordinateOverlap.ConformalTransitionGerm (punctureChange S P Q) := by
  let GP := punctureGeometry S P
  let GQ := punctureGeometry S Q
  apply ConformalPunctureChartTransitionMetric.conformalTransitionGerm_of_actual_chart_transition
    (fun _ : Unit ↦ Q.chart) (fun _ : Unit ↦ P.chart)
    (fun _ ↦ Q.smooth.of_le (by simp)) (fun _ ↦ Q.inverse_smooth.of_le (by simp))
    (fun _ ↦ P.smooth.of_le (by simp)) (surfaceMetric S)
    GQ.factor GP.factor GQ.conformal GP.conformal ()
    (punctureChange S P Q) (punctureChange S Q P)
    (punctureChange_zero S P Q) (punctureChange_contDiffAt S P Q)
  · rw [punctureChange_zero]
    exact (punctureChange_contDiffAt S Q P).differentiableAt (by norm_num)
  · exact punctureChange_eventually_leftInverse S P Q
  · exact puncture_eventually_target S Q
  · exact puncture_eventually_overlap S P Q
  · exact punctureChange_eventually_local S P Q
  · filter_upwards [puncture_eventually_target S Q] with z hz
    exact GQ.factor_pos () z (by rwa [← GQ.standing.target_eq ()])
  · filter_upwards [puncture_eventually_target S Q, puncture_eventually_overlap S P Q,
      punctureChange_eventually_local S P Q] with z hz hs he
    have hval : punctureChange S P Q z = P.chart (Q.chart.symm z) := he.self_of_nhds
    apply GP.factor_pos ()
    rw [hval, ← GP.standing.target_eq ()]
    exact P.chart.map_source hs

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.punctureChange_conformalGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.punctureChange_conformalGerm
