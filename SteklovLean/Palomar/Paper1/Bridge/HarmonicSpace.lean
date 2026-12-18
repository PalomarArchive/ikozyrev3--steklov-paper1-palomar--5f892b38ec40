module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateAdmissibility

@[expose] public section

/-! B4.10: the exact global harmonic carrier and fixed-radius bounded remainder agree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalVariableOrderPunctureAdmissibility ConformalPunctureCoordinateGerms
open HigherOrderPuncturePrincipalParts ConformalSmoothHarmonicSpace
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem reading_full_annular_bounded (u : M → ℝ) (hu : Continuous u) :
    AnnularRemaindersBounded (fun _ : Unit ↦ 1) (fun _ ↦ P.radius)
      (punctureReading S P u) := by
  intro c _ r hr hrR
  obtain ⟨C, hC⟩ := (P.truncations r hr hrR).exists_bound_of_continuousOn hu.continuousOn
  let ann : Set ℂ := closedBall 0 P.radius \ ball 0 r
  have hzero : ∀ z ∈ ann, z ≠ 0 := by
    intro z hz he
    subst z
    exact hz.2 (by simpa using hr)
  have hcont : ContinuousOn (principalPart 1 (c ())) ann := by
    intro z hz
    exact (harmonicAt_principalPart 1 (c ()) (hzero z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) P.radius).diff isOpen_ball).exists_bound_of_continuousOn hcont
  refine ⟨C + B, fun z hz ↦ ?_⟩
  have hzge : r ≤ ‖z‖ := by
    simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
  have hzt : z ∈ P.chart.target := by
    rw [P.target_eq]
    exact ⟨hz.1, by simpa using norm_pos_iff.mp (hr.trans_le hzge)⟩
  have hphys : P.chart.symm z ∈ P.core ∪ {q ∈ P.chart.source | r ≤ ‖P.chart q‖} := by
    refine Or.inr ⟨P.chart.map_target hzt, ?_⟩
    rwa [P.chart.right_inv hzt]
  have hcz := hC _ hphys
  have hbz := hB z ⟨mem_closedBall'.mpr (mem_ball'.mp hz.1).le, hz.2⟩
  change |u (P.chart.symm z) - principalPart 1 (c ()) z| ≤ C + B
  exact (abs_sub _ _).trans (add_le_add
    (by simpa only [Real.norm_eq_abs] using hcz)
    (by simpa only [Real.norm_eq_abs] using hbz))

theorem admissible_iff_paperHarmonicSpace (u : M → ℝ) :
    Admissible S P u ↔ u ∈ paperHarmonicSpace I (fun _ : Unit ↦ 1)
      (fun _ ↦ P.radius) (fun _ ↦ P.chart) (surfaceMetricOne S) := by
  rw [mem_paperHarmonicSpace_iff]
  constructor
  · intro h
    obtain ⟨hs, hz⟩ := (harmonic_iff_intrinsic S u).mp h.1
    refine ⟨hs, hz, ?_⟩
    have hg := (admissible_iff_germ S P u h.1).mp h
    exact (admissible_fixed_iff_germ _ _ (fun _ ↦ P.radius_pos) _
      (reading_full_annular_bounded S P u hs.continuous)).mpr hg
  · rintro ⟨hs, hz, hc⟩
    have hu := (harmonic_iff_intrinsic S u).mpr ⟨hs, hz⟩
    apply (admissible_iff_germ S P u hu).mpr
    exact ⟨hc.choose, (fun _ : Unit ↦ P.radius), (fun _ ↦ P.radius_pos), hc.choose_spec⟩

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.admissible_iff_paperHarmonicSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.admissible_iff_paperHarmonicSpace
