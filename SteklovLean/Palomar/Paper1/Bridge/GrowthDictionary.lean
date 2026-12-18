module

public import SteklovLean.Palomar.Paper1.Bridge.ChartTransitionGerm

@[expose] public section

/-! Exact order-one coefficient conventions and the fixed-radius/germ dictionary. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean HigherOrderPuncturePrincipalParts
open ConformalVariableOrderPunctureAdmissibility ConformalPunctureCoordinateGerms
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

def punctureReading (u : M → ℝ) : Unit → ℂ → ℝ := fun _ z ↦ u (P.chart.symm z)

theorem principal_one (c : Fin 3 → ℝ) (z : ℂ) :
    principalPart 1 c z = principal (WithLp.toLp 2 c) z := by
  simp [principalPart, principal, PuncturePrincipalParts.logarithmic,
    realIndex, imaginaryIndex, realPole, imaginaryPole, complexPole]
  ring

theorem admissible_iff_coefficients (u : M → ℝ) :
    Admissible S P u ↔ Harmonic S.position u ∧
      ∃ c, HasCoefficients (fun _ : Unit ↦ 1) (fun _ ↦ P.radius / 2)
        (punctureReading S P u) c := by
  constructor
  · rintro ⟨hu, c, B, hB⟩
    refine ⟨hu, (fun _ ↦ c.ofLp), fun _ ↦ ⟨B, fun z hz ↦ ?_⟩⟩
    rw [principal_one]
    exact hB z (norm_pos_iff.mpr (by simpa using hz.2))
      (by simpa only [mem_ball, dist_zero_right] using hz.1)
  · rintro ⟨hu, c, hc⟩
    obtain ⟨B, hB⟩ := hc ()
    refine ⟨hu, WithLp.toLp 2 (c ()), B, fun z hz hzR ↦ ?_⟩
    have h := hB z ⟨by simpa only [mem_ball, dist_zero_right] using hzR,
      by simpa using (norm_pos_iff.mp hz)⟩
    simpa only [principal_one, punctureReading] using h

theorem reading_annular_bounded (u : M → ℝ) (hu : Continuous u) :
    AnnularRemaindersBounded (fun _ : Unit ↦ 1) (fun _ ↦ P.radius / 2)
      (punctureReading S P u) := by
  apply annularRemaindersBounded_of_continuousOn
  intro _ r hr
  apply hu.comp_continuousOn
  apply P.chart.symm.continuousOn.mono
  intro z hz
  change z ∈ P.chart.target
  rw [P.target_eq]
  have hzle : ‖z‖ ≤ P.radius / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.1
  have hzge : r ≤ ‖z‖ := by
    simpa only [mem_ball, dist_zero_right, not_lt] using hz.2
  refine ⟨?_, ?_⟩
  · simpa only [mem_ball, dist_zero_right] using hzle.trans_lt (half_lt_self P.radius_pos)
  · simpa using (norm_pos_iff.mp (hr.trans_le hzge))

theorem admissible_iff_germ (u : M → ℝ) (hu : Harmonic S.position u) :
    Admissible S P u ↔ AdmissibleGerm (fun _ : Unit ↦ 1) (punctureReading S P u) := by
  rw [admissible_iff_coefficients, and_iff_right hu]
  exact admissible_fixed_iff_germ _ _ (fun _ ↦ half_pos P.radius_pos) _
    (reading_annular_bounded S P u hu.1.continuous)

end Palomar.Paper1.Bridge
