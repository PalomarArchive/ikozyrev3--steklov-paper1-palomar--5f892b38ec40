module
public import SteklovLean.Palomar.Paper1.BridgeV2.IntrinsicLaplacian
public import SteklovLean.Palomar.Paper1.BridgeV2.Ends
public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.ConformalPunctureCoordinateGerms
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalVariableOrderPunctureAdmissibility ConformalPunctureCoordinateGerms
open HigherOrderPuncturePrincipalParts ConformalSmoothHarmonicSpace
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
def punctureReading (u : M → ℝ) : Fin L → ℂ → ℝ := fun j z ↦ u ((G.ends j).chart.symm z)
theorem principal_eq (c : V2.Coefficients order) (j : Fin L) (z : ℂ) :
    V2.principalPart order c j z = principalPart (order j) (fun n ↦ c ⟨j,n⟩) z := by
  simp [V2.principalPart, principalPart, PuncturePrincipalParts.logarithmic,
    realIndex, imaginaryIndex, realPole, imaginaryPole, complexPole, inv_pow]

theorem admissible_iff_coefficients (u : M → ℝ) :
    V2.Admissible G order u ↔ V2.IsHarmonic G.metric u ∧
      ∃ c, HasCoefficients order (fun j ↦ endRadii G j / 2) (punctureReading G u) c := by
  constructor
  · rintro ⟨hu,c,hc⟩
    refine ⟨hu, (fun j n ↦ c ⟨j,n⟩), fun j ↦ ?_⟩
    obtain ⟨B,hB⟩ := hc j
    refine ⟨B, fun z hz ↦ ?_⟩
    rw [← principal_eq]
    exact hB z (norm_pos_iff.mpr (by simpa using hz.2))
      (by simpa only [mem_ball,dist_zero_right] using hz.1)
  · rintro ⟨hu,c,hc⟩
    refine ⟨hu, WithLp.toLp 2 (fun i ↦ c i.1 i.2), fun j ↦ ?_⟩
    obtain ⟨B,hB⟩ := hc j
    refine ⟨B, fun z hz hzR ↦ ?_⟩
    have h := hB z ⟨by simpa only [mem_ball,dist_zero_right] using hzR,
      by simpa using (norm_pos_iff.mp hz)⟩
    simpa only [principal_eq, punctureReading] using h
theorem reading_full_annular_bounded (u : M → ℝ) (hu : Continuous u) :
    AnnularRemaindersBounded order (endRadii G) (punctureReading G u) := by
  intro c j r hr hrR
  let δ := min (r / 2) (commonRadius G)
  have hδ : 0 < δ := lt_min (half_pos hr) (commonRadius_pos G)
  have hδR : ∀ i, δ < endRadii G i := fun i ↦ (min_le_right _ _).trans_lt (commonRadius_lt G i)
  obtain ⟨C,hC⟩ := (G.truncations δ hδ hδR).exists_bound_of_continuousOn hu.continuousOn
  let ann : Set ℂ := closedBall 0 (endRadii G j) \ ball 0 r
  have hzero : ∀ z ∈ ann, z ≠ 0 := by
    intro z hz he
    subst z
    exact hz.2 (by simpa using hr)
  have hcont : ContinuousOn (principalPart (order j) (c j)) ann := by
    intro z hz
    exact (harmonicAt_principalPart (order j) (c j) (hzero z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : ℂ) (endRadii G j)).diff isOpen_ball).exists_bound_of_continuousOn hcont
  refine ⟨C+B, fun z hz ↦ ?_⟩
  have hzge : r ≤ ‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz.2
  have hzt : z ∈ (G.ends j).chart.target := by
    rw [(G.ends j).target]
    exact ⟨hz.1, by simpa using norm_pos_iff.mp (hr.trans_le hzge)⟩
  have hphys : (G.ends j).chart.symm z ∈ G.core ∪
      ⋃ i, {q ∈ (G.ends i).chart.source | δ ≤ ‖(G.ends i).chart q‖} := by
    refine Or.inr (Set.mem_iUnion.mpr ⟨j,(G.ends j).chart.map_target hzt,?_⟩)
    rw [(G.ends j).chart.right_inv hzt]
    exact (min_le_left _ _).trans ((half_le_self hr.le).trans hzge)
  have hcz := hC _ hphys
  have hbz := hB z ⟨mem_closedBall'.mpr (mem_ball'.mp hz.1).le,hz.2⟩
  change |u ((G.ends j).chart.symm z) - principalPart (order j) (c j) z| ≤ C+B
  exact (abs_sub _ _).trans (add_le_add
    (by simpa only [Real.norm_eq_abs] using hcz)
    (by simpa only [Real.norm_eq_abs] using hbz))
theorem admissible_iff_paperHarmonicSpace (u : M → ℝ) :
    V2.Admissible G order u ↔ u ∈ paperHarmonicSpace I order
      (endRadii G) (endCharts G) (nativeMetricOne G.metric) := by
  rw [mem_paperHarmonicSpace_iff]
  constructor
  · intro h
    obtain ⟨hs,hz⟩ := (isHarmonic_iff_intrinsic G.metric u).mp h.1
    refine ⟨hs,hz,?_⟩
    obtain ⟨_,c,hc⟩ := (admissible_iff_coefficients G order u).mp h
    have hg : AdmissibleGerm order (punctureReading G u) :=
      ⟨c,(fun j ↦ endRadii G j / 2),(fun _ ↦ half_pos (Real.exp_pos _)),hc⟩
    exact (admissible_fixed_iff_germ _ _ (fun _ ↦ Real.exp_pos _) _
      (reading_full_annular_bounded G order u hs.continuous)).mpr hg
  · rintro ⟨hs,hz,c,hc⟩
    apply (admissible_iff_coefficients G order u).mpr
    refine ⟨(isHarmonic_iff_intrinsic G.metric u).mpr ⟨hs,hz⟩,c,?_⟩
    intro j
    obtain ⟨B,hB⟩ := hc j
    refine ⟨B,fun z hz ↦ hB z ⟨?_,hz.2⟩⟩
    exact ball_subset_ball (half_le_self (Real.exp_pos _).le) hz.1
end Palomar.Paper1.BridgeV2
