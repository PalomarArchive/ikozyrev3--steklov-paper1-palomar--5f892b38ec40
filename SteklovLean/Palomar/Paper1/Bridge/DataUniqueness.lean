module

public import SteklovLean.Palomar.Paper1.Bridge.AsymptoticData

@[expose] public section

/-! Every public regular-part witness computes the same canonical asymptotic data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric InnerProductSpace
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData ConformalVariableOrderPunctureAdmissibility
open ConformalPunctureCoordinateGerms ConformalRegularCoefficientExtraction
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem hasData_principal_eq (u : publicHarmonicSpace S P) (q : DataSpace)
    (hd : HasData S P u q) :
    principalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u = fun _ ↦ q.1.ofLp := by
  obtain ⟨v, hs, _, heq, _⟩ := hd
  have hsub : closedBall (0 : ℂ) (P.radius / 2) ⊆ ball 0 P.radius := by
    intro z hz
    have hzle : ‖z‖ ≤ P.radius / 2 := by simpa only [mem_closedBall, dist_zero_right] using hz
    simpa only [mem_ball, dist_zero_right] using hzle.trans_lt (half_lt_self P.radius_pos)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (P.radius / 2)).exists_bound_of_continuousOn
    (hs.continuousOn.mono hsub)
  have hc : HasCoefficients (fun _ : Unit ↦ 1) (fun _ ↦ P.radius / 2)
      (punctureReading S P u) (fun _ ↦ q.1.ofLp) := by
    intro _
    refine ⟨B, fun z hz ↦ ?_⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz.2)
    have hzhalf : ‖z‖ < P.radius / 2 := by simpa only [mem_ball, dist_zero_right] using hz.1
    have h := heq z hz0 (hzhalf.trans (half_lt_self P.radius_pos))
    rw [principal_one]
    change |u.val (P.chart.symm z) - principal q.1 z| ≤ B
    rw [h, add_sub_cancel_left]
    simpa only [Real.norm_eq_abs] using hB z (by simpa only [mem_closedBall, dist_zero_right] using hzhalf.le)
  have hcanon := globalCoefficientMap_hasCoefficients (fun _ : Unit ↦ 1)
    (fun _ ↦ P.radius) (fun _ ↦ P.radius_pos) (fun _ ↦ P.chart)
    ⟨u.val, u.property.1⟩
  have hcanon' : HasCoefficients (fun _ : Unit ↦ 1) (fun _ ↦ P.radius / 2)
      (punctureReading S P u)
      (principalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u) :=
    hasCoefficients_mono_radius _ (fun _ ↦ (half_lt_self P.radius_pos).le) hcanon
  exact coefficients_unique _ _ (fun _ ↦ half_pos P.radius_pos) hcanon' hc

theorem hasData_iff_publicDataMap (u : publicHarmonicSpace S P) (q : DataSpace) :
    HasData S P u q ↔ publicDataMap S P u = q := by
  constructor
  · intro hd
    have hc := hasData_principal_eq S P u q hd
    obtain ⟨v, hs, hz, heq, hd0, hd1, hd2⟩ := hd
    let V : RegularPartFamily (fun _ : Unit ↦ 1) (punctureGeometry S P) u :=
      { toFun := fun _ ↦ v
        harmonic := fun _ ↦ (harmonicOn_ball_iff v P.radius).mpr ⟨hs, hz⟩
        agrees := by
          intro l z hzt
          rw [hc]
          change v z = u.val (P.chart.symm z) -
            HigherOrderPuncturePrincipalParts.principalPart 1 q.1.ofLp z
          rw [principal_one]
          have h := heq z (norm_pos_iff.mpr (by simpa using hzt.2))
            (by simpa only [mem_ball, dist_zero_right] using hzt.1)
          linarith }
    have hdmap := regularCoefficientMap_eq_of_family _ (punctureGeometry S P) u V
    apply Prod.ext
    · ext i
      exact congrArg (fun f ↦ f () i) hc
    · ext i
      rw [publicDataMap_snd, hdmap]
      change regularCoefficients 1 v i = q.2 i
      fin_cases i
      · exact (regularCoefficients_zero 1 v).trans hd0.symm
      · exact (regularCoefficients_one_one v).trans hd1.symm
      · exact (regularCoefficients_one_two v).trans hd2.symm
  · intro hq
    rw [← hq]
    exact hasData_publicDataMap S P u

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.hasData_iff_publicDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.hasData_iff_publicDataMap
