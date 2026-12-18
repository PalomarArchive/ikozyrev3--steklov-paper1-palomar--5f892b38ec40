module
public import SteklovLean.Palomar.Paper1.BridgeV2.AsymptoticData
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric InnerProductSpace
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalArticleAsymptoticExtraction ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData ConformalVariableOrderPunctureAdmissibility
open ConformalPunctureCoordinateGerms ConformalRegularCoefficientExtraction
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
theorem hasData_principal_eq (u : publicHarmonicSpace G order) (q : V2.Data order)
    (hd : V2.HasData G order u q) :
    principalCoefficientMap order (analyticGeometry G) u = fun j n ↦ q.1 ⟨j,n⟩ := by
  have hc : HasCoefficients order (fun j ↦ endRadii G j / 2)
      (punctureReading G u) (fun j n ↦ q.1 ⟨j,n⟩) := by
    intro j
    obtain ⟨v,hs,_,heq,_⟩ := hd j
    have hsub : closedBall (0 : ℂ) (endRadii G j / 2) ⊆ ball 0 (endRadii G j) := by
      intro z hz
      have hzle : ‖z‖ ≤ endRadii G j / 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
      simpa only [mem_ball,dist_zero_right] using hzle.trans_lt (half_lt_self (Real.exp_pos _))
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) (endRadii G j / 2)).exists_bound_of_continuousOn
      (hs.continuousOn.mono hsub)
    refine ⟨B,fun z hz ↦ ?_⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz.2)
    have hzhalf : ‖z‖ < endRadii G j / 2 := by simpa only [mem_ball,dist_zero_right] using hz.1
    have h := heq z hz0 (hzhalf.trans (half_lt_self (Real.exp_pos _)))
    rw [← principal_eq]
    change |u.val ((G.ends j).chart.symm z) - V2.principalPart order q.1 j z| ≤ B
    rw [h,add_sub_cancel_left]
    simpa only [Real.norm_eq_abs] using hB z (by simpa only [mem_closedBall,dist_zero_right] using hzhalf.le)
  have hcanon := globalCoefficientMap_hasCoefficients order
    (endRadii G) (fun _ ↦ Real.exp_pos _) (endCharts G) ⟨u.val,u.property.1⟩
  have hcanon' : HasCoefficients order (fun j ↦ endRadii G j / 2)
      (punctureReading G u) (principalCoefficientMap order (analyticGeometry G) u) :=
    hasCoefficients_mono_radius _ (fun _ ↦ (half_lt_self (Real.exp_pos _)).le) hcanon
  exact coefficients_unique _ _ (fun _ ↦ half_pos (Real.exp_pos _)) hcanon' hc

theorem hasData_iff_publicDataMap (u : publicHarmonicSpace G order) (q : V2.Data order) :
    V2.HasData G order u q ↔ publicDataMap G order u = q := by
  constructor
  · intro hd
    have hc := hasData_principal_eq G order u q hd
    choose v hs hz heq hd0 hdm using hd
    let V : RegularPartFamily order (analyticGeometry G) u :=
      { toFun := v
        harmonic := fun j ↦ (Palomar.Paper1.Bridge.harmonicOn_ball_iff (v j) (endRadii G j)).mpr ⟨hs j,hz j⟩
        agrees := by
          intro j z hzt
          rw [hc]
          change v j z = u.val ((G.ends j).chart.symm z) -
            HigherOrderPuncturePrincipalParts.principalPart (order j) (fun n ↦ q.1 ⟨j,n⟩) z
          rw [← principal_eq]
          have h := heq j z (norm_pos_iff.mpr (by simpa using hzt.2))
            (by simpa only [mem_ball,dist_zero_right] using hzt.1)
          linarith }
    have hdmap := regularCoefficientMap_eq_of_family order (analyticGeometry G) u V
    apply Prod.ext
    · ext i
      exact congrArg (fun f ↦ f i.1 i.2) hc
    · ext i
      rcases i with ⟨j,i⟩
      rw [publicDataMap_snd,hdmap]
      change regularCoefficients (order j) (v j) i = q.2 ⟨j,i⟩
      have hindices : i = 0 ∨
          (∃ m : Fin (order j), i = HigherOrderPuncturePrincipalParts.realIndex m) ∨
          (∃ m : Fin (order j), i = HigherOrderPuncturePrincipalParts.imaginaryIndex m) := by
        by_cases hzero : i.val = 0
        · exact Or.inl (Fin.ext hzero)
        · by_cases hodd : i.val % 2 = 1
          · exact Or.inr (Or.inl ⟨⟨i.val / 2,by omega⟩,Fin.ext (by
              simp only [HigherOrderPuncturePrincipalParts.realIndex];omega)⟩)
          · exact Or.inr (Or.inr ⟨⟨(i.val-2)/2,by omega⟩,Fin.ext (by
              simp only [HigherOrderPuncturePrincipalParts.imaginaryIndex];omega)⟩)
      rcases hindices with hi | ⟨m,hi⟩ | ⟨m,hi⟩
      · subst i
        exact (regularCoefficients_zero (order j) (v j)).trans (hd0 j).symm
      · subst i
        exact (regularCoefficients_real m (v j)).trans (hdm j m).1.symm
      · subst i
        exact (regularCoefficients_imaginary m (v j)).trans (hdm j m).2.symm
  · intro hq
    rw [← hq]
    exact hasData_publicDataMap G order u
end Palomar.Paper1.BridgeV2
