module

public import SteklovLean.HuberLocalBoundaryCoordinate

@[expose] public section

/-! Finite C2 curve regularity suffices for genuine boundary coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Manifold Bundle Module
open scoped ContDiff Topology
namespace Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "K" => 𝓡∂ 2

theorem tangential_deriv_ne_zero (F : ℝ → V) (t : ℝ)
    (HF : ContDiffAt ℝ 2 F t) (Hreg : deriv F t≠0)
    (Hnormal : (fun s ↦ F s 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ))) :
    deriv (fun s ↦ F s 1) t≠0 := by
  have Hcoord (i : Fin 2) : deriv (fun s ↦ F s i) t=WithLp.ofLp (deriv F t) i := by
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
      (HF.differentiableAt (by simp)).hasDerivAt |>.deriv
  have Hzero : WithLp.ofLp (deriv F t) 0=0 := by
    rw [←Hcoord 0,Hnormal.deriv_eq]
    simp
  intro hz
  apply Hreg
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i
  · exact Hzero
  · exact (Hcoord 1).symm.trans hz

theorem exists_tangential_coordinate (F : ℝ → V) (t : ℝ)
    (HF : ContDiffAt ℝ 2 F t) (Hreg : deriv F t≠0)
    (Hnormal : (fun s ↦ F s 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ))) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      (Q : ℝ → ℝ)=(fun s ↦ F s 1) ∧ t∈Q.source ∧
      deriv (fun s ↦ F s 1) t≠0 := by
  have Hsmooth : ContDiffAt ℝ 2 (fun s ↦ F s 1) t :=
    (show ContDiff ℝ 2 (EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ) from
      ContinuousLinearMap.contDiff _).contDiffAt.comp t HF
  have Hnonzero := tangential_deriv_ne_zero F t HF Hreg Hnormal
  have Hstrict := Hsmooth.hasStrictDerivAt (by simp)
  have H := Hstrict.hasStrictFDerivAt_equiv Hnonzero
  exact ⟨H.toOpenPartialHomeomorph _,H.toOpenPartialHomeomorph_coe,
    H.mem_toOpenPartialHomeomorph_source,Hnonzero⟩

theorem exists_centered_coordinate (F : ℝ → V) (t : ℝ)
    (HF : ContDiffAt ℝ 2 F t) (Hreg : deriv F t≠0)
    (Hnormal : (fun s ↦ F s 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)))
    (P : ℝ → Prop) (HP : ∀ᶠ s in 𝓝 t,P s) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      (Q : ℝ → ℝ)=(fun s ↦ F s 1-F t 1) ∧ t∈Q.source ∧ Q t=0 ∧
      ∀ s∈Q.source,P s ∧ F s 0=0 ∧ ContDiffAt ℝ 1 F s ∧
        DifferentiableAt ℝ Q s := by
  obtain ⟨Q,HQ,Ht,Hne⟩ := exists_tangential_coordinate F t HF Hreg Hnormal
  have HC : ∀ᶠ s in 𝓝 t,ContDiffAt ℝ 1 F s :=
    (HF.of_le (by simp : (1 : ℕ∞ω)≤2)).eventually (by norm_num)
  have HG : ∀ᶠ s in 𝓝 t,P s ∧ F s 0=0 ∧ ContDiffAt ℝ 1 F s := by
    filter_upwards [HP,Hnormal,HC] with s hs hn hc
    exact ⟨hs,hn,hc⟩
  obtain ⟨U,HU,hU,htU⟩ := mem_nhds_iff.mp HG
  let R := (Q.restrOpen U hU).trans (Homeomorph.subRight (F t 1)).toOpenPartialHomeomorph
  have Hsource : R.source=Q.source∩U := by
    simp [R,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.restrOpen_source]
  have Hread : (R : ℝ → ℝ)=(fun s ↦ F s 1-F t 1) := by
    funext s
    change Q s-F t 1=F s 1-F t 1
    rw [show Q s=F s 1 from congrFun HQ s]
  refine ⟨R,Hread,?_,?_,?_⟩
  · rw [Hsource];exact ⟨Ht,htU⟩
  · rw [show R t=F t 1-F t 1 from congrFun Hread t,sub_self]
  · intro s hs
    obtain ⟨hp,hn,hc⟩ := HU ((Hsource ▸ hs).2)
    refine ⟨hp,hn,hc,?_⟩
    rw [Hread]
    exact (((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).differentiableAt.comp s
      (hc.differentiableAt (by norm_num))).sub_const _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold K ∞ Y]

theorem exists_curve_chart_coordinate (β : ℝ → Y) (t : ℝ)
    (Hβ : ContMDiffAt 𝓘(ℝ,ℝ) K 2 β t)
    (Hreg : mfderiv 𝓘(ℝ,ℝ) K β t 1≠0)
    (Hnormal : (fun s ↦ (extChartAt K (β t) (β s)) 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)))
    (P : ℝ → Prop) (HP : ∀ᶠ s in 𝓝 t,P s) :
    ∃ Q : OpenPartialHomeomorph ℝ ℝ,
      (Q : ℝ → ℝ)=(fun s ↦ (extChartAt K (β t) (β s)) 1-(extChartAt K (β t) (β t)) 1) ∧
      t∈Q.source ∧ Q t=0 ∧
      (∀ s∈Q.source,P s ∧ DifferentiableAt ℝ Q s ∧
        (extChartAt K (β t)).symm ((extChartAt K (β t) (β t))+
          Q s • EuclideanSpace.single (1 : Fin 2) 1)=β s) ∧
      (∀ r∈Q.target,(extChartAt K (β t) (β t))+
        r • EuclideanSpace.single (1 : Fin 2) 1∈(extChartAt K (β t)).target) := by
  let F := extChartAt K (β t) ∘ β
  have hp : β t∈(chartAt (EuclideanHalfSpace 2) (β t)).source := mem_chart_source _ _
  have HC := contMDiffAt_extChartAt' (I := K) (n := 2) hp
  have HF : ContDiffAt ℝ 2 F t := (HC.comp t Hβ).contDiffAt
  have HI := isInvertible_mfderiv_extChartAt (I := K) (x := β t) (y := β t)
    (by simpa only [extChartAt_source] using hp)
  have Hchain := mfderiv_comp t (HC.mdifferentiableAt (by simp))
    (Hβ.mdifferentiableAt (by simp))
  have Hvel := DFunLike.congr_fun Hchain (1:ℝ)
  rw [mfderiv_eq_fderiv] at Hvel
  change deriv F t=mfderiv K 𝓘(ℝ,V) (extChartAt K (β t)) (β t)
    (mfderiv 𝓘(ℝ,ℝ) K β t 1) at Hvel
  have HFreg : deriv F t≠0 := by
    intro hz
    have Hz := congrArg (mfderiv K 𝓘(ℝ,V) (extChartAt K (β t)) (β t)).inverse Hvel
    rw [hz,map_zero,HI.inverse_apply_self] at Hz
    exact Hreg Hz.symm
  have Hsource : ∀ᶠ s in 𝓝 t,β s∈(chartAt (EuclideanHalfSpace 2) (β t)).source :=
    Hβ.continuousAt ((chartAt (EuclideanHalfSpace 2) (β t)).open_source.mem_nhds hp)
  have HG : ∀ᶠ s in 𝓝 t,P s ∧ β s∈(chartAt (EuclideanHalfSpace 2) (β t)).source :=
    HP.and Hsource
  obtain ⟨Q,HQ,Ht,HQt,Hlocal⟩ := exists_centered_coordinate F t HF HFreg Hnormal _ HG
  have Hline := SteklovLean.HuberLocalBoundaryCoordinate.centered_line_read F t Q HQ Ht (fun s hs ↦ (Hlocal s hs).2.1)
  refine ⟨Q,HQ,Ht,HQt,?_,?_⟩
  · intro s hs
    obtain ⟨⟨hps,hcs⟩,_,_,hds⟩ := Hlocal s hs
    refine ⟨hps,hds,?_⟩
    change (extChartAt K (β t)).symm (F t+Q s • EuclideanSpace.single 1 1)=β s
    rw [←Hline s hs]
    exact (extChartAt K (β t)).left_inv (by simpa only [extChartAt_source] using hcs)
  · intro r hr
    let s := Q.symm r
    have hs : s∈Q.source := Q.map_target hr
    have Hqr : Q s=r := Q.right_inv hr
    rw [←Hqr]
    change F t+Q s • EuclideanSpace.single 1 1∈(extChartAt K (β t)).target
    rw [←Hline s hs]
    exact (extChartAt K (β t)).map_source
      (by simpa only [extChartAt_source] using (Hlocal s hs).1.2)

end Palomar.Paper1.Bridge.FiniteBoundaryCurveCoordinates
