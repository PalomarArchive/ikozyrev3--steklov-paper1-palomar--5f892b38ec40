module

public import SteklovLean.RiemannianBoundaryArclength
public import SteklovLean.RealUnitDerivativeRigidity

@[expose] public section
/-! # Genuine arclength transitions are locally rigid real isometries

The actual unit-speed inverse curves give absolute derivative one on every
valid overlap. Each ACTUAL connected overlap component has one fixed affine
sign and shift. The associated affine germ is unique. No orientation or
connectedness of the entire overlap is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace SteklovLean.RiemannianBoundaryArclengthTransition
open SteklovLean.RiemannianBoundaryArclength
open RiemannianBoundaryAtlas RiemannianBoundaryLength RiemannianSmoothBoundaryDensity
open FullChartBoundaryParameter FullChartBoundaryTransition SmoothMetricEnergyMeasure
open FullChartAffineWeakJet ImmersionChartConormal IsManifold
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Unit speed in the ORIGINAL metric forces unit absolute transition derivative. -/
theorem abs_deriv_transition (c d : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    |deriv ((metricChart e g c).symm.trans (metricChart e g d)) s| = 1 := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  let B := metricChart e g c
  let C := metricChart e g d
  let T := B.symm.trans C
  let γB : ℝ → X := Subtype.val ∘ B.symm
  let γC : ℝ → X := Subtype.val ∘ C.symm
  have hsB : s ∈ B.target := hs.1
  have htC : T s ∈ C.target := (T.map_source hs).1
  have hT := ((contDiffOn_metricChart_transition e g c d) s hs).contDiffAt
    (T.open_source.mem_nhds hs)
  have hC := (Classical.choose_spec (exists_physical_arclength_chart e g d)).2.2.2.2.1
  have hγC : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ γC (T s) :=
    hC.contMDiffAt (C.open_target.mem_nhds htC)
  have he : γC ∘ T =ᶠ[𝓝 s] γB := by
    filter_upwards [T.open_source.mem_nhds hs] with t ht
    exact congrArg Subtype.val (C.left_inv ht.2)
  have hi1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) T s 1 = deriv T s := by
    rw [mfderiv_eq_fderiv]
    rfl
  have hchain : mfderiv 𝓘(ℝ,ℝ) I γB s 1 =
      deriv T s • mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1 := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) I (γC ∘ T) s 1 := by rw [he.mfderiv_eq]; rfl
      _ = mfderiv 𝓘(ℝ,ℝ) I γC (T s) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) T s 1) :=
        DFunLike.congr_fun (mfderiv_comp s (hγC.mdifferentiableAt (by simp))
          (hT.differentiableAt (by simp)).mdifferentiableAt) 1
      _ = mfderiv 𝓘(ℝ,ℝ) I γC (T s) (deriv T s • (1 : ℝ)) := by
        rw [hi1]; simp only [smul_eq_mul,mul_one]
      _ = _ := map_smul _ _ _
  have huB := unit_speed_metricChart e g c hsB
  have huC := unit_speed_metricChart e g d htC
  change g.inner (γB s) (mfderiv 𝓘(ℝ,ℝ) I γB s 1) (mfderiv 𝓘(ℝ,ℝ) I γB s 1)=1 at huB
  change g.inner (γC (T s)) (mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)
    (mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)=1 at huC
  rw [hchain, ← he.eq_of_nhds] at huB
  simp only [Function.comp_apply] at huB
  have hbilin := (g.inner (γC (T s))).map_smul (deriv T s) (mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)
  have hbval := congrArg (fun L ↦ L (deriv T s • mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)) hbilin
  rw [hbval] at huB
  change deriv T s * g.inner (γC (T s)) (mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)
    (deriv T s • mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)=1 at huB
  rw [(g.inner (γC (T s)) (mfderiv 𝓘(ℝ,ℝ) I γC (T s) 1)).map_smul] at huB
  simp only [smul_eq_mul,huC,mul_one] at huB
  have hsq : (deriv T s)^2 = 1 := by nlinarith [huB]
  have habs : |deriv T s|^2 = 1 := by simpa only [sq_abs] using hsq
  nlinarith [abs_nonneg (deriv T s)]

/-- A positive transition in the original boundary coordinates stays positive
after the two positive arclength reparameterizations. The selected physical
charts retain those reparameterizations in their existential witnesses. -/
theorem deriv_transition_pos_of_boundary_chart
    (c d : (I).boundary X)
    (hbase : ∀ u ∈ ((chart e c).symm.trans (chart e d)).source,
      HasDerivAt ((chart e c).symm.trans (chart e d))
        (deriv ((chart e c).symm.trans (chart e d)) u) u ∧
        0 < deriv ((chart e c).symm.trans (chart e d)) u)
    {s : ℝ}
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    0 < deriv ((metricChart e g c).symm.trans (metricChart e g d)) s := by
  let Achart := chart e c
  let Dchart := chart e d
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  let U := Achart.symm.trans Dchart
  obtain ⟨A, hAsub, _hAcont, _hAicon, _hAder, hAiDer, hAc⟩ :=
    metricChart_oriented_factorization e g c
  obtain ⟨D, hDsub, _hDcont, _hDicon, hDder, _hDiDer, hDc⟩ :=
    metricChart_oriented_factorization e g d
  let V := (A.symm.trans U).trans D
  have hTV : T = V := by
    dsimp [T, V, U, Achart, Dchart]
    calc
      _ = ((chart e c).trans A).symm.trans ((chart e d).trans D) := by rw [hAc, hDc]
      _ = (A.symm.trans (chart e c).symm).trans ((chart e d).trans D) := by
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
      _ = A.symm.trans ((chart e c).symm.trans ((chart e d).trans D)) :=
        OpenPartialHomeomorph.trans_assoc _ _ _
      _ = A.symm.trans (((chart e c).symm.trans (chart e d)).trans D) := by
        congr 1
        exact (OpenPartialHomeomorph.trans_assoc _ _ _).symm
      _ = (A.symm.trans U).trans D := by
        rw [← OpenPartialHomeomorph.trans_assoc]
  have hsV : s ∈ V.source := by rw [← hTV]; exact hs
  rw [OpenPartialHomeomorph.trans_source] at hsV
  change s ∈ (A.symm.trans U).source ∧ (A.symm.trans U) s ∈ D.source at hsV
  have hsInner : s ∈ (A.symm.trans U).source := hsV.1
  have hvD : (A.symm.trans U) s ∈ D.source := hsV.2
  rw [OpenPartialHomeomorph.trans_source] at hsInner
  change s ∈ A.symm.source ∧ A.symm s ∈ U.source at hsInner
  have hsA : s ∈ A.target := by simpa only [A.symm_source] using hsInner.1
  have hu : A.symm s ∈ U.source := hsInner.2
  have hv : U (A.symm s) ∈ D.source := by
    change (A.symm.trans U) s ∈ D.source at hvD
    simpa only [OpenPartialHomeomorph.trans_apply] using hvD
  have hAinv := hAiDer s hsA
  have hApos : 0 < deriv A.symm s := by
    rw [hAinv.deriv]
    exact inv_pos.mpr (density_pos e (metricOne e g) (centre e c) (c : X)
      (hAsub (A.map_target hsA)))
  have hDforward := hDder (U (A.symm s)) hv
  have hDpos : 0 < deriv D (U (A.symm s)) := by
    rw [hDforward.deriv]
    exact density_pos e (metricOne e g) (centre e d) (d : X)
      (hDsub hv)
  have hU := hbase (A.symm s) hu
  have hcomp1 := hU.1.comp s hAinv
  have hcomp2 := hDforward.comp s hcomp1
  have hTVfun : (T : ℝ → ℝ) = fun r ↦ D (U (A.symm r)) := by
    have h := congrArg (fun f : OpenPartialHomeomorph ℝ ℝ ↦ (f : ℝ → ℝ)) hTV
    simpa [V, U, Function.comp_def] using h
  have hchain : HasDerivAt (fun r : ℝ ↦ D (U (A.symm r)))
      (deriv D (U (A.symm s)) * (deriv U (A.symm s) * deriv A.symm s)) s := by
    simpa only [Function.comp_def, hDforward.deriv, hU.1.deriv, hAinv.deriv] using hcomp2
  have hchainT : HasDerivAt (T : ℝ → ℝ)
      (deriv D (U (A.symm s)) * (deriv U (A.symm s) * deriv A.symm s)) s :=
    hchain.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun r ↦ congrFun hTVfun r))
  rw [hchainT.deriv]
  exact mul_pos hDpos (mul_pos hU.2 hApos)

/-- The connected part of the ACTUAL overlap containing the specified parameter. -/
def overlapComponent (c d : (I).boundary X) (s : ℝ) : Set ℝ :=
  connectedComponentIn ((metricChart e g c).symm.trans (metricChart e g d)).source s

/-- One fixed sign and shift on each connected overlap component; this is not
an assertion of one global sign on a disconnected whole overlap. -/
theorem exists_affine_on_component (c d : (I).boundary X) (s : ℝ) :
    ∃ a b : ℝ, (a=1 ∨ a = -1) ∧
      EqOn ((metricChart e g c).symm.trans (metricChart e g d))
        (fun t ↦ a*t+b) (overlapComponent e g c d s) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  have hsub : overlapComponent e g c d s ⊆ T.source := connectedComponentIn_subset _ _
  exact RealUnitDerivativeRigidity.exists_affine_of_abs_deriv_eq_one
    T.open_source.connectedComponentIn isPreconnected_connectedComponentIn
    ((contDiffOn_metricChart_transition e g c d).of_le (by simp) |>.mono hsub)
    (fun t ht ↦ abs_deriv_transition e g c d (hsub ht))

/-- An actual connected overlap transition extends to a constructed global real isometry. -/
theorem exists_isometryEquiv_on_component (c d : (I).boundary X) (s : ℝ) :
    ∃ F : ℝ ≃ᵢ ℝ, EqOn ((metricChart e g c).symm.trans (metricChart e g d))
      F (overlapComponent e g c d s) := by
  obtain ⟨a,b,ha,h⟩ := exists_affine_on_component e g c d s
  exact ⟨RealUnitDerivativeRigidity.rigidEquiv a b ha,h⟩

/-- Literal preservation of real distances on the entire actual connected overlap. -/
theorem isometry_on_component (c d : (I).boundary X) (s : ℝ) :
    Isometry (fun t : overlapComponent e g c d s ↦
      ((metricChart e g c).symm.trans (metricChart e g d)) t) := by
  obtain ⟨F,hF⟩ := exists_isometryEquiv_on_component e g c d s
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [hF x.property,hF y.property]
  exact F.isometry.dist_eq x y

/-- The affine coefficients of the actual transition GERM are uniquely determined. -/
theorem exists_unique_affine_germ (c d : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    ∃! p : ℝ × ℝ, (p.1=1 ∨ p.1 = -1) ∧
      ((metricChart e g c).symm.trans (metricChart e g d) : ℝ → ℝ) =ᶠ[𝓝 s]
        (fun t ↦ p.1*t+p.2) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  obtain ⟨a,b,ha,h⟩ := exists_affine_on_component e g c d s
  have hU : overlapComponent e g c d s ∈ 𝓝 s :=
    T.open_source.connectedComponentIn.mem_nhds (mem_connectedComponentIn hs)
  have he : (T : ℝ → ℝ) =ᶠ[𝓝 s] (fun t ↦ a*t+b) := by
    filter_upwards [hU] with t ht
    exact h ht
  refine ⟨(a,b),⟨ha,he⟩,?_⟩
  intro q hq
  obtain ⟨h1,h2⟩ := RealUnitDerivativeRigidity.affine_coefficients_unique
    (hq.2.symm.trans he)
  exact Prod.ext h1 h2

/-- The actual connected overlap contains a neighborhood; there the genuine
coordinate change agrees with a global real isometry. -/
theorem exists_local_isometryEquiv (c d : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    ∃ F : ℝ ≃ᵢ ℝ,
      ((metricChart e g c).symm.trans (metricChart e g d) : ℝ → ℝ) =ᶠ[𝓝 s] F := by
  obtain ⟨p,hp,hunique⟩ := exists_unique_affine_germ e g c d hs
  exact ⟨RealUnitDerivativeRigidity.rigidEquiv p.1 p.2 hp.1,hp.2⟩

/-- The unique actual affine germ coefficients, constructed from unit speed. -/
def germCoefficients (c d : (I).boundary X) (s : ℝ)
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) : ℝ × ℝ :=
  Classical.choose (exists_unique_affine_germ e g c d hs).exists

theorem germCoefficients_spec (c d : (I).boundary X) (s : ℝ)
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    ((germCoefficients e g c d s hs).1=1 ∨ (germCoefficients e g c d s hs).1 = -1) ∧
      ((metricChart e g c).symm.trans (metricChart e g d) : ℝ → ℝ) =ᶠ[𝓝 s]
        (fun t ↦ (germCoefficients e g c d s hs).1*t+(germCoefficients e g c d s hs).2) :=
  Classical.choose_spec (exists_unique_affine_germ e g c d hs).exists

/-- Reversing the actual coordinate change reverses its affine germ, including
its shift. The inverse sign equals the forward sign because it is plus/minus one. -/
theorem germCoefficients_inverse (c d : (I).boundary X) (s : ℝ)
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    let T := (metricChart e g c).symm.trans (metricChart e g d)
    let p := germCoefficients e g c d s hs
    germCoefficients e g d c (T s) (T.map_source hs) = (p.1,-p.1*p.2) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  let p := germCoefficients e g c d s hs
  let q := germCoefficients e g d c (T s) (T.map_source hs)
  have hp := germCoefficients_spec e g c d s hs
  have hq := germCoefficients_spec e g d c (T s) (T.map_source hs)
  have he : (fun t : ℝ ↦ (q.1*p.1)*t+(q.1*p.2+q.2)) =ᶠ[𝓝 s]
      (fun t : ℝ ↦ (1 : ℝ)*t+0) := by
    filter_upwards [T.open_source.mem_nhds hs,hp.2,
      hq.2.comp_tendsto (T.continuousAt hs)] with t ht hpt hqt
    dsimp only [Function.comp_apply] at hqt
    have hleft := T.left_inv ht
    change ((metricChart e g d).symm.trans (metricChart e g c)) (T t)=t at hleft
    rw [hqt,hpt] at hleft
    change (q.1*p.1)*t+(q.1*p.2+q.2)=(1 : ℝ)*t+0
    nlinarith [hleft]
  obtain ⟨h1,h2⟩ := RealUnitDerivativeRigidity.affine_coefficients_unique he
  have hqa : q.1=p.1 := by
    rcases hp.1 with h | h <;> change p.1=_ at h <;> nlinarith [h1]
  change q=(p.1,-p.1*p.2)
  refine Prod.ext ?_ ?_
  · exact hqa
  change q.2 = -p.1*p.2
  rw [hqa] at h2
  linarith

/-- Two valid successive overlaps give the genuine direct third overlap.
This source condition is derived from the actual inverse chart identity. -/
theorem mem_source_cocycle (c d a : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source)
    (ht : ((metricChart e g c).symm.trans (metricChart e g d)) s ∈
      ((metricChart e g d).symm.trans (metricChart e g a)).source) :
    s ∈ ((metricChart e g c).symm.trans (metricChart e g a)).source := by
  refine ⟨hs.1,?_⟩
  have h := ht.2
  change (metricChart e g d).symm ((metricChart e g d) ((metricChart e g c).symm s)) ∈
    (metricChart e g a).source at h
  have hi : (metricChart e g d).symm ((metricChart e g d) ((metricChart e g c).symm s)) =
      (metricChart e g c).symm s := (metricChart e g d).left_inv hs.2
  rwa [hi] at h

/-- The derived signs and shifts satisfy the actual affine cocycle law.
In particular its first coordinate is the two-valued sign cocycle needed to
construct the unit tangent double cover without assuming orientation. -/
theorem germCoefficients_cocycle (c d a : (I).boundary X) (s : ℝ)
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source)
    (ht : ((metricChart e g c).symm.trans (metricChart e g d)) s ∈
      ((metricChart e g d).symm.trans (metricChart e g a)).source) :
    let p := germCoefficients e g c d s hs
    let q := germCoefficients e g d a
      (((metricChart e g c).symm.trans (metricChart e g d)) s) ht
    germCoefficients e g c a s (mem_source_cocycle e g c d a hs ht) =
      (q.1*p.1,q.1*p.2+q.2) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  let p := germCoefficients e g c d s hs
  let q := germCoefficients e g d a (T s) ht
  let r := germCoefficients e g c a s (mem_source_cocycle e g c d a hs ht)
  have hp := germCoefficients_spec e g c d s hs
  have hq := germCoefficients_spec e g d a (T s) ht
  have hr := germCoefficients_spec e g c a s (mem_source_cocycle e g c d a hs ht)
  have he : (fun t : ℝ ↦ r.1*t+r.2) =ᶠ[𝓝 s]
      (fun t : ℝ ↦ (q.1*p.1)*t+(q.1*p.2+q.2)) := by
    filter_upwards [T.open_source.mem_nhds hs,hp.2,
      hq.2.comp_tendsto (T.continuousAt hs),hr.2] with t ht' hpt hqt hrt
    dsimp only [Function.comp_apply] at hqt
    have hid : ((metricChart e g c).symm.trans (metricChart e g a)) t =
        ((metricChart e g d).symm.trans (metricChart e g a)) (T t) := by
      change (metricChart e g a) ((metricChart e g c).symm t) =
        (metricChart e g a) ((metricChart e g d).symm
          ((metricChart e g d) ((metricChart e g c).symm t)))
      have hi : (metricChart e g d).symm ((metricChart e g d) ((metricChart e g c).symm t)) =
          (metricChart e g c).symm t := (metricChart e g d).left_inv ht'.2
      rw [hi]
    rw [hrt,hqt,hpt] at hid
    change r.1*t+r.2=(q.1*p.1)*t+(q.1*p.2+q.2)
    nlinarith [hid]
  obtain ⟨h1,h2⟩ := RealUnitDerivativeRigidity.affine_coefficients_unique he
  exact Prod.ext h1 h2

/-- The identity chart change has the identity affine germ. -/
theorem germCoefficients_self (c : (I).boundary X) (s : ℝ)
    (hs : s ∈ (metricChart e g c).target) :
    germCoefficients e g c c s ⟨hs,(metricChart e g c).map_target hs⟩ = (1,0) := by
  let T := (metricChart e g c).symm.trans (metricChart e g c)
  have ht : s ∈ T.source := ⟨hs,(metricChart e g c).map_target hs⟩
  have hp := germCoefficients_spec e g c c s ht
  have hi : (T : ℝ → ℝ) =ᶠ[𝓝 s] (fun t : ℝ ↦ 1*t+0) := by
    filter_upwards [T.open_source.mem_nhds ht] with t hmem
    change (metricChart e g c) ((metricChart e g c).symm t)=1*t+0
    simpa only [one_mul,add_zero] using (metricChart e g c).right_inv hmem.1
  obtain ⟨h1,h2⟩ := RealUnitDerivativeRigidity.affine_coefficients_unique (hp.2.symm.trans hi)
  exact Prod.ext h1 h2

/-- The constructed coefficients are the actual derivative and intercept.
This identity also eliminates dependence on source-membership proof choices. -/
theorem germCoefficients_eq_formula (c d : (I).boundary X) (s : ℝ)
    (hs : s ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source) :
    let T := (metricChart e g c).symm.trans (metricChart e g d)
    germCoefficients e g c d s hs = (deriv T s,T s-deriv T s*s) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  let p := germCoefficients e g c d s hs
  have hp := germCoefficients_spec e g c d s hs
  have hlin : HasDerivAt (fun t : ℝ ↦ p.1*t+p.2) p.1 s := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id s).const_mul p.1).add_const p.2
  have hd : deriv T s=p.1 := hp.2.deriv_eq.trans hlin.deriv
  have hv : T s=p.1*s+p.2 := hp.2.eq_of_nhds
  change p=(deriv T s,T s-deriv T s*s)
  apply Prod.ext hd.symm
  change p.2=T s-deriv T s*s
  rw [hd,hv]
  ring

/-- The derived affine coefficients vary continuously on the ACTUAL overlap.
Their first coordinate is the continuous, two-valued orientation sign cocycle. -/
theorem continuous_germCoefficients (c d : (I).boundary X) :
    Continuous (fun s : ((metricChart e g c).symm.trans (metricChart e g d)).source ↦
      germCoefficients e g c d s s.property) := by
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  have hT : Continuous (fun s : T.source ↦ T s) := continuousOn_iff_continuous_domRestrict.mp T.continuousOn
  have hd : Continuous (fun s : T.source ↦ deriv T s) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((contDiffOn_metricChart_transition e g c d).continuousOn_deriv_of_isOpen
        T.open_source (by simp))
  have he : (fun s : T.source ↦ germCoefficients e g c d s s.property) =
      (fun s : T.source ↦ (deriv T s,T s-deriv T s*s)) := by
    funext s
    exact germCoefficients_eq_formula e g c d s s.property
  rw [he]
  exact hd.prodMk (hT.sub (hd.mul continuous_subtype_val))

end SteklovLean.RiemannianBoundaryArclengthTransition

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.abs_deriv_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.abs_deriv_transition

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.deriv_transition_pos_of_boundary_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.deriv_transition_pos_of_boundary_chart

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.exists_affine_on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.exists_affine_on_component

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.exists_isometryEquiv_on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.exists_isometryEquiv_on_component

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.isometry_on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.isometry_on_component

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.exists_unique_affine_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.exists_unique_affine_germ

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.exists_local_isometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.exists_local_isometryEquiv

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_spec

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_inverse

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.mem_source_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.mem_source_cocycle

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_cocycle

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_self

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.germCoefficients_eq_formula

/-- info: 'SteklovLean.RiemannianBoundaryArclengthTransition.continuous_germCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclengthTransition.continuous_germCoefficients
