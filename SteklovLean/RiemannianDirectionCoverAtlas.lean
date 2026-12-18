module

public import SteklovLean.RiemannianBoundaryUnitCover
public import SteklovLean.RealUnitDerivativeRigidity

@[expose] public section

/-! # Signed smooth arclength atlas on the actual direction cover

Actual discrete sheets of the constructed cover supply signed coordinates.
Their transition derivatives are positive one, derived from the actual sign
cocycle rather than from an orientation assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianDirectionCoverAtlas
open RiemannianBoundaryArclength RiemannianBoundaryArclengthTransition RiemannianBoundaryUnitCover

/-- Projection from one actual open discrete sheet, with its actual inverse. -/
def sheetProjection {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    [DiscreteTopology F] (v : F) : OpenPartialHomeomorph (Y × F) Y where
  toFun := Prod.fst
  invFun y := (y,v)
  source := {q | q.2=v}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := rfl
  left_inv' q hq := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact hq.symm
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete ({v} : Set F)).preimage continuous_snd
  open_target := isOpen_univ
  continuousOn_toFun := continuous_fst.continuousOn
  continuousOn_invFun := (continuous_id.prodMk continuous_const).continuousOn

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "Cover" => FiberBundleCore.TotalSpace (core e g)

/-- The actual center's sheet is composed with its original-metric boundary
chart, and its chosen sign makes the coordinate increase along that direction. -/
def signedChart (p : Cover) : OpenPartialHomeomorph Cover ℝ := by
  let := discrete_unitSign
  exact ((((core e g).localTriv p.proj).toOpenPartialHomeomorph.trans
    (sheetProjection p.2)).trans (metricChart e g p.proj)).transHomeomorph
      (RealUnitDerivativeRigidity.rigidEquiv p.2.val 0 p.2.property).toHomeomorph

theorem signedChart_apply (p q : Cover) :
    signedChart e g p q = p.2.val*(metricChart e g p.proj) q.proj := by
  change p.2.val*(metricChart e g p.proj) q.proj+0=_
  exact add_zero _

/-- The source is exactly the actual boundary chart and the selected discrete sheet. -/
theorem mem_signedChart_source (p q : Cover) :
    q ∈ (signedChart e g p).source ↔ q.proj ∈ (metricChart e g p.proj).source ∧
      (((core e g).localTriv p.proj) q).2=p.2 := by
  change ((q.proj ∈ (metricChart e g p.proj).source ∧
    (((core e g).localTriv p.proj) q).2=p.2) ∧
      q.proj ∈ (metricChart e g p.proj).source) ↔ _
  tauto

theorem signedChart_self_mem (p : Cover) : p ∈ (signedChart e g p).source := by
  apply (mem_signedChart_source e g p p).mpr
  refine ⟨metricChart_self_mem e g p.proj,?_⟩
  exact congrArg Prod.snd ((core e g).localTrivAt_apply p)

theorem signedChart_self_zero (p : Cover) : signedChart e g p p=0 := by
  rw [signedChart_apply,metricChart_self_zero,mul_zero]

/-- The inverse signed coordinate has the actual original boundary reading. -/
theorem signedChart_symm_reading (p : Cover) {t : ℝ} (ht : t ∈ (signedChart e g p).target) :
    (metricChart e g p.proj) ((signedChart e g p).symm t).proj=p.2.val*t := by
  have hv := (signedChart e g p).right_inv ht
  rw [signedChart_apply] at hv
  rcases p.2.property with h | h <;> rw [h] at hv ⊢ <;> linarith

/-- The projected inverse is the ORIGINAL boundary chart inverse at the signed parameter. -/
theorem signedChart_symm_proj (p : Cover) {t : ℝ} (ht : t ∈ (signedChart e g p).target) :
    ((signedChart e g p).symm t).proj=(metricChart e g p.proj).symm (p.2.val*t) := by
  have hq := (mem_signedChart_source e g p _).mp ((signedChart e g p).map_target ht)
  rw [←signedChart_symm_reading e g p ht]
  exact ((metricChart e g p.proj).left_inv hq.1).symm

/-- Valid signed overlap gives the genuine original boundary transition source. -/
theorem reading_mem_transition_source (p q : Cover) {s : ℝ}
    (hs : s ∈ ((signedChart e g p).symm.trans (signedChart e g q)).source) :
    p.2.val*s ∈ ((metricChart e g p.proj).symm.trans (metricChart e g q.proj)).source := by
  have hp := (mem_signedChart_source e g p _).mp ((signedChart e g p).map_target hs.1)
  have hq := (mem_signedChart_source e g q _).mp hs.2
  have h := reading_mem_source e g p.proj q.proj ((signedChart e g p).symm s).proj ⟨hp.1,hq.1⟩
  rwa [signedChart_symm_reading e g p hs.1] at h

/-- The ACTUAL signed transition is the conjugated original boundary transition. -/
theorem transition_apply (p q : Cover) {s : ℝ}
    (hs : s ∈ ((signedChart e g p).symm.trans (signedChart e g q)).source) :
    ((signedChart e g p).symm.trans (signedChart e g q)) s =
      q.2.val*((metricChart e g p.proj).symm.trans (metricChart e g q.proj)) (p.2.val*s) := by
  rw [OpenPartialHomeomorph.trans_apply,signedChart_apply,signedChart_symm_proj e g p hs.1]
  rfl

/-- On an actual common sheet, the two direction readings are related by the
DERIVED original-metric sign, not by an assumed oriented transition law. -/
theorem sheet_sign_transition (p q r : Cover)
    (hp : r ∈ (signedChart e g p).source) (hq : r ∈ (signedChart e g q).source) :
    q.2.val=(transitionSign e g p.proj q.proj r.proj).val*p.2.val := by
  have hpr := (mem_signedChart_source e g p r).mp hp
  have hqr := (mem_signedChart_source e g q r).mp hq
  have h := (core e g).coordChange_comp r.proj p.proj q.proj r.proj
    ⟨⟨metricChart_self_mem e g r.proj,hpr.1⟩,hqr.1⟩ r.2
  change signMul (transitionSign e g p.proj q.proj r.proj)
    ((((core e g).localTriv p.proj) r).2)=(((core e g).localTriv q.proj) r).2 at h
  rw [hpr.2,hqr.2] at h
  exact congrArg Subtype.val h.symm

/-- Smoothness of actual signed transitions follows from the original smooth
boundary transitions and the constructed source-membership adapter. -/
theorem contDiffOn_transition (p q : Cover) :
    ContDiffOn ℝ ∞ ((signedChart e g p).symm.trans (signedChart e g q))
      ((signedChart e g p).symm.trans (signedChart e g q)).source := by
  have hL : ContDiff ℝ ∞ (fun t : ℝ ↦ p.2.val*t) := contDiff_const.mul contDiff_id
  have h := (contDiffOn_metricChart_transition e g p.proj q.proj).comp hL.contDiffOn
    (fun s hs ↦ reading_mem_transition_source e g p q hs)
  apply (contDiffOn_const.mul h).congr
  intro s hs
  exact transition_apply e g p q hs

/-- The actual sheet sign cancels both reflections: every signed transition
has derivative POSITIVE ONE on its actual source. -/
theorem hasDerivAt_transition (p q : Cover) {s : ℝ}
    (hs : s ∈ ((signedChart e g p).symm.trans (signedChart e g q)).source) :
    HasDerivAt ((signedChart e g p).symm.trans (signedChart e g q)) 1 s := by
  let T := (metricChart e g p.proj).symm.trans (metricChart e g q.proj)
  let U := (signedChart e g p).symm.trans (signedChart e g q)
  let r := (signedChart e g p).symm s
  have hrp : r ∈ (signedChart e g p).source := (signedChart e g p).map_target hs.1
  have hrq : r ∈ (signedChart e g q).source := hs.2
  have hpr := (mem_signedChart_source e g p r).mp hrp
  have hqr := (mem_signedChart_source e g q r).mp hrq
  have hsign := sheet_sign_transition e g p q r hrp hrq
  have hσ : (transitionSign e g p.proj q.proj r.proj).val=deriv T (p.2.val*s) := by
    rw [transitionSign_coe_deriv e g p.proj q.proj r.proj ⟨hpr.1,hqr.1⟩,
      signedChart_symm_reading e g p hs.1]
  have hT := ((contDiffOn_metricChart_transition e g p.proj q.proj)
    (p.2.val*s) (reading_mem_transition_source e g p q hs)).contDiffAt
      (T.open_source.mem_nhds (reading_mem_transition_source e g p q hs))
  have hL : HasDerivAt (fun t : ℝ ↦ p.2.val*t) p.2.val s := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul p.2.val
  have hD := ((hT.differentiableAt (by simp)).hasDerivAt.comp s hL).const_mul q.2.val
  have hvalue : q.2.val*(deriv T (p.2.val*s)*p.2.val)=1 := by
    rw [←hσ,hsign]
    rcases p.2.property with hp | hp <;>
      rcases (transitionSign e g p.proj q.proj r.proj).property with ht | ht <;> simp [hp,ht]
  rw [hvalue] at hD
  have he : (U : ℝ → ℝ) =ᶠ[𝓝 s] (fun t : ℝ ↦ q.2.val*T (p.2.val*t)) := by
    filter_upwards [U.open_source.mem_nhds hs] with t ht
    exact transition_apply e g p q ht
  exact hD.congr_of_eventuallyEq he

theorem deriv_transition (p q : Cover) {s : ℝ}
    (hs : s ∈ ((signedChart e g p).symm.trans (signedChart e g q)).source) :
    deriv ((signedChart e g p).symm.trans (signedChart e g q)) s=1 :=
  (hasDerivAt_transition e g p q hs).deriv

/-- A constructed covering atlas of signed coordinates on the ACTUAL cover. -/
@[instance_reducible]
def chartedSpace : ChartedSpace ℝ Cover where
  atlas := range (signedChart e g)
  chartAt := signedChart e g
  mem_chart_source := signedChart_self_mem e g
  chart_mem_atlas p := ⟨p,rfl⟩

theorem smooth_cover :
    let : ChartedSpace ℝ Cover := chartedSpace e g
    IsManifold 𝓘(ℝ,ℝ) ∞ Cover := by
  let : ChartedSpace ℝ Cover := chartedSpace e g
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  simpa using contDiffOn_transition e g p q

/-- The actual projected inverse signed coordinate, valued in the original surface. -/
def physicalCurve (p : Cover) : ℝ → X := fun t ↦ ((signedChart e g p).symm t).proj.val

theorem signed_reading_mem_target (p : Cover) {t : ℝ}
    (ht : t ∈ (signedChart e g p).target) :
    p.2.val*t ∈ (metricChart e g p.proj).target := by
  have hq := (mem_signedChart_source e g p _).mp ((signedChart e g p).map_target ht)
  have h := (metricChart e g p.proj).map_source hq.1
  rwa [signedChart_symm_reading e g p ht] at h

/-- The projected curve is smooth on its actual signed-coordinate domain. -/
theorem contMDiffOn_physicalCurve (p : Cover) :
    ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (physicalCurve e g p) (signedChart e g p).target := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  have hB := (Classical.choose_spec (exists_physical_arclength_chart e g p.proj)).2.2.2.2.1
  have hL : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ ↦ p.2.val*t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  apply (hB.comp hL.contMDiffOn (fun t ht ↦ signed_reading_mem_target e g p ht)).congr
  intro t ht
  exact congrArg Subtype.val (signedChart_symm_proj e g p ht)

/-- Coordinate speed one projects to speed one in the ORIGINAL metric,
including both signs; no replacement metric is introduced. -/
theorem unit_speed_physicalCurve (p : Cover) {s : ℝ}
    (hs : s ∈ (signedChart e g p).target) :
    g.inner (physicalCurve e g p s)
      (mfderiv 𝓘(ℝ,ℝ) I (physicalCurve e g p) s 1)
      (mfderiv 𝓘(ℝ,ℝ) I (physicalCurve e g p) s 1)=1 := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  let B := metricChart e g p.proj
  let γB : ℝ → X := Subtype.val ∘ B.symm
  let L : ℝ → ℝ := fun t ↦ p.2.val*t
  have hsB : L s ∈ B.target := signed_reading_mem_target e g p hs
  have hB := (Classical.choose_spec (exists_physical_arclength_chart e g p.proj)).2.2.2.2.1
  have hγB : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ γB (L s) :=
    hB.contMDiffAt (B.open_target.mem_nhds hsB)
  have hL : HasDerivAt L p.2.val s := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id s).const_mul p.2.val
  have he : γB ∘ L =ᶠ[𝓝 s] physicalCurve e g p := by
    filter_upwards [(signedChart e g p).open_target.mem_nhds hs] with t ht
    exact (congrArg Subtype.val (signedChart_symm_proj e g p ht)).symm
  have hL1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) L s 1=p.2.val := by
    rw [mfderiv_eq_fderiv]
    exact hL.deriv
  have hchain : mfderiv 𝓘(ℝ,ℝ) I (physicalCurve e g p) s 1 =
      p.2.val • mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1 := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) I (γB ∘ L) s 1 := by rw [he.mfderiv_eq]; rfl
      _ = mfderiv 𝓘(ℝ,ℝ) I γB (L s) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) L s 1) :=
        DFunLike.congr_fun (mfderiv_comp s (hγB.mdifferentiableAt (by simp))
          hL.differentiableAt.mdifferentiableAt) 1
      _ = mfderiv 𝓘(ℝ,ℝ) I γB (L s) (p.2.val • (1 : ℝ)) := by
        rw [hL1]; simp only [smul_eq_mul,mul_one]
      _ = _ := map_smul _ _ _
  have hu := unit_speed_metricChart e g p.proj hsB
  change g.inner (γB (L s)) (mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1)
    (mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1)=1 at hu
  rw [hchain,←he.eq_of_nhds]
  simp only [Function.comp_apply]
  have hb := congrArg (fun A ↦ A (p.2.val • mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1))
    ((g.inner (γB (L s))).map_smul p.2.val (mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1))
  rw [hb]
  change p.2.val * g.inner (γB (L s)) (mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1)
    (p.2.val • mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1)=1
  rw [(g.inner (γB (L s)) (mfderiv 𝓘(ℝ,ℝ) I γB (L s) 1)).map_smul]
  simp only [smul_eq_mul,hu,mul_one]
  rcases p.2.property with hp | hp <;> simp [hp]

end SteklovLean.RiemannianDirectionCoverAtlas

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signedChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signedChart_apply

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.mem_signedChart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.mem_signedChart_source

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signedChart_self_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signedChart_self_mem

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signedChart_self_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signedChart_self_zero

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signedChart_symm_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signedChart_symm_reading

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signedChart_symm_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signedChart_symm_proj

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.reading_mem_transition_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.reading_mem_transition_source

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.transition_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.transition_apply

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.sheet_sign_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.sheet_sign_transition

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.contDiffOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.contDiffOn_transition

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.hasDerivAt_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.hasDerivAt_transition

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.deriv_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.deriv_transition

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.smooth_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.smooth_cover

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.signed_reading_mem_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.signed_reading_mem_target

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.contMDiffOn_physicalCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.contMDiffOn_physicalCurve

/-- info: 'SteklovLean.RiemannianDirectionCoverAtlas.unit_speed_physicalCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionCoverAtlas.unit_speed_physicalCurve
