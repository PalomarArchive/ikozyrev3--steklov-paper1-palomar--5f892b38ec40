module

public import SteklovLean.RiemannianDirectionField
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.GroupTheory.Archimedean
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

/-! # Actual direction trajectories, open orbits and periodicity

Global trajectories come from the constructed smooth field. Local uniqueness
identifies them with the actual signed inverse coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianDirectionFlow
open RiemannianBoundaryArclength RiemannianBoundaryUnitCover RiemannianDirectionCoverAtlas RiemannianDirectionField
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "Cover" => FiberBundleCore.TotalSpace (core e g)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every actual global trajectory is the inverse signed coordinate near each
of its points, with the actual time translation. -/
theorem eventuallyEq_inverseChart {γ : ℝ → Cover} (t : ℝ) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) →
      γ =ᶠ[𝓝 t] (fun u ↦ (signedChart e g (γ t)).symm (u-t)) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ
  let ψ := signedChart e g (γ t)
  have hp0 : ψ (γ t)=0 := signedChart_self_zero e g (γ t)
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0]; exact ψ.map_source (signedChart_self_mem e g (γ t))
  have hlocal := (isMIntegralCurveOn_inverseChart e g (γ t)).comp_add (-t)
  have hdom : {u : ℝ | u+(-t) ∈ ψ.target} ∈ 𝓝 t := by
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    simpa only [Pi.add_apply,id_eq,add_neg_cancel] using ψ.open_target.mem_nhds h0
  have heq : γ t=(ψ.symm ∘ (fun u : ℝ ↦ u+(-t))) t := by
    simp only [Function.comp_apply,add_neg_cancel]
    rw [←hp0,ψ.left_inv (signedChart_self_mem e g (γ t))]
  exact isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    (((contMDiff_directionField e g).of_le (by simp)).contMDiffAt)
    (hγ.isMIntegralCurveAt t) (hlocal.isMIntegralCurveAt hdom) heq

/-- The actual global trajectory is an open map, by its actual local inverse charts. -/
theorem isOpenMap_integralCurve {γ : ℝ → Cover} :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) → IsOpenMap γ := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ
  apply IsOpenMap.of_nhds_le
  intro t
  let ψ := signedChart e g (γ t)
  let A := (Homeomorph.subRight t).toOpenPartialHomeomorph.trans ψ.symm
  have hp0 : ψ (γ t)=0 := signedChart_self_zero e g (γ t)
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0]; exact ψ.map_source (signedChart_self_mem e g (γ t))
  have ht : t ∈ A.source := by exact ⟨mem_univ _,by simpa using h0⟩
  have hAt : A t=γ t := by
    change ψ.symm (t-t)=γ t
    rw [sub_self,←hp0,ψ.left_inv (signedChart_self_mem e g (γ t))]
  have he : γ =ᶠ[𝓝 t] A := eventuallyEq_inverseChart e g t hγ
  rw [Filter.map_congr he,←hAt]
  exact (A.map_nhds_eq ht).ge

/-- The actual physical projection of a cover-valued curve into the ORIGINAL surface. -/
def projectedCurve (γ : ℝ → Cover) : ℝ → X := fun t ↦ (γ t).proj.val

theorem eventuallyEq_physicalCurve {γ : ℝ → Cover} (t : ℝ) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) →
      projectedCurve e g γ =ᶠ[𝓝 t] (fun u ↦ physicalCurve e g (γ t) (u-t)) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ
  exact (eventuallyEq_inverseChart e g t hγ).fun_comp (fun q : Cover ↦ q.proj.val)

/-- Every actual global trajectory projects to an infinity-smooth ORIGINAL-surface curve. -/
theorem contMDiff_projectedCurve {γ : ℝ → Cover} :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) → ContMDiff 𝓘(ℝ,ℝ) I ∞ (projectedCurve e g γ) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ t
  let ψ := signedChart e g (γ t)
  have hp0 : ψ (γ t)=0 := signedChart_self_zero e g (γ t)
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0]; exact ψ.map_source (signedChart_self_mem e g (γ t))
  have hC := (contMDiffOn_physicalCurve e g (γ t)).contMDiffAt (ψ.open_target.mem_nhds h0)
  have hL : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun u : ℝ ↦ u-t) :=
    (contDiff_id.sub contDiff_const).contMDiff
  have hCt : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ (physicalCurve e g (γ t)) (t-t) := by
    simpa only [sub_self] using hC
  exact (hCt.comp t (f := fun u : ℝ ↦ u-t) hL.contMDiffAt).congr_of_eventuallyEq
    (eventuallyEq_physicalCurve e g t hγ)

/-- Global physical speed is one in the SAME original intrinsic metric, proved
from local uniqueness and the original-metric inverse-chart speed theorem. -/
theorem unit_speed_projectedCurve {γ : ℝ → Cover} (t : ℝ) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) →
      g.inner (projectedCurve e g γ t)
        (mfderiv 𝓘(ℝ,ℝ) I (projectedCurve e g γ) t 1)
        (mfderiv 𝓘(ℝ,ℝ) I (projectedCurve e g γ) t 1)=1 := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ
  let ψ := signedChart e g (γ t)
  let C := physicalCurve e g (γ t)
  let L : ℝ → ℝ := fun u ↦ u-t
  have hp0 : ψ (γ t)=0 := signedChart_self_zero e g (γ t)
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0]; exact ψ.map_source (signedChart_self_mem e g (γ t))
  have ht : L t ∈ ψ.target := by simpa only [L,sub_self] using h0
  have hC : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ C (L t) :=
    (contMDiffOn_physicalCurve e g (γ t)).contMDiffAt (ψ.open_target.mem_nhds ht)
  have hL : HasDerivAt L 1 t := by simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have he : C ∘ L =ᶠ[𝓝 t] projectedCurve e g γ := (eventuallyEq_physicalCurve e g t hγ).symm
  have hL1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) L t 1=(1 : ℝ) := by
    rw [mfderiv_eq_fderiv];exact hL.deriv
  have hchain : mfderiv 𝓘(ℝ,ℝ) I (projectedCurve e g γ) t 1 =
      mfderiv 𝓘(ℝ,ℝ) I C (L t) 1 := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) I (C ∘ L) t 1 := by rw [he.mfderiv_eq];rfl
      _ = mfderiv 𝓘(ℝ,ℝ) I C (L t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) L t 1) :=
        DFunLike.congr_fun (mfderiv_comp t (hC.mdifferentiableAt (by simp))
          hL.differentiableAt.mdifferentiableAt) 1
      _ = _ := by rw [hL1]
  rw [hchain,←he.eq_of_nhds]
  exact unit_speed_physicalCurve e g (γ t) ht

/-- A trajectory is chosen from the already CONSTRUCTED global existence theorem. -/
def trajectory (hb : IsCompact ((I).boundary X)) (p : Cover) : ℝ → Cover :=
  Classical.choose (exists_global_integralCurve e g hb p)

theorem trajectory_zero (hb : IsCompact ((I).boundary X)) (p : Cover) :
    trajectory e g hb p 0=p :=
  (Classical.choose_spec (exists_global_integralCurve e g hb p)).1

theorem integralCurve_trajectory (hb : IsCompact ((I).boundary X)) (p : Cover) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve (trajectory e g hb p) (directionField e g) :=
  (Classical.choose_spec (exists_global_integralCurve e g hb p)).2

/-- The global time-translation law follows from actual field uniqueness. -/
theorem trajectory_translate (hb : IsCompact ((I).boundary X)) (p : Cover) (s t : ℝ) :
    trajectory e g hb (trajectory e g hb p s) t=trajectory e g hb p (t+s) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let : T2Space Cover := RiemannianBoundaryUnitCover.t2Space_totalSpace e g
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_directionField e g).of_le (by simp))
    (integralCurve_trajectory e g hb (trajectory e g hb p s))
    ((integralCurve_trajectory e g hb p).comp_add s) (by simp [trajectory_zero])
  exact congrFun he t

/-- The actual orbit is literally the range of the constructed trajectory. -/
def orbit (hb : IsCompact ((I).boundary X)) (p : Cover) : Set Cover :=
  range (trajectory e g hb p)

theorem self_mem_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) : p ∈ orbit e g hb p :=
  ⟨0,trajectory_zero e g hb p⟩

theorem orbit_eq_of_mem (hb : IsCompact ((I).boundary X)) {p q : Cover}
    (hq : q ∈ orbit e g hb p) : orbit e g hb q=orbit e g hb p := by
  obtain ⟨s,rfl⟩ := hq
  ext r
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+s,(trajectory_translate e g hb p s t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-s,?_⟩
    rw [trajectory_translate,sub_add_cancel]

theorem isOpen_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    IsOpen (orbit e g hb p) :=
  (isOpenMap_integralCurve e g (integralCurve_trajectory e g hb p)).isOpen_range

theorem isClosed_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    IsClosed (orbit e g hb p) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  apply Filter.mem_of_superset ((isOpen_orbit e g hb q).mem_nhds (self_mem_orbit e g hb q))
  intro r hr hpr
  have he := (orbit_eq_of_mem e g hb hr).symm.trans (orbit_eq_of_mem e g hb hpr)
  exact hq (he ▸ self_mem_orbit e g hb q)

theorem isConnected_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    IsConnected (orbit e g hb p) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  exact isConnected_range (integralCurve_trajectory e g hb p).continuous

/-- Each ACTUAL connected cover component is exactly one global orbit. -/
theorem orbit_eq_connectedComponent (hb : IsCompact ((I).boundary X)) (p : Cover) :
    orbit e g hb p=connectedComponent p := by
  apply Subset.antisymm
  · exact (isConnected_orbit e g hb p).subset_connectedComponent (self_mem_orbit e g hb p)
  · exact (show IsClopen (orbit e g hb p) from
      ⟨isClosed_orbit e g hb p,isOpen_orbit e g hb p⟩).connectedComponent_subset
        (self_mem_orbit e g hb p)

theorem isCompact_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    IsCompact (orbit e g hb p) := by
  let : CompactSpace Cover := RiemannianBoundaryUnitCover.compactSpace_totalSpace e g hb
  exact (isClosed_orbit e g hb p).isCompact

/-- Compactness of the actual orbit excludes a globally injective real trajectory. -/
theorem not_injective_trajectory (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ¬Injective (trajectory e g hb p) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  intro hi
  have ho := isOpenMap_integralCurve e g (integralCurve_trajectory e g hb p)
  have hc := (integralCurve_trajectory e g hb p).continuous
  have he := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho).isEmbedding
  have hcompact : IsCompact (univ : Set ℝ) := he.isCompact_iff.mpr (by
    simpa only [image_univ,orbit] using isCompact_orbit e g hb p)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) ⟨hcompact⟩

/-- A positive period is DERIVED for every actual trajectory from original-boundary
compactness; periodicity is not supplied as geometric input. -/
theorem exists_positive_period (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ Periodic (trajectory e g hb p) T := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let : T2Space Cover := RiemannianBoundaryUnitCover.t2Space_totalSpace e g
  exact (xor_iff_iff_not.mp ((integralCurve_trajectory e g hb p).periodic_xor_injective
    ((contMDiff_directionField e g).of_le (by simp)))).mpr (not_injective_trajectory e g hb p)

/-- Local signed coordinates isolate period zero: no sufficiently small
positive real number is a period of an actual integral curve. -/
theorem exists_period_gap {γ : ℝ → Cover} :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, 0 < T → T < ε → ¬Periodic γ T := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ
  let ψ := signedChart e g (γ 0)
  have hp0 : ψ (γ 0)=0 := signedChart_self_zero e g (γ 0)
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0]; exact ψ.map_source (signedChart_self_mem e g (γ 0))
  have he : γ =ᶠ[𝓝 (0 : ℝ)] ψ.symm := by
    simpa only [sub_zero] using eventuallyEq_inverseChart e g 0 hγ
  have hnh : {t : ℝ | γ t=ψ.symm t} ∩ ψ.target ∈ 𝓝 (0 : ℝ) :=
    inter_mem he (ψ.open_target.mem_nhds h0)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hnh
  refine ⟨ε,hε,?_⟩
  intro T hT hTε hperiod
  have hball : T ∈ Metric.ball (0 : ℝ) ε := by
    rw [Real.ball_eq_Ioo]
    constructor <;> linarith
  have hEq := hsub hball
  have hper0 : γ T=γ 0 := by simpa only [zero_add] using hperiod 0
  have hread : ψ.symm T=ψ.symm 0 :=
    hEq.1.symm.trans (hper0.trans he.eq_of_nhds)
  have hT0 := ψ.symm.injOn hEq.2 h0 hread
  exact hT.ne' hT0

/-- The period subgroup of the ACTUAL constructed trajectory. -/
def periodSubgroup (hb : IsCompact ((I).boundary X)) (p : Cover) : AddSubgroup ℝ where
  carrier := {T | Periodic (trajectory e g hb p) T}
  zero_mem' t := by simp only [add_zero]
  add_mem' hT hS := hT.add_period hS
  neg_mem' hT := hT.neg

/-- Every actual orbit has a least positive real period; this conclusion is
constructed from compactness and the derived local period gap. -/
theorem exists_minimal_positive_period (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ Periodic (trajectory e g hb p) T ∧
      ∀ S : ℝ, 0 < S → Periodic (trajectory e g hb p) S → T ≤ S := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let H := periodSubgroup e g hb p
  obtain ⟨T,hT,hper⟩ := exists_positive_period e g hb p
  have hbot : H ≠ ⊥ := by
    intro heq
    have hmem : T ∈ H := hper
    rw [heq] at hmem
    exact hT.ne' (show T=0 from hmem)
  obtain ⟨ε,hε,hgap⟩ := exists_period_gap e g (integralCurve_trajectory e g hb p)
  have hd : Disjoint (H : Set ℝ) (Ioo (0 : ℝ) ε) := by
    apply disjoint_left.mpr
    intro S hS hI
    exact hgap S hI.1 hI.2 hS
  obtain ⟨L,hL⟩ := AddSubgroup.exists_isLeast_pos hbot hε hd
  exact ⟨L,hL.1.2,hL.1.1,fun S hS hperS ↦ hL.2 ⟨hperS,hS⟩⟩

/-- A periodic parametrization of the ACTUAL cover component, with no repeated
points in one half-open period. Descent to the original boundary and identification
of the period with its intrinsic measure length remain separate obligations. -/
theorem exists_periodic_component_parametrization
    (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ Periodic (trajectory e g hb p) T ∧
      InjOn (trajectory e g hb p) (Ico (0 : ℝ) T) ∧
      range (trajectory e g hb p)=connectedComponent p := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let : T2Space Cover := RiemannianBoundaryUnitCover.t2Space_totalSpace e g
  obtain ⟨T,hT,hper,hmin⟩ := exists_minimal_positive_period e g hb p
  refine ⟨T,hT,hper,?_,orbit_eq_connectedComponent e g hb p⟩
  intro s hs t ht heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · have hperiod := (integralCurve_trajectory e g hb p).periodic_of_eq
      ((contMDiff_directionField e g).of_le (by simp)) heq.symm
    have hle := hmin (t-s) (sub_pos.mpr hst) hperiod
    linarith [hs.1,ht.2]
  · have hperiod := (integralCurve_trajectory e g hb p).periodic_of_eq
      ((contMDiff_directionField e g).of_le (by simp)) heq
    have hle := hmin (s-t) (sub_pos.mpr hts) hperiod
    linarith [ht.1,hs.2]

end SteklovLean.RiemannianDirectionFlow

/-- info: 'SteklovLean.RiemannianDirectionFlow.eventuallyEq_inverseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.eventuallyEq_inverseChart

/-- info: 'SteklovLean.RiemannianDirectionFlow.isOpenMap_integralCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.isOpenMap_integralCurve

/-- info: 'SteklovLean.RiemannianDirectionFlow.eventuallyEq_physicalCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.eventuallyEq_physicalCurve

/-- info: 'SteklovLean.RiemannianDirectionFlow.contMDiff_projectedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.contMDiff_projectedCurve

/-- info: 'SteklovLean.RiemannianDirectionFlow.unit_speed_projectedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.unit_speed_projectedCurve

/-- info: 'SteklovLean.RiemannianDirectionFlow.trajectory_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.trajectory_zero

/-- info: 'SteklovLean.RiemannianDirectionFlow.integralCurve_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.integralCurve_trajectory

/-- info: 'SteklovLean.RiemannianDirectionFlow.trajectory_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.trajectory_translate

/-- info: 'SteklovLean.RiemannianDirectionFlow.self_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.self_mem_orbit

/-- info: 'SteklovLean.RiemannianDirectionFlow.orbit_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.orbit_eq_of_mem

/-- info: 'SteklovLean.RiemannianDirectionFlow.isOpen_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.isOpen_orbit

/-- info: 'SteklovLean.RiemannianDirectionFlow.isClosed_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.isClosed_orbit

/-- info: 'SteklovLean.RiemannianDirectionFlow.isConnected_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.isConnected_orbit

/-- info: 'SteklovLean.RiemannianDirectionFlow.orbit_eq_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.orbit_eq_connectedComponent

/-- info: 'SteklovLean.RiemannianDirectionFlow.isCompact_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.isCompact_orbit

/-- info: 'SteklovLean.RiemannianDirectionFlow.not_injective_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.not_injective_trajectory

/-- info: 'SteklovLean.RiemannianDirectionFlow.exists_positive_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.exists_positive_period

/-- info: 'SteklovLean.RiemannianDirectionFlow.exists_period_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.exists_period_gap

/-- info: 'SteklovLean.RiemannianDirectionFlow.exists_minimal_positive_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.exists_minimal_positive_period

/-- info: 'SteklovLean.RiemannianDirectionFlow.exists_periodic_component_parametrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionFlow.exists_periodic_component_parametrization
