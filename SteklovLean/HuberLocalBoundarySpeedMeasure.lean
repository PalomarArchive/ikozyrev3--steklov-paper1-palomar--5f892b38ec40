module

public import SteklovLean.HuberLocalBoundaryCoordinate
public import SteklovLean.HuberVariableSpeedBoundaryMeasure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Manifold Bundle Module MeasureTheory
open scoped ContDiff Topology ENNReal
namespace SteklovLean.HuberLocalBoundarySpeedMeasure
open HuberLocalBoundaryCoordinate FullChartAffineWeakJet FullChartBoundaryParameter
open RiemannianBoundaryAtlas HuberVariableSpeedBoundaryMeasure
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => ContinuousLinearEquiv.refl ℝ V
local notation "K" => modelWithCornersEuclideanHalfSpace 2
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (modelWithCornersEuclideanHalfSpace 2) e₀

/-- The literal axis in the existing physical boundary parameter. -/
theorem axis_id : halfSpaceBasis e₀ (1 : Fin 2)=EuclideanSpace.single 1 1 := by
  simpa using halfSpaceBasis_image e₀ (1 : Fin 2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold I ∞ Y]

/-- Actual physicalPoint/parameterDomain witnesses, derived from the true
local coordinate and explicit whole-model identity adapter. -/
theorem exists_physical_coordinate (β : ℝ → Y) (t : ℝ)
    (Hβ : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ β t)
    (Hreg : mfderiv 𝓘(ℝ,ℝ) I β t 1≠0)
    (Hnormal : (fun s ↦ (extChartAt I (β t) (β s)) 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)))
    (P : ℝ → Prop) (HP : ∀ᶠ s in 𝓝 t,P s) :
    ∃ (c : (I).boundary Y) (Q : OpenPartialHomeomorph ℝ ℝ),
      c.val=β t ∧ t∈Q.source ∧ Q t=0 ∧
      Q.target⊆parameterDomain e₀ (centre e₀ c) c.val ∧
      ∀ s∈Q.source,P s ∧ DifferentiableAt ℝ Q s ∧
        physicalPoint e₀ (centre e₀ c) c.val (Q s)=β s := by
  have HE : I=K := model_trans_refl K
  haveI : IsManifold K ∞ Y := HE ▸ (inferInstance : IsManifold I ∞ Y)
  have hβ : ContMDiffAt 𝓘(ℝ,ℝ) K ∞ β t := by simpa only [HE] using Hβ
  have hreg : mfderiv 𝓘(ℝ,ℝ) K β t 1≠0 := by
    change @Ne V _ 0 at Hreg ⊢
    rw [HE] at Hreg
    exact Hreg
  have hnormal : (fun s ↦ (extChartAt K (β t) (β s)) 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)) := by
    simpa only [HE] using Hnormal
  have Hb : β t∈(I).boundary Y := by
    rw [HE]
    change (K).IsBoundaryPoint (β t)
    rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
    exact (hnormal.self_of_nhds).symm
  let c : (I).boundary Y := ⟨β t,Hb⟩
  obtain ⟨Q,HQ,Ht,HQt,Hlocal,Htarget⟩ := exists_curve_chart_coordinate β t hβ hreg hnormal P HP
  have Hcentre : centre e₀ c=extChartAt K (β t) (β t) := by
    change extChartAt I (β t) (β t)=_
    rw [HE]
  have Hline (r : ℝ) : linePoint e₀ (centre e₀ c) r=
      extChartAt K (β t) (β t)+r • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [linePoint,Hcentre,axis_id]
  refine ⟨c,Q,rfl,Ht,HQt,?_,?_⟩
  · intro r hr
    change linePoint e₀ (centre e₀ c) r∈(extChartAt I (β t)).target
    rw [Hline,HE]
    exact Htarget r hr
  · intro s hs
    obtain ⟨hps,hds,hrs⟩ := Hlocal s hs
    refine ⟨hps,hds,?_⟩
    change (extChartAt I (β t)).symm (linePoint e₀ (centre e₀ c) (Q s))=β s
    rw [HE,Hline]
    exact hrs
/-- True arbitrary speed of the actual curve for the SAME given metric. -/
def curveSpeed (g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type _))
    (β : ℝ → Y) (s : ℝ) : ℝ :=
  Real.sqrt (g.inner (β s) (mfderiv 𝓘(ℝ,ℝ) I β s 1) (mfderiv 𝓘(ℝ,ℝ) I β s 1))

/-- A genuine curve reading on OPEN source yields a real germ at EVERY
source point, hence actual metric speeds agree there. -/
theorem physicalSpeed_eq_curveSpeed
    (g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type _))
    (c : (I).boundary Y) (Q : OpenPartialHomeomorph ℝ ℝ) (β : ℝ → Y)
    (Hread : ∀ s∈Q.source,physicalPoint e₀ (centre e₀ c) c.val (Q s)=β s)
    (s : ℝ) (hs : s∈Q.source) :
    physicalSpeed e₀ g c Q s=curveSpeed g β s := by
  have HG : (physicalPoint e₀ (centre e₀ c) c.val ∘ Q)=ᶠ[𝓝 s] β := by
    filter_upwards [Q.open_source.mem_nhds hs] with r hr
    exact Hread r hr
  have HD : mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e₀ (centre e₀ c) c.val ∘ Q) s=
      mfderiv 𝓘(ℝ,ℝ) I β s := HG.mfderiv_eq
  have HB : physicalPoint e₀ (centre e₀ c) c.val (Q s)=β s := Hread s hs
  dsimp only [physicalSpeed,curveSpeed]
  rw [HB,HD]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]

/-- Actual local change of variables for TRUE curve-speed measure and the
EXISTING intrinsic chart lengthMeasure, derived without any coordinate,
physical curve reading, Jacobian or measure-identity certificate input. -/
theorem exists_local_speed_measure
    (g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type _))
    (β : ℝ → Y) (t : ℝ) (Hβ : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ β t)
    (Hreg : mfderiv 𝓘(ℝ,ℝ) I β t 1≠0)
    (Hnormal : (fun s ↦ (extChartAt I (β t) (β s)) 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)))
    (P : ℝ → Prop) (HP : ∀ᶠ s in 𝓝 t,P s) :
    ∃ (c : (I).boundary Y) (Q : OpenPartialHomeomorph ℝ ℝ),
      c.val=β t ∧ t∈Q.source ∧ Q t=0 ∧
      Q.target⊆parameterDomain e₀ (centre e₀ c) c.val ∧
      (∀ s∈Q.source,P s ∧ DifferentiableAt ℝ Q s ∧
        physicalPoint e₀ (centre e₀ c) c.val (Q s)=β s) ∧
      Measure.map Q ((volume.restrict Q.source).withDensity
        (fun s ↦ ENNReal.ofReal (curveSpeed g β s))) =
        RiemannianBoundaryLengthMeasure.lengthMeasure e₀ (centre e₀ c) c.val
          (SmoothMetricEnergyMeasure.metricOne e₀ g) Q.target := by
  obtain ⟨c,Q,Hc,Ht,HQt,Hdomain,Hlocal⟩ := exists_physical_coordinate β t Hβ Hreg Hnormal P HP
  refine ⟨c,Q,Hc,Ht,HQt,Hdomain,Hlocal,?_⟩
  have Hmap := map_speed_eq_lengthMeasure e₀ g c Q Hdomain (fun s hs ↦ (Hlocal s hs).2.1)
  have Hae : (fun s ↦ ENNReal.ofReal (physicalSpeed e₀ g c Q s))
      =ᵐ[volume.restrict Q.source] (fun s ↦ ENNReal.ofReal (curveSpeed g β s)) := by
    filter_upwards [ae_restrict_mem Q.open_source.measurableSet] with s hs
    rw [physicalSpeed_eq_curveSpeed g c Q β (fun r hr ↦ (Hlocal r hr).2.2) s hs]
  rw [withDensity_congr_ae Hae] at Hmap
  exact Hmap
/-- The actual Y-valued curve pushes its TRUE speed-weighted parameter
measure to the EXISTING physical chart length measure. This local statement
requires no compactness of the boundary of the open manifold. -/
theorem exists_local_physical_speed_measure
    (g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type _))
    (β : ℝ → Y) (t : ℝ) (Hβ : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ β t)
    (Hreg : mfderiv 𝓘(ℝ,ℝ) I β t 1≠0)
    (Hnormal : (fun s ↦ (extChartAt I (β t) (β s)) 0)=ᶠ[𝓝 t] (fun _ ↦ (0:ℝ)))
    (P : ℝ → Prop) (HP : ∀ᶠ s in 𝓝 t,P s) :
    ∃ (c : (I).boundary Y) (Q : OpenPartialHomeomorph ℝ ℝ),
      c.val=β t ∧ t∈Q.source ∧ Q t=0 ∧
      Q.target⊆parameterDomain e₀ (centre e₀ c) c.val ∧
      (∀ s∈Q.source,P s ∧ DifferentiableAt ℝ Q s ∧
        physicalPoint e₀ (centre e₀ c) c.val (Q s)=β s) ∧
      Measure.map β ((volume.restrict Q.source).withDensity
        (fun s ↦ ENNReal.ofReal (curveSpeed g β s))) =
        Measure.map (physicalPoint e₀ (centre e₀ c) c.val)
          (RiemannianBoundaryLengthMeasure.lengthMeasure e₀ (centre e₀ c) c.val
            (SmoothMetricEnergyMeasure.metricOne e₀ g) Q.target) := by
  obtain ⟨c,Q,Hc,Ht,HQt,Hdomain,Hlocal,Hmap⟩ := exists_local_speed_measure g β t Hβ Hreg Hnormal P HP
  let A := physicalPoint e₀ (centre e₀ c) c.val
  let ν := (volume.restrict Q.source).withDensity (fun s ↦ ENNReal.ofReal (curveSpeed g β s))
  have Hac : ν≪volume.restrict Q.source := withDensity_absolutelyContinuous _ _
  have HQm : AEMeasurable Q ν :=
    (Q.continuousOn.aemeasurable Q.open_source.measurableSet).mono_ac Hac
  have HAm : AEMeasurable A (Measure.map Q ν) := by
    rw [Hmap]
    exact (show ContinuousOn A Q.target from fun r hr ↦
      (FullChartBoundaryTransition.contMDiffAt_physicalPoint_smooth e₀ (centre e₀ c) c.val (centre_mem_frontier e₀ c)
        (Hdomain hr)).continuousAt.continuousWithinAt).aemeasurable Q.open_target.measurableSet
          |>.mono_ac (withDensity_absolutelyContinuous _ _)
  have Hread0 : β=ᵐ[volume.restrict Q.source] (A ∘ Q) := by
    filter_upwards [ae_restrict_mem Q.open_source.measurableSet] with s hs
    exact (Hlocal s hs).2.2.symm
  have Hread : β=ᵐ[ν] (A ∘ Q) := Hac.ae_eq Hread0
  refine ⟨c,Q,Hc,Ht,HQt,Hdomain,Hlocal,?_⟩
  calc
    Measure.map β ν=Measure.map (A ∘ Q) ν := Measure.map_congr Hread
    _=Measure.map A (Measure.map Q ν) := (HAm.map_map_of_aemeasurable HQm).symm
    _=_ := by rw [Hmap]
end SteklovLean.HuberLocalBoundarySpeedMeasure
