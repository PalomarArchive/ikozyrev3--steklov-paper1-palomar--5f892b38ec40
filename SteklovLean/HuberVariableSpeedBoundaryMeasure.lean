module

public import SteklovLean.RiemannianArclengthMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Topology ENNReal
namespace SteklovLean.HuberVariableSpeedBoundaryMeasure
open RiemannianArclengthMeasure RiemannianBoundaryAtlas RiemannianBoundaryLength RiemannianSmoothBoundaryDensity
open RiemannianBoundaryLengthMeasure FullChartBoundaryParameter FullChartBoundaryTransition SmoothMetricEnergyMeasure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) : X → Type _))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- TRUE metric speed of the actual physical boundary parameter. -/
def physicalSpeed (c : (I).boundary X) (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  let P := physicalPoint e (centre e c) (c : X)
  Real.sqrt (g.inner (P (K s)) (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)
    (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1))

/-- Arbitrary physical speed is ORIGINAL metric density times the
ABSOLUTE true parameter derivative, covering both orientations. -/
theorem physicalSpeed_eq (c : (I).boundary X) {K : ℝ → ℝ} {s : ℝ}
    (hK : DifferentiableAt ℝ K s)
    (hD : K s∈parameterDomain e (centre e c) (c : X)) :
    physicalSpeed e g c K s =
      density e (metricOne e g) (centre e c) (c : X) (K s)*|deriv K s| := by
  dsimp only [physicalSpeed]
  rw [physical_speed_sq e g c hK.hasDerivAt hD,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_pos (density_pos e (metricOne e g) (centre e c) (c : X) hD)]

/-- The actual SPEED-weighted parameter measure maps to the EXISTING
intrinsic chart length measure. There is no unit-speed or supplied measure
identity premise. -/
theorem map_speed_eq_lengthMeasure (c : (I).boundary X)
    (K : OpenPartialHomeomorph ℝ ℝ)
    (hD : K.target⊆parameterDomain e (centre e c) (c : X))
    (hK : ∀ s∈K.source,DifferentiableAt ℝ K s) :
    Measure.map K ((volume.restrict K.source).withDensity
      (fun s ↦ ENNReal.ofReal (physicalSpeed e g c K s))) =
      lengthMeasure e (centre e c) (c : X) (metricOne e g) K.target := by
  let ρ := density e (metricOne e g) (centre e c) (c : X)
  have hρ : ContinuousOn ρ K.target := fun t ht ↦
    (contDiffAt_density e (metricOne e g) (centre e c) (c : X)
      (centre_mem_frontier e c) (hD ht)).continuousAt.continuousWithinAt
  have hprod : AEMeasurable (fun s ↦ ρ (K s)*|deriv K s|) (volume.restrict K.source) :=
    (hρ.comp K.continuousOn (fun _ hs ↦ K.map_source hs)).aemeasurable K.open_source.measurableSet
      |>.mul ((continuous_abs.measurable.comp (measurable_deriv K)).aemeasurable)
  have hspeed : AEMeasurable (fun s ↦ ENNReal.ofReal (physicalSpeed e g c K s))
      (volume.restrict K.source) := by
    have heq : (fun s ↦ ρ (K s)*|deriv K s|) =ᵐ[volume.restrict K.source]
        physicalSpeed e g c K := by
      filter_upwards [ae_restrict_mem K.open_source.measurableSet] with s hs
      exact (physicalSpeed_eq e g c (hK s hs) (hD (K.map_source hs))).symm
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hprod.congr heq)
  have hKm : AEMeasurable K (volume.restrict K.source) :=
    K.continuousOn.aemeasurable K.open_source.measurableSet
  have hKm' : AEMeasurable K ((volume.restrict K.source).withDensity
      (fun s ↦ ENNReal.ofReal (physicalSpeed e g c K s))) :=
    hKm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hρm : AEMeasurable (fun t ↦ ENNReal.ofReal (ρ t)) (volume.restrict K.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable K.open_target.measurableSet
  apply Measure.ext_of_lintegral
  intro f hf
  have hcomp : AEMeasurable (fun s ↦ f (K s)) (volume.restrict K.source) :=
    hf.aemeasurable.comp_aemeasurable hKm
  rw [lintegral_map' hf.aemeasurable hKm',lintegral_withDensity_eq_lintegral_mul₀ hspeed hcomp,
    lengthMeasure,lintegral_withDensity_eq_lintegral_mul₀ hρm hf.aemeasurable]
  rw [←K.image_source_eq_target,
    lintegral_image_eq_lintegral_abs_deriv_mul K.open_source.measurableSet
      (fun s hs ↦ (hK s hs).hasDerivAt.hasDerivWithinAt) K.injOn]
  apply setLIntegral_congr_fun K.open_source.measurableSet
  intro s hs
  change ENNReal.ofReal (physicalSpeed e g c K s)*f (K s) =
    ENNReal.ofReal |deriv K s| * (ENNReal.ofReal (ρ (K s))*f (K s))
  rw [physicalSpeed_eq e g c (hK s hs) (hD (K.map_source hs)),
    ENNReal.ofReal_mul (density_pos e (metricOne e g) (centre e c) (c : X) (hD (K.map_source hs))).le]
  change _ = ENNReal.ofReal |deriv K s| *(ENNReal.ofReal (ρ (K s))*f (K s))
  ring
/-- Genuine arbitrary-speed boundary parameters carry their TRUE weighted
speed measure to the restriction of the EXISTING canonical physical
boundary measure on their ACTUAL image. -/
theorem map_physicalSpeed_eq_boundaryMeasure
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (c : (I).boundary X)
    (K : OpenPartialHomeomorph ℝ ℝ)
    (hD : K.target⊆parameterDomain e (centre e c) (c : X))
    (hK : ∀ s∈K.source,DifferentiableAt ℝ K s) :
    Measure.map (physicalPoint e (centre e c) (c : X) ∘ K)
      ((volume.restrict K.source).withDensity (fun s ↦ ENNReal.ofReal (physicalSpeed e g c K s))) =
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalPoint e (centre e c) (c : X) '' K.target) := by
  let P := physicalPoint e (centre e c) (c : X)
  let ν := (volume.restrict K.source).withDensity (fun s ↦ ENNReal.ofReal (physicalSpeed e g c K s))
  have hmap := map_speed_eq_lengthMeasure e g c K hD hK
  have hKm : AEMeasurable K ν :=
    (K.continuousOn.aemeasurable K.open_source.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hPm : AEMeasurable P (Measure.map K ν) := by
    rw [show Measure.map K ν=lengthMeasure e (centre e c) (c : X) (metricOne e g) K.target from hmap]
    exact (show ContinuousOn P K.target from fun t ht ↦
      (contMDiffAt_physicalPoint_smooth e (centre e c) (c : X) (centre_mem_frontier e c)
        (hD ht)).continuousAt.continuousWithinAt).aemeasurable K.open_target.measurableSet
        |>.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _ = Measure.map P (Measure.map K ν) := (hPm.map_map_of_aemeasurable hKm).symm
    _ = Measure.map P (lengthMeasure e (centre e c) (c : X) (metricOne e g) K.target) := by rw [hmap]
    _ = _ := map_physical_lengthMeasure_eq_restrict e g C hb c K.open_target hD
end SteklovLean.HuberVariableSpeedBoundaryMeasure
