module

public import SteklovLean.RiemannianBoundaryCircle
public import SteklovLean.RiemannianGlobalBoundaryMeasure
public import SteklovLean.ConformalBoundaryMeasure
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! # Exact original-metric arclength measure under physical unit-speed parameters -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Topology ENNReal
namespace SteklovLean.RiemannianArclengthMeasure
open RiemannianBoundaryAtlas RiemannianBoundaryLength RiemannianSmoothBoundaryDensity RiemannianBoundaryArclength RiemannianBoundaryLengthMeasure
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

/-- The physical speed of an arbitrary differentiable real parameter is its
actual coordinate derivative times the ORIGINAL intrinsic length density. -/
theorem physical_speed_sq (c : (I).boundary X) {K : ℝ → ℝ} {s k : ℝ}
    (hK : HasDerivAt K k s)
    (hD : K s ∈ parameterDomain e (centre e c) (c : X)) :
    let P := physicalPoint e (centre e c) (c : X)
    g.inner (P (K s)) (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)
      (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1) =
      (density e (metricOne e g) (centre e c) (c : X) (K s)*k)^2 := by
  dsimp only
  have hP := (contMDiffAt_physicalPoint_smooth e (centre e c) (c : X)
    (centre_mem_frontier e c) hD).mdifferentiableAt (by simp)
  have hK1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) K s 1=k := by
    rw [mfderiv_eq_fderiv]
    exact hK.deriv
  have hchain : mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1 =
      k • axis (halfSpaceBasis e) (c : X) 1 (physicalPoint e (centre e c) (c : X) (K s)) := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X)) (K s)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) K s 1) :=
        DFunLike.congr_fun (mfderiv_comp s hP hK.differentiableAt.mdifferentiableAt) 1
      _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X)) (K s)
          (k • (1 : ℝ)) := by rw [hK1];simp only [smul_eq_mul,mul_one]
      _ = _ := by
        rw [map_smul,FullChartBoundaryLength.mfderiv_physicalPoint_one e (centre e c) (c : X)
          (centre_mem_frontier e c) hD]
  have hsq : density e (metricOne e g) (centre e c) (c : X) (K s)^2 =
      metricCoeff e (metricOne e g) (c : X) 1 1
        (physicalPoint e (centre e c) (c : X) (K s)) :=
    Real.sq_sqrt (le_of_lt (metricCoeff_diag_pos e (metricOne e g) (c : X) _
      (physicalPoint_mem_source e (centre e c) (c : X) hD) 1))
  rw [hchain]
  simp only [map_smul,smul_apply,smul_eq_mul]
  change k*(k*metricCoeff e (metricOne e g) (c : X) 1 1 _)=_
  rw [←hsq]
  ring

/-- Unit physical speed gives the EXACT density/Jacobian cancellation,
including either orientation of the real parameter. -/
theorem density_abs_deriv_eq_one (c : (I).boundary X) {K : ℝ → ℝ} {s : ℝ}
    (hK : DifferentiableAt ℝ K s)
    (hD : K s ∈ parameterDomain e (centre e c) (c : X))
    (hunit : g.inner (physicalPoint e (centre e c) (c : X) (K s))
      (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)
      (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)=1) :
    density e (metricOne e g) (centre e c) (c : X) (K s)*|deriv K s|=1 := by
  have hs := (physical_speed_sq e g c hK.hasDerivAt hD).symm.trans hunit
  have hpos := density_pos e (metricOne e g) (centre e c) (c : X) hD
  have ha := abs_nonneg (deriv K s)
  have hsq : (density e (metricOne e g) (centre e c) (c : X) (K s)*|deriv K s|)^2=1 := by
    rw [mul_pow,sq_abs,←mul_pow]
    exact hs
  nlinarith [mul_nonneg hpos.le ha]

/-- A genuine injective parameter change of unit physical speed pushes line
volume to the SAME original metric length measure on its ACTUAL target. -/
theorem map_volume_eq_lengthMeasure (c : (I).boundary X)
    (K : OpenPartialHomeomorph ℝ ℝ)
    (hD : K.target ⊆ parameterDomain e (centre e c) (c : X))
    (hK : ∀ s ∈ K.source, DifferentiableAt ℝ K s)
    (hunit : ∀ s ∈ K.source,
      g.inner (physicalPoint e (centre e c) (c : X) (K s))
        (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)
        (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)=1) :
    Measure.map K (volume.restrict K.source)=
      lengthMeasure e (centre e c) (c : X) (metricOne e g) K.target := by
  have hKm : AEMeasurable K (volume.restrict K.source) :=
    K.continuousOn.aemeasurable K.open_source.measurableSet
  have hρ : AEMeasurable
      (fun t ↦ ENNReal.ofReal (density e (metricOne e g) (centre e c) (c : X) t))
      (volume.restrict K.target) :=
    (show ContinuousOn _ K.target from fun t ht ↦
      ENNReal.continuous_ofReal.continuousAt.comp
        (contDiffAt_density e (metricOne e g) (centre e c) (c : X)
          (centre_mem_frontier e c) (hD ht)).continuousAt
        |>.continuousWithinAt).aemeasurable K.open_target.measurableSet
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map' hf.aemeasurable hKm,lengthMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hρ hf.aemeasurable]
  rw [←K.image_source_eq_target,
    lintegral_image_eq_lintegral_abs_deriv_mul K.open_source.measurableSet
      (fun s hs ↦ (hK s hs).hasDerivAt.hasDerivWithinAt) K.injOn]
  apply setLIntegral_congr_fun K.open_source.measurableSet
  intro s hs
  have hweight := density_abs_deriv_eq_one e g c (hK s hs) (hD (K.map_source hs)) (hunit s hs)
  change f (K s)=ENNReal.ofReal |deriv K s| *
    (ENNReal.ofReal (density e (metricOne e g) (centre e c) (c : X) (K s))*f (K s))
  rw [←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),mul_comm |deriv K s|,hweight,
    ENNReal.ofReal_one,one_mul]

/-- The actually constructed inverse arclength coordinates satisfy the exact
parameter measure identity. Both the coordinate and the identity are outputs. -/
theorem exists_arclength_coordinate_measure (c : (I).boundary X) :
    ∃ A : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ A.source ∧ A.source ⊆ parameterDomain e (centre e c) (c : X) ∧
      A 0=0 ∧ ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      Measure.map A.symm (volume.restrict A.target)=
        lengthMeasure e (centre e c) (c : X) (metricOne e g) A.source := by
  obtain ⟨A,h0,hD,hcoe,hA0,hAf,hAi,hder,hinv,hcancel⟩ := exists_arclength_coordinate e g c
  refine ⟨A,h0,hD,hA0,hAf,hAi,?_⟩
  apply map_volume_eq_lengthMeasure e g c A.symm hD
  · intro s hs
    exact (hinv s hs).differentiableAt
  · intro s hs
    exact unit_speed_of_inverse_derivative e g c A hD hs (hinv s hs)

/-- Open parameter pieces have measurable images in the ORIGINAL surface,
proved using the genuine boundary chart and its measurable closed inclusion. -/
theorem measurableSet_physical_image (c : (I).boundary X) {S : Set ℝ}
    (hS : IsOpen S) (hD : S ⊆ parameterDomain e (centre e c) (c : X)) :
    MeasurableSet (physicalPoint e (centre e c) (c : X) '' S) := by
  have ho : IsOpen ((chart e c).symm '' S) :=
    (chart e c).isOpen_image_symm_of_subset_target hS hD
  have hm := (MeasurableEmbedding.subtype_coe
    ((I).isClosed_boundary (n := ∞) (by simp)).measurableSet).measurableSet_image.mpr ho.measurableSet
  have he : Subtype.val '' ((chart e c).symm '' S)=
      physicalPoint e (centre e c) (c : X) '' S := by
    rw [←image_comp]
    apply image_congr
    intro t ht
    exact inverse_coe e c (hD ht)
  rwa [he] at hm

/-- The canonical physical boundary measure restricted to an actual open
parameter piece is the pushforward of its SAME original metric density. -/
theorem map_physical_lengthMeasure_eq_restrict
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (c : (I).boundary X) {S : Set ℝ}
    (hS : IsOpen S) (hD : S ⊆ parameterDomain e (centre e c) (c : X)) :
    Measure.map (physicalPoint e (centre e c) (c : X))
      (lengthMeasure e (centre e c) (c : X) (metricOne e g) S)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalPoint e (centre e c) (c : X) '' S) := by
  let P := physicalPoint e (centre e c) (c : X)
  let U := P '' S
  let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb
  have hU : MeasurableSet U := measurableSet_physical_image e c hS hD
  have hSc : U ⊆ (chartAt (EuclideanHalfSpace 2) (c : X)).source := by
    rintro x ⟨t,ht,rfl⟩
    exact physicalPoint_mem_source e (centre e c) (c : X) (hD ht)
  have hSb : U ⊆ (I).boundary X := by
    rintro x ⟨t,ht,rfl⟩
    exact physicalPoint_isBoundaryPoint e (centre e c) (c : X) (centre_mem_frontier e c) (hD ht)
  have he : boundaryCoordinate e (centre e c) (c : X) '' U=S := by
    ext t
    constructor
    · rintro ⟨x,⟨s,hs,rfl⟩,rfl⟩
      simpa only [P,boundaryCoordinate_physicalPoint e (centre e c) (c : X) (hD hs)] using hs
    · intro ht
      exact ⟨P t,⟨t,ht,rfl⟩,boundaryCoordinate_physicalPoint e (centre e c) (c : X) (hD ht)⟩
  symm
  calc
    ν.restrict U = (ν.restrict (chartAt (EuclideanHalfSpace 2) (c : X)).source).restrict U :=
      (Measure.restrict_restrict_of_subset hSc).symm
    _ = (RiemannianPhysicalBoundaryMeasure.chartMeasure e (centre e c) (c : X)
        (metricOne e g)).restrict U := by
      rw [(RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C (metricOne e g) hb).2.2
        (c : X) (centre e c) (centre_mem_frontier e c)]
    _ = _ := by
      rw [RiemannianPhysicalBoundaryMeasure.restrict_piece e (centre e c) (c : X)
        (metricOne e g) (centre_mem_frontier e c) hU hSc hSb,he]

/-- Unit-speed parameter changes carry line volume to the restriction of the
EXISTING canonical boundary measure, on the SAME original physical image. -/
theorem map_physical_unit_parameter_eq_restrict
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (c : (I).boundary X)
    (K : OpenPartialHomeomorph ℝ ℝ)
    (hD : K.target ⊆ parameterDomain e (centre e c) (c : X))
    (hK : ∀ s ∈ K.source, DifferentiableAt ℝ K s)
    (hunit : ∀ s ∈ K.source,
      g.inner (physicalPoint e (centre e c) (c : X) (K s))
        (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)
        (mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ K) s 1)=1) :
    Measure.map (physicalPoint e (centre e c) (c : X) ∘ K) (volume.restrict K.source)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalPoint e (centre e c) (c : X) '' K.target) := by
  let P := physicalPoint e (centre e c) (c : X)
  have hmap := map_volume_eq_lengthMeasure e g c K hD hK hunit
  have hKm : AEMeasurable K (volume.restrict K.source) :=
    K.continuousOn.aemeasurable K.open_source.measurableSet
  have hPm : AEMeasurable P (Measure.map K (volume.restrict K.source)) := by
    rw [hmap]
    exact (show ContinuousOn P K.target from fun t ht ↦
      (contMDiffAt_physicalPoint_smooth e (centre e c) (c : X) (centre_mem_frontier e c)
        (hD ht)).continuousAt.continuousWithinAt).aemeasurable K.open_target.measurableSet
        |>.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _ = Measure.map P (Measure.map K (volume.restrict K.source)) :=
      (hPm.map_map_of_aemeasurable hKm).symm
    _ = Measure.map P (lengthMeasure e (centre e c) (c : X) (metricOne e g) K.target) := by rw [hmap]
    _ = _ := map_physical_lengthMeasure_eq_restrict e g C hb c K.open_target hD

/-- At every ORIGINAL boundary point, actual inverse arclength coordinates
push ordinary line volume to the SAME canonical physical boundary measure. -/
theorem exists_physical_arclength_measure_coordinate
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (c : (I).boundary X) :
    ∃ A : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ A.source ∧ A.source ⊆ parameterDomain e (centre e c) (c : X) ∧
      A 0=0 ∧ ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      Measure.map (physicalPoint e (centre e c) (c : X) ∘ A.symm) (volume.restrict A.target)=
        (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
          (physicalPoint e (centre e c) (c : X) '' A.source) := by
  obtain ⟨A,h0,hD,hcoe,hA0,hAf,hAi,hder,hinv,hcancel⟩ := exists_arclength_coordinate e g c
  refine ⟨A,h0,hD,hA0,hAf,hAi,?_⟩
  apply map_physical_unit_parameter_eq_restrict e g C hb c A.symm hD
  · intro s hs;exact (hinv s hs).differentiableAt
  · intro s hs;exact unit_speed_of_inverse_derivative e g c A hD hs (hinv s hs)

/-- The ACTUAL previously chosen metric chart, read in an ORIGINAL surface
boundary chart, is smooth on its entire genuine real overlap. -/
theorem contDiffOn_metric_original_transition (p c : (I).boundary X) :
    ContDiffOn ℝ ∞ ((metricChart e g p).symm.trans (chart e c))
      ((metricChart e g p).symm.trans (chart e c)).source := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  let : IsManifold 𝓘(ℝ,ℝ) ∞ ((I).boundary X) := RiemannianBoundarySmooth.smooth_boundary e
  have hB := (Classical.choose_spec (exists_physical_arclength_chart e g p)).2.2.2.1
  exact (contMDiffOn_chart.comp (hB.mono inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn

/-- Original physical reading of the actual metric-to-original transition. -/
theorem physical_metric_original_transition (p c : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g p).symm.trans (chart e c)).source) :
    physicalPoint e (centre e c) (c : X) (((metricChart e g p).symm.trans (chart e c)) s)=
      (((metricChart e g p).symm s : (I).boundary X) : X) :=
  physicalPoint_boundaryCoordinate e (centre e c) (c : X) (centre_mem_frontier e c)
    hs.2 ((metricChart e g p).symm s).property

/-- Unit speed of the EXISTING chosen metric-chart inverse transfers to its
actual original-coordinate reading, by equality on the actual open overlap. -/
theorem unit_speed_metric_original_transition (p c : (I).boundary X) {s : ℝ}
    (hs : s ∈ ((metricChart e g p).symm.trans (chart e c)).source) :
    let K := (metricChart e g p).symm.trans (chart e c)
    let P := physicalPoint e (centre e c) (c : X)
    g.inner (P (K s)) (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)
      (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)=1 := by
  dsimp only
  let K := (metricChart e g p).symm.trans (chart e c)
  let P := physicalPoint e (centre e c) (c : X)
  let γ : ℝ → X := Subtype.val ∘ (metricChart e g p).symm
  have he : P ∘ K =ᶠ[𝓝 s] γ := by
    filter_upwards [K.open_source.mem_nhds hs] with t ht
    exact physical_metric_original_transition e g p c ht
  have hu := unit_speed_metricChart e g p hs.1
  change g.inner (γ s) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) (mfderiv 𝓘(ℝ,ℝ) I γ s 1)=1 at hu
  change g.inner ((P ∘ K) s) (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)
    (mfderiv 𝓘(ℝ,ℝ) I (P ∘ K) s 1)=1
  rw [he.eq_of_nhds,he.mfderiv_eq]
  exact hu

/-- Every actual metric-chart inverse already used in the direction flow
preserves the canonical physical measure on each ORIGINAL-chart overlap. -/
theorem map_metricChart_original_overlap
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p c : (I).boundary X) :
    let K := (metricChart e g p).symm.trans (chart e c)
    Measure.map (Subtype.val ∘ (metricChart e g p).symm : ℝ → X) (volume.restrict K.source)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalPoint e (centre e c) (c : X) '' K.target) := by
  dsimp only
  let K := (metricChart e g p).symm.trans (chart e c)
  have hD : K.target ⊆ parameterDomain e (centre e c) (c : X) := inter_subset_left
  have hK : ∀ s ∈ K.source,DifferentiableAt ℝ K s := fun s hs ↦
    ((contDiffOn_metric_original_transition e g p c) s hs).contDiffAt
      (K.open_source.mem_nhds hs) |>.differentiableAt (by simp)
  have hm := map_physical_unit_parameter_eq_restrict e g C hb c K hD hK
    (fun _ hs ↦ unit_speed_metric_original_transition e g p c hs)
  rw [←hm]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem K.open_source.measurableSet] with s hs
  exact (physical_metric_original_transition e g p c hs).symm

/-- The physical image of the genuine overlap is exactly the physical
metric-chart source intersected with the original surface chart. -/
theorem physical_image_metric_original_target (p c : (I).boundary X) :
    let K := (metricChart e g p).symm.trans (chart e c)
    physicalPoint e (centre e c) (c : X) '' K.target =
      (Subtype.val '' (metricChart e g p).source) ∩
        (chartAt (EuclideanHalfSpace 2) (c : X)).source := by
  dsimp only
  let B := metricChart e g p
  let D := chart e c
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨D.symm t,ht.2,?_⟩,physicalPoint_mem_source e (centre e c) (c : X) ht.1⟩
    exact inverse_coe e c ht.1
  · rintro ⟨⟨q,hq,rfl⟩,hqc⟩
    refine ⟨D q,⟨D.map_source hqc,?_⟩,?_⟩
    · change D.symm (D q) ∈ B.source
      rwa [D.left_inv hqc]
    · exact physicalPoint_boundaryCoordinate e (centre e c) (c : X)
        (centre_mem_frontier e c) hqc q.property

/-- Equality of measures supported on the ORIGINAL compact boundary follows
from equality on the genuine original chart sources. The finite subcover is
CONSTRUCTED from compactness; it is not supplied as a measure assumption. -/
theorem measure_eq_of_boundary_chart_restrict
    (hb : IsCompact ((I).boundary X)) (μ ν : Measure X)
    (hμ : μ.restrict ((I).boundary X)=μ) (hν : ν.restrict ((I).boundary X)=ν)
    (hlocal : ∀ c : (I).boundary X,
      μ.restrict (chartAt (EuclideanHalfSpace 2) (c : X)).source=
        ν.restrict (chartAt (EuclideanHalfSpace 2) (c : X)).source) : μ=ν := by
  classical
  let V (c : (I).boundary X) := (chartAt (EuclideanHalfSpace 2) (c : X)).source
  have hcover : (I).boundary X ⊆ ⋃ c : (I).boundary X,V c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_chart_source _ x⟩
  obtain ⟨s,hs⟩ := hb.elim_finite_subcover V (fun c ↦ (chartAt _ (c : X)).open_source) hcover
  let U := ⋃ c ∈ s,V c
  have hB : MeasurableSet ((I).boundary X) := ((I).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hr (η : Measure X) (hη : η.restrict ((I).boundary X)=η) : η.restrict U=η := by
    calc
      η.restrict U=(η.restrict ((I).boundary X)).restrict U := by rw [hη]
      _=η := by rw [Measure.restrict_restrict' hB,inter_eq_right.mpr hs,hη]
  have he : μ.restrict U=ν.restrict U :=
    Measure.restrict_biUnion_finset_congr.mpr (fun c _ ↦ hlocal c)
  rwa [hr μ hμ,hr ν hν] at he

/-- The inverse of the ACTUAL metric chart used by the native direction flow
pushes line volume on its WHOLE genuine target to the SAME canonical physical
boundary measure on its WHOLE physical source. -/
theorem map_metricChart_inverse_volume
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : (I).boundary X) :
    Measure.map (Subtype.val ∘ (metricChart e g p).symm : ℝ → X)
      (volume.restrict (metricChart e g p).target)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (Subtype.val '' (metricChart e g p).source) := by
  let B := metricChart e g p
  let γ : ℝ → X := Subtype.val ∘ B.symm
  let U := Subtype.val '' B.source
  let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb
  let μ := Measure.map γ (volume.restrict B.target)
  have hγ : ContinuousOn γ B.target := continuous_subtype_val.comp_continuousOn B.continuousOn_symm
  have hγm : AEMeasurable γ (volume.restrict B.target) := hγ.aemeasurable B.open_target.measurableSet
  have hB : MeasurableSet ((I).boundary X) := ((I).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hμB : μ.restrict ((I).boundary X)=μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hγm hB).mpr
    exact Filter.Eventually.of_forall (fun t ↦ (B.symm t).property)
  have hUB : U ⊆ (I).boundary X := by
    rintro x ⟨q,_,rfl⟩;exact q.property
  have hνB : (ν.restrict U).restrict ((I).boundary X)=ν.restrict U := by
    rw [Measure.restrict_comm hB,Measure.restrict_restrict_of_subset hUB]
  apply measure_eq_of_boundary_chart_restrict e hb μ (ν.restrict U) hμB hνB
  intro c
  let V := (chartAt (EuclideanHalfSpace 2) (c : X)).source
  let K := B.symm.trans (chart e c)
  have hV : MeasurableSet V := (chartAt _ (c : X)).open_source.measurableSet
  have hs : γ ⁻¹' V ∩ B.target=K.source := by
    ext t;change (_ ∧ _) ↔ (_ ∧ _);tauto
  calc
    μ.restrict V=Measure.map γ (volume.restrict K.source) := by
      rw [Measure.restrict_map_of_aemeasurable hγm hV,
        Measure.restrict_restrict' B.open_target.measurableSet,hs]
    _=ν.restrict (physicalPoint e (centre e c) (c : X) '' K.target) :=
      map_metricChart_original_overlap e g C hb p c
    _=(ν.restrict U).restrict V := by
      rw [physical_image_metric_original_target,Measure.restrict_restrict hV,inter_comm]

/-- The exact measure transport also holds on EVERY open subpiece of the
actual metric-chart target, with the ORIGINAL physical image as target. -/
theorem map_metricChart_inverse_volume_piece
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : (I).boundary X) {S : Set ℝ}
    (hS : IsOpen S) (hST : S ⊆ (metricChart e g p).target) :
    Measure.map (Subtype.val ∘ (metricChart e g p).symm : ℝ → X) (volume.restrict S)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        ((Subtype.val ∘ (metricChart e g p).symm : ℝ → X) '' S) := by
  let B := metricChart e g p
  let γ : ℝ → X := Subtype.val ∘ B.symm
  let U := Subtype.val '' B.source
  let E := γ '' S
  have hγm : AEMeasurable γ (volume.restrict B.target) :=
    (continuous_subtype_val.comp_continuousOn B.continuousOn_symm).aemeasurable B.open_target.measurableSet
  have hboundary : MeasurableSet ((I).boundary X) := ((I).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hE : MeasurableSet E := by
    have hm := (MeasurableEmbedding.subtype_coe hboundary).measurableSet_image.mpr
      (B.isOpen_image_symm_of_subset_target hS hST).measurableSet
    simpa only [image_image,E,γ,Function.comp_def] using hm
  have hEU : E ⊆ U := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨B.symm t,B.map_target (hST ht),rfl⟩
  have hinj : InjOn γ B.target := by
    intro a ha b hb he
    exact B.symm.injOn ha hb (Subtype.val_injective he)
  have hpre : γ ⁻¹' E ∩ B.target=S := by
    ext t
    constructor
    · rintro ⟨⟨u,hu,he⟩,ht⟩
      rwa [←hinj (hST hu) ht he]
    · intro ht
      exact ⟨⟨t,ht,rfl⟩,hST ht⟩
  have h := congrArg (fun η : Measure X ↦ η.restrict E) (map_metricChart_inverse_volume e g C hb p)
  rw [Measure.restrict_map_of_aemeasurable hγm hE,
    Measure.restrict_restrict' B.open_target.measurableSet,hpre,
    Measure.restrict_restrict_of_subset hEU] at h
  exact h

/-- The actual real arclength chart target has exactly the canonical original
physical length of its source. -/
theorem metricChart_target_volume
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : (I).boundary X) :
    volume (metricChart e g p).target=
      RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb
        (Subtype.val '' (metricChart e g p).source) := by
  let B := metricChart e g p
  have hγm : AEMeasurable (Subtype.val ∘ B.symm : ℝ → X) (volume.restrict B.target) :=
    (continuous_subtype_val.comp_continuousOn B.continuousOn_symm).aemeasurable B.open_target.measurableSet
  have h := congrArg (fun η : Measure X ↦ η univ) (map_metricChart_inverse_volume e g C hb p)
  change (Measure.map (Subtype.val ∘ B.symm : ℝ → X) (volume.restrict B.target)) univ=_ at h
  rw [Measure.map_apply_of_aemeasurable hγm MeasurableSet.univ] at h
  simpa only [preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using h

/-- Exact integration in the EXISTING arclength chart uses ordinary line
volume and the SAME original canonical boundary measure. -/
theorem lintegral_metricChart_inverse
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : (I).boundary X) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂(RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
      (Subtype.val '' (metricChart e g p).source))=
      ∫⁻ t in (metricChart e g p).target, f (((metricChart e g p).symm t : (I).boundary X) : X) := by
  let B := metricChart e g p
  have hγm : AEMeasurable (Subtype.val ∘ B.symm : ℝ → X) (volume.restrict B.target) :=
    (continuous_subtype_val.comp_continuousOn B.continuousOn_symm).aemeasurable B.open_target.measurableSet
  rw [←map_metricChart_inverse_volume e g C hb p]
  exact lintegral_map' hf.aemeasurable hγm

open RiemannianBoundaryUnitCover RiemannianDirectionCoverAtlas
local notation "Cover" => FiberBundleCore.TotalSpace (core e g)

/-- Either of the TWO actual real sign reflections preserves line volume. -/
theorem measurePreserving_sign_reflection (v : UnitSign) :
    MeasurePreserving (fun s : ℝ ↦ v.val*s) volume volume := by
  rcases v.property with hv | hv
  · simpa only [hv,one_mul,Function.id_def] using MeasurePreserving.id (volume : Measure ℝ)
  · simpa only [hv,neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)

/-- The actual reflected signed target lies in the SAME original metric-chart
target; this follows from actual inverse/source laws. -/
theorem signed_reading_target_subset (p : Cover) :
    (fun s : ℝ ↦ p.2.val*s) '' (signedChart e g p).target ⊆ (metricChart e g p.proj).target := by
  rintro t ⟨s,hs,rfl⟩
  have hq := (mem_signedChart_source e g p _).mp ((signedChart e g p).map_target hs)
  have ht := (metricChart e g p.proj).map_source hq.1
  rwa [signedChart_symm_reading e g p hs] at ht

/-- The actual signed physical inverse is injective on its genuine target. -/
theorem physicalCurve_injOn (p : Cover) :
    InjOn (physicalCurve e g p) (signedChart e g p).target := by
  intro a ha b hb he
  have hp : ((signedChart e g p).symm a).proj=((signedChart e g p).symm b).proj :=
    Subtype.val_injective he
  have h := congrArg (metricChart e g p.proj) hp
  rw [signedChart_symm_reading e g p ha,signedChart_symm_reading e g p hb] at h
  rcases p.2.property with hv | hv <;> rw [hv] at h <;> linarith

/-- Exact canonical physical measure transport on every open signed subarc. -/
theorem map_physicalCurve_volume_piece
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : Cover) {U : Set ℝ}
    (hU : IsOpen U) (hUT : U ⊆ (signedChart e g p).target) :
    Measure.map (physicalCurve e g p) (volume.restrict U)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalCurve e g p '' U) := by
  let ψ := signedChart e g p
  let B := metricChart e g p.proj
  let r : ℝ → ℝ := fun s ↦ p.2.val*s
  let R := (RealUnitDerivativeRigidity.rigidEquiv p.2.val 0 p.2.property).toHomeomorph
  have hRcoe : (R : ℝ → ℝ)=r := by
    funext s
    change p.2.val*s+0=p.2.val*s
    exact add_zero _
  have hRm : MeasurableEmbedding r := by rw [←hRcoe];exact R.measurableEmbedding
  let S := r '' U
  have hS : IsOpen S := by
    change IsOpen (r '' U)
    rw [←hRcoe]
    exact R.isOpenMap _ hU
  have hST : S ⊆ B.target := (image_mono hUT).trans (signed_reading_target_subset e g p)
  have hR := (measurePreserving_sign_reflection p.2).restrict_image_emb hRm U
  let γ : ℝ → X := Subtype.val ∘ B.symm
  have hγm : AEMeasurable γ (Measure.map r (volume.restrict U)) := by
    rw [hR.map_eq]
    exact ((continuous_subtype_val.comp_continuousOn B.continuousOn_symm).mono hST).aemeasurable
      hS.measurableSet
  have he : EqOn (physicalCurve e g p) (γ ∘ r) U := by
    intro s hs
    exact congrArg Subtype.val (signedChart_symm_proj e g p (hUT hs))
  have him : γ '' S=physicalCurve e g p '' U := by
    rw [←image_comp]
    apply image_congr
    intro s hs
    exact (he hs).symm
  calc
    _=Measure.map (γ ∘ r) (volume.restrict U) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hU.measurableSet] with s hs
      exact he hs
    _=Measure.map γ (Measure.map r (volume.restrict U)) :=
      (hγm.map_map_of_aemeasurable hR.measurable.aemeasurable).symm
    _=Measure.map γ (volume.restrict S) := by rw [hR.map_eq]
    _=(RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict (γ '' S) :=
      map_metricChart_inverse_volume_piece e g C hb p.proj hS hST
    _=_ := by rw [him]

/-- The ACTUAL signed inverse curve used by native trajectories preserves
exactly the EXISTING original canonical physical measure on its whole target. -/
theorem map_physicalCurve_volume
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : Cover) :
    Measure.map (physicalCurve e g p) (volume.restrict (signedChart e g p).target)=
      (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
        (physicalCurve e g p '' (signedChart e g p).target) :=
  map_physicalCurve_volume_piece e g C hb p (signedChart e g p).open_target subset_rfl

open RiemannianDirectionFlow RiemannianDirectionField

/-- At EVERY time the actual native trajectory has an open injective physical
arc with exact transport of line volume to the ORIGINAL canonical measure.
The arc, local chart equality and measure identity are all constructed. -/
theorem exists_local_trajectory_measure
    (C : BoundaryInteriorAtlas.CountableChartCover (M := X) I)
    (hb : IsCompact ((I).boundary X)) (p : Cover) (t : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      InjOn (projectedCurve e g (trajectory e g hb p)) U ∧
      Measure.map (projectedCurve e g (trajectory e g hb p)) (volume.restrict U)=
        (RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
          (projectedCurve e g (trajectory e g hb p) '' U) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let γ := trajectory e g hb p
  let q := γ t
  let ψ := signedChart e g q
  let L := Homeomorph.subRight t
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←signedChart_self_zero e g q]
    exact ψ.map_source (signedChart_self_mem e g q)
  have ht : t ∈ L ⁻¹' ψ.target := by
    change t-t ∈ ψ.target
    simpa only [sub_self] using h0
  have he := eventuallyEq_physicalCurve e g t (integralCurve_trajectory e g hb p)
  obtain ⟨V,hV,hVo,htV⟩ := mem_nhds_iff.mp he
  let U := V ∩ L ⁻¹' ψ.target
  have hU : IsOpen U := hVo.inter (ψ.open_target.preimage L.continuous)
  have hEq : EqOn (projectedCurve e g γ) (physicalCurve e g q ∘ L) U :=
    fun s hs ↦ hV hs.1
  let S := L '' U
  have hS : IsOpen S := L.isOpenMap _ hU
  have hST : S ⊆ ψ.target := by
    rintro s ⟨u,hu,rfl⟩
    exact hu.2
  have hL : MeasurePreserving L volume volume := measurePreserving_sub_right volume t
  have hmapL := hL.restrict_image_emb L.measurableEmbedding U
  have hCm : AEMeasurable (physicalCurve e g q) (Measure.map L (volume.restrict U)) := by
    rw [hmapL.map_eq]
    exact ((contMDiffOn_physicalCurve e g q).continuousOn.mono hST).aemeasurable hS.measurableSet
  have him : physicalCurve e g q '' S=projectedCurve e g γ '' U := by
    rw [←image_comp]
    exact image_congr (fun s hs ↦ (hEq hs).symm)
  refine ⟨U,hU,⟨htV,ht⟩,?_,?_⟩
  · intro a ha b hb heq
    apply L.injective
    apply physicalCurve_injOn e g q ha.2 hb.2
    exact (hEq ha).symm.trans (heq.trans (hEq hb))
  · calc
      _=Measure.map (physicalCurve e g q ∘ L) (volume.restrict U) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hU.measurableSet] with s hs
        exact hEq hs
      _=Measure.map (physicalCurve e g q) (Measure.map L (volume.restrict U)) :=
        (hCm.map_map_of_aemeasurable hL.measurable.aemeasurable).symm
      _=Measure.map (physicalCurve e g q) (volume.restrict S) := by rw [hmapL.map_eq]
      _=(RiemannianGlobalBoundaryMeasure.boundaryMeasure e C (metricOne e g) hb).restrict
          (physicalCurve e g q '' S) := map_physicalCurve_volume_piece e g C hb q hS hST
      _=_ := by rw [him]

variable [Nonempty X]

/-- The actual signed arc uses exactly the canonical physical measure of the
article's DtN construction; no chart cover or substitute measure is an input. -/
theorem map_physicalCurve_volume_measureOf
    (hb : IsCompact ((I).boundary X)) (p : Cover) :
    Measure.map (physicalCurve e g p) (volume.restrict (signedChart e g p).target)=
      (ConformalBoundaryMeasure.measureOf I e rfl (metricOne e g) hb).restrict
        (physicalCurve e g p '' (signedChart e g p).target) := by
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := X) I
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C (metricOne e g) hb]
  exact map_physicalCurve_volume e g C hb p

/-- Native trajectory arcs preserve the SAME physical measure as the original
DtN realization. Only original geometry and boundary compactness are inputs. -/
theorem exists_local_trajectory_measureOf
    (hb : IsCompact ((I).boundary X)) (p : Cover) (t : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      InjOn (projectedCurve e g (trajectory e g hb p)) U ∧
      Measure.map (projectedCurve e g (trajectory e g hb p)) (volume.restrict U)=
        (ConformalBoundaryMeasure.measureOf I e rfl (metricOne e g) hb).restrict
          (projectedCurve e g (trajectory e g hb p) '' U) := by
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := X) I
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C (metricOne e g) hb]
  exact exists_local_trajectory_measure e g C hb p t

end SteklovLean.RiemannianArclengthMeasure

/-- info: 'SteklovLean.RiemannianArclengthMeasure.physical_speed_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.physical_speed_sq

/-- info: 'SteklovLean.RiemannianArclengthMeasure.density_abs_deriv_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.density_abs_deriv_eq_one

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_volume_eq_lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_volume_eq_lengthMeasure

/-- info: 'SteklovLean.RiemannianArclengthMeasure.exists_arclength_coordinate_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.exists_arclength_coordinate_measure

/-- info: 'SteklovLean.RiemannianArclengthMeasure.measurableSet_physical_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.measurableSet_physical_image

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_physical_lengthMeasure_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_physical_lengthMeasure_eq_restrict

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_physical_unit_parameter_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_physical_unit_parameter_eq_restrict

/-- info: 'SteklovLean.RiemannianArclengthMeasure.exists_physical_arclength_measure_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.exists_physical_arclength_measure_coordinate

/-- info: 'SteklovLean.RiemannianArclengthMeasure.contDiffOn_metric_original_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.contDiffOn_metric_original_transition

/-- info: 'SteklovLean.RiemannianArclengthMeasure.physical_metric_original_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.physical_metric_original_transition

/-- info: 'SteklovLean.RiemannianArclengthMeasure.unit_speed_metric_original_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.unit_speed_metric_original_transition

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_metricChart_original_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_metricChart_original_overlap

/-- info: 'SteklovLean.RiemannianArclengthMeasure.physical_image_metric_original_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.physical_image_metric_original_target

/-- info: 'SteklovLean.RiemannianArclengthMeasure.measure_eq_of_boundary_chart_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.measure_eq_of_boundary_chart_restrict

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_metricChart_inverse_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_metricChart_inverse_volume

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_metricChart_inverse_volume_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_metricChart_inverse_volume_piece

/-- info: 'SteklovLean.RiemannianArclengthMeasure.metricChart_target_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.metricChart_target_volume

/-- info: 'SteklovLean.RiemannianArclengthMeasure.lintegral_metricChart_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.lintegral_metricChart_inverse

/-- info: 'SteklovLean.RiemannianArclengthMeasure.measurePreserving_sign_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.measurePreserving_sign_reflection

/-- info: 'SteklovLean.RiemannianArclengthMeasure.signed_reading_target_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.signed_reading_target_subset

/-- info: 'SteklovLean.RiemannianArclengthMeasure.physicalCurve_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.physicalCurve_injOn

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume_piece

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume

/-- info: 'SteklovLean.RiemannianArclengthMeasure.exists_local_trajectory_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.exists_local_trajectory_measure

/-- info: 'SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume_measureOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.map_physicalCurve_volume_measureOf

/-- info: 'SteklovLean.RiemannianArclengthMeasure.exists_local_trajectory_measureOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianArclengthMeasure.exists_local_trajectory_measureOf
