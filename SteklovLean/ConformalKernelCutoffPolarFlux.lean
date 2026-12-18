module

public import SteklovLean.ConformalPuncturePolarIntegration
public import SteklovLean.ConformalHarmonicTaylorTail

@[expose] public section

/-!
# The kernel cutoff density in logarithmic-polar coordinates

This file applies the signed puncture-area transport to the actual
antisymmetric density from the compact-cutoff Green identity.  A measurable
zero extension is constructed from the genuine smooth coordinate readings;
no measurability or coordinate-integral hypothesis is added.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ConformalKernelCutoffPolarFlux

open ConformalArticleAsymptoticExtraction
open CatenoidCutFlux
open ConformalCompactCoreCutoff
open ConformalEndCutoffCoordinateFlux
open ConformalHarmonicTaylorTail
open ConformalPhysicalInteractionMap
open ConformalPunctureMeasureTransport
open ConformalPuncturePolarIntegration
open ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity
open HuberOssermanBridge

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The flat coordinate density produced after conformal-factor
cancellation, before the polar Jacobian is applied. -/
def flatCoordinateAntisymmetricDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) (z : ℂ) : ℝ :=
  let gχ := (InnerProductSpace.toDual ℝ ℂ).symm
    (fderiv ℝ (cutoffReading G l) z)
  v.1 ((p l).symm z) * fderiv ℝ (u.1 ∘ (p l).symm) z gχ -
    u.1 ((p l).symm z) * fderiv ℝ (v.1 ∘ (p l).symm) z gχ

/-- The physical density expressed in the puncture coordinate.  On the
genuine target this is the flat density divided by the positive conformal
factor. -/
def coordinatePhysicalAntisymmetricDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) (z : ℂ) : ℝ :=
  flatCoordinateAntisymmetricDensity order G u v l z / G.factor l z

theorem continuousOn_flatCoordinateAntisymmetricDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    ContinuousOn (flatCoordinateAntisymmetricDensity order G u v l)
      (p l).target := by
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huRead : ContDiffOn ℝ ∞ (u.1 ∘ (p l).symm) (p l).target :=
    (hu.1.contMDiffOn.comp (G.chart_inverse_smooth l)
      (fun y hy ↦ (p l).map_target hy)).contDiffOn
  have hvRead : ContDiffOn ℝ ∞ (v.1 ∘ (p l).symm) (p l).target :=
    (hv.1.contMDiffOn.comp (G.chart_inverse_smooth l)
      (fun y hy ↦ (p l).map_target hy)).contDiffOn
  have hχDeriv : Continuous
      (fun z : ℂ ↦ fderiv ℝ (cutoffReading G l) z) :=
    (contDiff_cutoffReading G l).continuous_fderiv (by simp)
  have hgχ : Continuous (fun z : ℂ ↦
      (InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ (cutoffReading G l) z)) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp hχDeriv
  have hdu : ContinuousOn (fun z : ℂ ↦
      fderiv ℝ (u.1 ∘ (p l).symm) z
        ((InnerProductSpace.toDual ℝ ℂ).symm
          (fderiv ℝ (cutoffReading G l) z))) (p l).target :=
    ((huRead.continuousOn_fderiv_of_isOpen (p l).open_target (by simp)).clm_apply
      hgχ.continuousOn)
  have hdv : ContinuousOn (fun z : ℂ ↦
      fderiv ℝ (v.1 ∘ (p l).symm) z
        ((InnerProductSpace.toDual ℝ ℂ).symm
          (fderiv ℝ (cutoffReading G l) z))) (p l).target :=
    ((hvRead.continuousOn_fderiv_of_isOpen (p l).open_target (by simp)).clm_apply
      hgχ.continuousOn)
  exact ((hvRead.continuousOn.mul hdu).sub
    (huRead.continuousOn.mul hdv))

theorem continuousOn_coordinatePhysicalAntisymmetricDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    ContinuousOn (coordinatePhysicalAntisymmetricDensity order G u v l)
      (p l).target := by
  apply (continuousOn_flatCoordinateAntisymmetricDensity order G u v l).div
  · simpa only [G.standing.target_eq l] using
      (G.factor_smooth l).continuousOn
  · intro z hz
    exact (G.factor_pos l z (by
      simpa only [G.standing.target_eq l] using hz)).ne'

/-- Measurable zero extension of the physical antisymmetric density from one
puncture target to the whole complex plane. -/
def measurableCoordinatePhysicalDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) (z : ℂ) : ℝ :=
  by
    classical
    exact if z ∈ (p l).target then
      coordinatePhysicalAntisymmetricDensity order G u v l z
    else 0

theorem measurable_measurableCoordinatePhysicalDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    Measurable (measurableCoordinatePhysicalDensity order G u v l) := by
  classical
  unfold measurableCoordinatePhysicalDensity
  change Measurable ((p l).target.piecewise
    (coordinatePhysicalAntisymmetricDensity order G u v l) (fun _ ↦ 0))
  exact (continuousOn_coordinatePhysicalAntisymmetricDensity order G u v l)
    |>.measurable_piecewise continuousOn_const (p l).open_target.measurableSet

theorem measurableCoordinatePhysicalDensity_eq
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {z : ℂ} (hz : z ∈ (p l).target) :
    measurableCoordinatePhysicalDensity order G u v l z =
      coordinatePhysicalAntisymmetricDensity order G u v l z := by
  classical
  simp [measurableCoordinatePhysicalDensity, hz]

/-- On the genuine target, the divided coordinate density is exactly the
physical antisymmetric cutoff-gradient density. -/
theorem coordinatePhysicalAntisymmetricDensity_eq_physical
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {z : ℂ} (hz : z ∈ (p l).target) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    coordinatePhysicalAntisymmetricDensity order G u v l z =
      v.1 ((p l).symm z) *
          inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) -
        u.1 ((p l).symm z) *
          inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
            (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hfactor := factor_mul_antisymmetric_density_eq_coordinate
    order G u v l hz
  have hpos : 0 < G.factor l z := G.factor_pos l z (by
    simpa only [G.standing.target_eq l] using hz)
  unfold coordinatePhysicalAntisymmetricDensity
  apply (div_eq_iff hpos.ne').2
  simpa only [flatCoordinateAntisymmetricDensity, mul_comm] using hfactor.symm

/-- Exact signed end integral after transport to the logarithmic strip.  The
conformal density has cancelled against the division used to represent the
physical Green density; only the flat coordinate density and polar Jacobian
remain. -/
theorem integral_physicalAntisymmetricDensity_end_eq_logPolar
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∫ q in (p l).source,
        (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫ x in punctureLogPolarFundamentalStrip (R l),
        flatCoordinateAntisymmetricDensity order G u v l
            (cylinderPunctureCoord x.1 x.2) *
          Real.exp (-2 * x.1) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let h := measurableCoordinatePhysicalDensity order G u v l
  have hh : StronglyMeasurable h :=
    (measurable_measurableCoordinatePhysicalDensity order G u v l).stronglyMeasurable
  have htransport := integral_punctureSource_eq_logPolarDensity G l h hh
  calc
    ∫ q in (p l).source,
        (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫ q in (p l).source, h (p l q)
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
      apply setIntegral_congr_fun (p l).open_source.measurableSet
      intro q hq
      have hz : p l q ∈ (p l).target := (p l).map_source hq
      change _ = h (p l q)
      rw [show h (p l q) =
          coordinatePhysicalAntisymmetricDensity order G u v l (p l q) by
        exact measurableCoordinatePhysicalDensity_eq order G u v l hz]
      rw [coordinatePhysicalAntisymmetricDensity_eq_physical order G u v l hz,
        (p l).left_inv hq]
    _ = ∫ x in punctureLogPolarFundamentalStrip (R l),
        (complexPunctureDensity G l
            (cylinderPunctureCoord x.1 x.2)).toReal *
          h (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) :=
      htransport
    _ = ∫ x in punctureLogPolarFundamentalStrip (R l),
        flatCoordinateAntisymmetricDensity order G u v l
            (cylinderPunctureCoord x.1 x.2) *
          Real.exp (-2 * x.1) := by
      apply setIntegral_congr_fun
        (measurableSet_Ioi.prod measurableSet_Ico)
      intro x hx
      have ht : Real.exp (-x.1) < R l := by
        have he : Real.exp (-x.1) < Real.exp (Real.log (R l)) :=
          Real.exp_lt_exp.mpr (by
            have hx1 : -Real.log (R l) < x.1 := hx.1
            have hn := neg_lt_neg hx1
            simpa only [neg_neg] using hn)
        rwa [Real.exp_log (G.standing.radius_pos l)] at he
      have hz : cylinderPunctureCoord x.1 x.2 ∈ (p l).target := by
        rw [G.standing.target_eq l]
        constructor
        · simpa [Metric.mem_ball, dist_zero_right,
            norm_cylinderPunctureCoord] using ht
        · simpa using cylinderPunctureCoord_ne_zero x.1 x.2
      change (complexPunctureDensity G l
          (cylinderPunctureCoord x.1 x.2)).toReal *
          h (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) = _
      dsimp only [h]
      rw [measurableCoordinatePhysicalDensity_eq order G u v l hz]
      unfold complexPunctureDensity coordinatePhysicalAntisymmetricDensity
      simp only [hz, ite_true,
        ENNReal.toReal_ofReal (G.factor_pos l _ (by
          simpa only [G.standing.target_eq l] using hz)).le]
      field_simp [ne_of_gt (G.factor_pos l _ (by
        simpa only [G.standing.target_eq l] using hz))]

/-- The pointwise Wronskian density whose angular integral is the physical
cylinder cut flux. -/
def physicalCylinderCutFluxDensity
    {p : J → OpenPartialHomeomorph M ℂ} (u v : M → ℝ) (l : J)
    (t θ : ℝ) : ℝ :=
  v ((p l).symm (cylinderPunctureCoord t θ)) *
      deriv (fun s ↦ u ((p l).symm (cylinderPunctureCoord s θ))) t -
    u ((p l).symm (cylinderPunctureCoord t θ)) *
      deriv (fun s ↦ v ((p l).symm (cylinderPunctureCoord s θ))) t

theorem physicalCylinderReading_eq_punctureCoord
    {p : J → OpenPartialHomeomorph M ℂ} (u : M → ℝ) (l : J)
    (t θ : ℝ) :
    physicalCylinderReading p u l t θ =
      u ((p l).symm (cylinderPunctureCoord t θ)) := by
  unfold physicalCylinderReading
  rw [ConformalGlobalAdmissibleSpace.chartReadings_apply]
  congr 2
  unfold cylinderPunctureCoord
  congr 1
  ring

theorem catenoidCutFlux_physical_eq
    {p : J → OpenPartialHomeomorph M ℂ} (u v : M → ℝ) (l : J) (t : ℝ) :
    catenoidCutFlux (physicalCylinderReading p u l)
        (physicalCylinderReading p v l) t =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        physicalCylinderCutFluxDensity (p := p) u v l t θ := by
  unfold CatenoidCutFlux.catenoidCutFlux
  simp_rw [physicalCylinderReading_eq_punctureCoord]
  rfl

/-- The inverse radial factor in the flat cutoff density cancels the exact
polar Jacobian pointwise. -/
theorem flatCoordinateDensity_mul_polarJacobian
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    (t θ : ℝ) (ht : Real.exp (-t) < R l) :
    flatCoordinateAntisymmetricDensity order G u v l
        (cylinderPunctureCoord t θ) * Real.exp (-2 * t) =
      deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s θ)) t *
        physicalCylinderCutFluxDensity (p := p) u.1 v.1 l t θ := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let z := cylinderPunctureCoord t θ
  have hz : z ∈ (p l).target := by
    rw [G.standing.target_eq l]
    constructor
    · simpa [z, Metric.mem_ball, dist_zero_right,
        norm_cylinderPunctureCoord] using ht
    · simpa [z] using cylinderPunctureCoord_ne_zero t θ
  have hcoord := factor_mul_antisymmetric_density_eq_coordinate
    order G u v l hz
  have hcyl := factor_mul_antisymmetric_density_cylinder
    order G u v l t θ ht
  have hflat : flatCoordinateAntisymmetricDensity order G u v l z =
      (deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s θ)) t / ‖z‖ ^ 2) *
        physicalCylinderCutFluxDensity (p := p) u.1 v.1 l t θ := by
    calc
      flatCoordinateAntisymmetricDensity order G u v l z =
          G.factor l z *
            (v.1 ((p l).symm z) *
                inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
                  (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing)
                    ((p l).symm z)) -
              u.1 ((p l).symm z) *
                inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
                  (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing)
                    ((p l).symm z))) := by
        simpa only [flatCoordinateAntisymmetricDensity] using hcoord.symm
      _ = _ := by
        simpa only [z, physicalCylinderCutFluxDensity,
          Function.comp_apply] using hcyl
  rw [show flatCoordinateAntisymmetricDensity order G u v l
      (cylinderPunctureCoord t θ) =
      flatCoordinateAntisymmetricDensity order G u v l z by rfl,
    hflat, norm_cylinderPunctureCoord]
  have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [Real.exp_ne_zero]

/-- The signed physical end integral is exactly the strip integral of the
radial cutoff derivative times the literal cylinder Wronskian density. -/
theorem integral_physicalAntisymmetricDensity_end_eq_cutFluxDensity
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∫ q in (p l).source,
        (v.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) -
          u.1 q * inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 q)
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q))
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫ x in punctureLogPolarFundamentalStrip (R l),
        deriv (fun s : ℝ ↦
            cutoffReading G l (cylinderPunctureCoord s x.2)) x.1 *
          physicalCylinderCutFluxDensity (p := p) u.1 v.1 l x.1 x.2 := by
  rw [integral_physicalAntisymmetricDensity_end_eq_logPolar order G u v l]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ico)
  intro x hx
  have ht : Real.exp (-x.1) < R l := by
    have hx1 : -Real.log (R l) < x.1 := hx.1
    have hn := neg_lt_neg hx1
    have he : Real.exp (-x.1) < Real.exp (Real.log (R l)) :=
      Real.exp_lt_exp.mpr (by simpa only [neg_neg] using hn)
    rwa [Real.exp_log (G.standing.radius_pos l)] at he
  exact flatCoordinateDensity_mul_polarJacobian order G u v l x.1 x.2 ht

end SteklovLean.ConformalKernelCutoffPolarFlux

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalKernelCutoffPolarFlux.integral_physicalAntisymmetricDensity_end_eq_cutFluxDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKernelCutoffPolarFlux.integral_physicalAntisymmetricDensity_end_eq_cutFluxDensity

/-- info: 'SteklovLean.ConformalKernelCutoffPolarFlux.flatCoordinateDensity_mul_polarJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalKernelCutoffPolarFlux.flatCoordinateDensity_mul_polarJacobian
