module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.ConformalCylinderWronskianConservation
public import SteklovLean.ConformalKernelCutoffPolarFlux
public import SteklovLean.ConformalRadialCutoffIntegral

@[expose] public section

/-!
# Exact cutoff-flux integral on one conformal end

The polar strip density is integrable because the radial cutoff derivative
is supported in a compact transition interval. Fubini then separates its
integral into the exact radial normalization and the conserved angular
Wronskian.
-/

open Bundle InnerProductSpace Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Real

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace SteklovLean.ConformalEndCutoffFluxIntegral

open SteklovLean.CatenoidCutFlux
open SteklovLean.ConformalArticleAsymptoticExtraction
open SteklovLean.ConformalCompactCoreCutoff
open SteklovLean.ConformalCylinderWronskianConservation
open SteklovLean.ConformalEndCutoffCoordinateFlux
open SteklovLean.ConformalHarmonicTaylorTail
open SteklovLean.ConformalKernelCutoffPolarFlux
open SteklovLean.ConformalPhysicalInteractionMap
open SteklovLean.ConformalPuncturePolarIntegration
open SteklovLean.ConformalRadialCutoffIntegral
open SteklovLean.FinitePunctureConformalHarmonicity
open SteklovLean.HuberOssermanBridge

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

def stripFluxIntegrand
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    (x : ℝ × ℝ) : ℝ :=
  deriv (radialCutoff G l) x.1 *
    physicalCylinderCutFluxDensity (p := p) u.1 v.1 l x.1 x.2

private def flatPolarIntegrand
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    (x : ℝ × ℝ) : ℝ :=
  flatCoordinateAntisymmetricDensity order G u v l
      (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1)

private theorem transition_start_inside_chart
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    -Real.log (R l) < -Real.log (outerRadius G.standing l) := by
  have hlog := Real.log_lt_log (outerRadius_pos G l)
    (outerRadius_lt_radius G.standing l)
  linarith

private theorem cylinder_mem_target_of_transition_le
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {t θ : ℝ}
    (ht : -Real.log (outerRadius G.standing l) ≤ t) :
    cylinderPunctureCoord t θ ∈ (p l).target := by
  rw [G.standing.target_eq l]
  constructor
  · rw [mem_ball, dist_zero_right, norm_cylinderPunctureCoord]
    have hchart : -Real.log (R l) < t :=
      (transition_start_inside_chart G l).trans_le ht
    have he : Real.exp (-t) < Real.exp (Real.log (R l)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log (G.standing.radius_pos l)] at he
  · exact cylinderPunctureCoord_ne_zero t θ

private theorem continuousOn_flatPolarIntegrand_transitionRectangle
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    ContinuousOn (flatPolarIntegrand order G u v l)
      (Icc (-Real.log (outerRadius G.standing l))
          (-Real.log (G.standing.truncationRadius l)) ×ˢ
        Icc 0 (2 * Real.pi)) := by
  have hcoord : Continuous
      (fun x : ℝ × ℝ ↦ cylinderPunctureCoord x.1 x.2) := by
    unfold cylinderPunctureCoord
    fun_prop
  have hmaps : MapsTo (fun x : ℝ × ℝ ↦ cylinderPunctureCoord x.1 x.2)
      (Icc (-Real.log (outerRadius G.standing l))
          (-Real.log (G.standing.truncationRadius l)) ×ˢ
        Icc 0 (2 * Real.pi)) (p l).target := by
    intro x hx
    exact cylinder_mem_target_of_transition_le G l hx.1.1
  exact ((continuousOn_flatCoordinateAntisymmetricDensity order G u v l).comp
      hcoord.continuousOn hmaps).mul (by
        fun_prop)

private theorem flatPolarIntegrand_eq_stripFluxIntegrand
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {x : ℝ × ℝ} (hx : x ∈ punctureLogPolarFundamentalStrip (R l)) :
    flatPolarIntegrand order G u v l x =
      stripFluxIntegrand order G u v l x := by
  have ht : Real.exp (-x.1) < R l := by
    have he : Real.exp (-x.1) < Real.exp (Real.log (R l)) :=
      Real.exp_lt_exp.mpr (by
        have hx1 : -Real.log (R l) < x.1 := hx.1
        linarith)
    rwa [Real.exp_log (G.standing.radius_pos l)] at he
  unfold flatPolarIntegrand stripFluxIntegrand radialCutoff
  rw [flatCoordinateDensity_mul_polarJacobian order G u v l x.1 x.2 ht]
  rw [deriv_cutoffReading_cylinder_longitudinal_eq G l x.1 x.2 0]

private theorem flatPolarIntegrand_eq_zero_off_transitionRectangle
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {x : ℝ × ℝ} (hx : x ∈ punctureLogPolarFundamentalStrip (R l) \
      (Icc (-Real.log (outerRadius G.standing l))
          (-Real.log (G.standing.truncationRadius l)) ×ˢ
        Icc 0 (2 * Real.pi))) :
    flatPolarIntegrand order G u v l x = 0 := by
  rw [flatPolarIntegrand_eq_stripFluxIntegrand order G u v l hx.1]
  have htheta : x.2 ∈ Icc 0 (2 * Real.pi) := by
    constructor
    · exact hx.1.2.1
    · simpa only [zero_add] using hx.1.2.2.le
  have ht : x.1 ∉ Icc (-Real.log (outerRadius G.standing l))
      (-Real.log (G.standing.truncationRadius l)) := by
    intro ht
    exact hx.2 ⟨ht, htheta⟩
  simp only [mem_Icc, not_and_or, not_le] at ht
  unfold stripFluxIntegrand
  rcases ht with ht | ht
  · rw [deriv_radialCutoff_eq_zero_of_lt_transition G l ht, zero_mul]
  · rw [deriv_radialCutoff_eq_zero_of_transition_lt G l ht, zero_mul]

theorem integrableOn_stripFluxIntegrand
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    IntegrableOn (stripFluxIntegrand order G u v l)
      (punctureLogPolarFundamentalStrip (R l)) := by
  let K := Icc (-Real.log (outerRadius G.standing l))
      (-Real.log (G.standing.truncationRadius l)) ×ˢ Icc 0 (2 * Real.pi)
  let T := Icc (-Real.log (outerRadius G.standing l))
      (-Real.log (G.standing.truncationRadius l)) ×ˢ Ico 0 (2 * Real.pi)
  let S := punctureLogPolarFundamentalStrip (R l)
  have hflatK : IntegrableOn (flatPolarIntegrand order G u v l) K :=
    (continuousOn_flatPolarIntegrand_transitionRectangle order G u v l)
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hflatT : IntegrableOn (flatPolarIntegrand order G u v l) T :=
    hflatK.mono_set (prod_mono Subset.rfl Ico_subset_Icc_self)
  have hTS : T ⊆ S := by
    intro x hx
    refine ⟨(transition_start_inside_chart G l).trans_le hx.1.1, ?_⟩
    simpa only [zero_add] using hx.2
  have hind : S.indicator (flatPolarIntegrand order G u v l) =
      T.indicator (flatPolarIntegrand order G u v l) := by
    funext x
    by_cases hxT : x ∈ T
    · simp [hxT, hTS hxT]
    · by_cases hxS : x ∈ S
      · have hxK : x ∉ K := by
          intro hxK
          exact hxT ⟨hxK.1, by simpa only [zero_add] using hxS.2⟩
        simp [hxT, hxS,
          flatPolarIntegrand_eq_zero_off_transitionRectangle order G u v l
            ⟨hxS, hxK⟩]
      · simp [hxT, hxS]
  have hflatS : IntegrableOn (flatPolarIntegrand order G u v l) S := by
    apply (integrable_indicator_iff (by
      dsimp only [S, punctureLogPolarFundamentalStrip]
      exact measurableSet_Ioi.prod measurableSet_Ico)).mp
    rw [hind]
    exact hflatT.integrable_indicator (measurableSet_Icc.prod measurableSet_Ico)
  exact hflatS.congr_fun
    (fun x hx ↦ flatPolarIntegrand_eq_stripFluxIntegrand order G u v l hx)
    (measurableSet_Ioi.prod measurableSet_Ico)

private theorem integral_stripFluxIntegrand_eq_iterated
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) :
    (∫ x in punctureLogPolarFundamentalStrip (R l),
        stripFluxIntegrand order G u v l x) =
      ∫ t in Ioi (-Real.log (R l)),
        ∫ θ in Ico 0 (2 * Real.pi),
          stripFluxIntegrand order G u v l (t, θ) := by
  have hi := integrableOn_stripFluxIntegrand order G u v l
  have hm : (volume.restrict (Ioi (-Real.log (R l)))).prod
      (volume.restrict (Ico 0 (2 * Real.pi))) =
      (volume : Measure (ℝ × ℝ)).restrict
        (punctureLogPolarFundamentalStrip (R l)) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
    simp only [punctureLogPolarFundamentalStrip, zero_add]
  change Integrable (stripFluxIntegrand order G u v l)
    ((volume : Measure (ℝ × ℝ)).restrict
      (punctureLogPolarFundamentalStrip (R l))) at hi
  change (∫ x, stripFluxIntegrand order G u v l x
      ∂(volume : Measure (ℝ × ℝ)).restrict
        (punctureLogPolarFundamentalStrip (R l))) =
    ∫ t, (∫ θ, stripFluxIntegrand order G u v l (t, θ)
      ∂volume.restrict (Ico 0 (2 * Real.pi)))
      ∂volume.restrict (Ioi (-Real.log (R l)))
  rw [← hm] at hi ⊢
  exact integral_prod _ hi

private theorem integral_Ico_physicalCylinderCutFluxDensity_eq
    {p : J → OpenPartialHomeomorph M ℂ} (u v : M → ℝ) (l : J) (t : ℝ) :
    (∫ θ in Ico 0 (2 * Real.pi),
        physicalCylinderCutFluxDensity (p := p) u v l t θ) =
      catenoidCutFlux (physicalCylinderReading p u l)
        (physicalCylinderReading p v l) t := by
  rw [catenoidCutFlux_physical_eq,
    intervalIntegral.integral_of_le (by positivity)]
  exact setIntegral_congr_set Ico_ae_eq_Ioc

private theorem inner_stripFluxIntegral_eq_cutFlux
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J) (t : ℝ) :
    (∫ θ in Ico 0 (2 * Real.pi),
        stripFluxIntegrand order G u v l (t, θ)) =
      deriv (radialCutoff G l) t *
        catenoidCutFlux (physicalCylinderReading p u.1 l)
          (physicalCylinderReading p v.1 l) t := by
  simp only [stripFluxIntegrand, Prod.fst, Prod.snd]
  rw [integral_const_mul,
    integral_Ico_physicalCylinderCutFluxDensity_eq u.1 v.1 l t]

theorem integral_stripFluxIntegrand_eq_coefficients
    {order : J → ℕ} {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (l : J) (horder : 1 ≤ order l) :
    (∫ x in punctureLogPolarFundamentalStrip (R l),
        stripFluxIntegrand order G u v l x) =
      -(2 * Real.pi *
        (dotProduct
            (principalCoefficientMap order G u l)
            (regularCoefficientMap order G v l) -
          dotProduct
            (regularCoefficientMap order G u l)
            (principalCoefficientMap order G v l))) := by
  let hu := u
  let hv := v
  let C := 2 * Real.pi *
    (dotProduct (principalCoefficientMap order G hu l)
        (regularCoefficientMap order G hv l) -
      dotProduct (regularCoefficientMap order G hu l)
        (principalCoefficientMap order G hv l))
  calc
    (∫ x in punctureLogPolarFundamentalStrip (R l),
        stripFluxIntegrand order G u v l x) =
        ∫ t in Ioi (-Real.log (R l)),
          ∫ θ in Ico 0 (2 * Real.pi),
            stripFluxIntegrand order G u v l (t, θ) :=
      integral_stripFluxIntegrand_eq_iterated order G u v l
    _ = ∫ t in Ioi (-Real.log (R l)), deriv (radialCutoff G l) t * C := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [inner_stripFluxIntegral_eq_cutFlux order G u v l t]
      change deriv (radialCutoff G l) t *
          catenoidCutFlux (physicalCylinderReading p hu.1 l)
            (physicalCylinderReading p hv.1 l) t = _
      rw [physicalCylinderCutFlux_eq_coefficients G hu hv l horder t ht]
    _ = -C := by
      rw [integral_mul_const, integral_Ioi_deriv_radialCutoff G l]
      ring
    _ = _ := by
      dsimp only [C, hu, hv]

/-- Complete formula for the physical cutoff-gradient contribution of one
genuine conformal end. The sign comes from the cutoff decreasing from one to
zero down the end. -/
theorem integral_physicalAntisymmetricDensity_end_eq_neg_coefficients
    {order : J → ℕ} {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G)
    (l : J) (horder : 1 ≤ order l) :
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
      -(2 * Real.pi *
        (dotProduct
            (principalCoefficientMap order G u l)
            (regularCoefficientMap order G v l) -
          dotProduct
            (regularCoefficientMap order G u l)
            (principalCoefficientMap order G v l))) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  rw [integral_physicalAntisymmetricDensity_end_eq_cutFluxDensity
    order G u v l]
  calc
    (∫ x in punctureLogPolarFundamentalStrip (R l),
        deriv (fun s : ℝ ↦
            cutoffReading G l (cylinderPunctureCoord s x.2)) x.1 *
          physicalCylinderCutFluxDensity (p := p) u.1 v.1 l x.1 x.2) =
        ∫ x in punctureLogPolarFundamentalStrip (R l),
          stripFluxIntegrand order G u v l x := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ico)
      intro x _
      unfold stripFluxIntegrand radialCutoff
      change deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s x.2)) x.1 * _ = _
      rw [deriv_cutoffReading_cylinder_longitudinal_eq G l x.1 x.2 0]
    _ = _ := integral_stripFluxIntegrand_eq_coefficients G u v l horder

end SteklovLean.ConformalEndCutoffFluxIntegral

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalEndCutoffFluxIntegral.integral_physicalAntisymmetricDensity_end_eq_neg_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalEndCutoffFluxIntegral.integral_physicalAntisymmetricDensity_end_eq_neg_coefficients
