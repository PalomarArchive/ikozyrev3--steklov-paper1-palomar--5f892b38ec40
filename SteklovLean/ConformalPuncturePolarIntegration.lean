module

public import SteklovLean.ConformalPunctureMeasureTransport
public import SteklovLean.QuotientCylinderChangeOfVariables

@[expose] public section

/-!
# Logarithmic-polar integration on a punctured disk

This file supplies the exact flat change of variables for the article's
puncture convention `z = exp (-t - iθ)`.  Its Jacobian is `exp (-2t)`.
The final complex measure identity is normalized against Mathlib's canonical
Lebesgue measure, so it composes directly with the genuine puncture-area
transport.
-/

noncomputable section

set_option linter.style.haveILetI false

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Real RealInnerProductSpace

namespace SteklovLean.ConformalPuncturePolarIntegration

open HuberOssermanBridge
open ConformalArticleAsymptoticExtraction
open ConformalPunctureMeasureTransport
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap

/-- The article's puncture coordinate in real Cartesian components. -/
def punctureLogPolarReal (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-p.1) * Real.cos p.2,
    -Real.exp (-p.1) * Real.sin p.2)

/-- Its explicit real differential. -/
def punctureLogPolarRealFDeriv (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-Real.exp (-p.1) * Real.cos p.2,
       -Real.exp (-p.1) * Real.sin p.2;
        Real.exp (-p.1) * Real.sin p.2,
       -Real.exp (-p.1) * Real.cos p.2]).toContinuousLinearMap

theorem hasFDerivAt_punctureLogPolarReal (p : ℝ × ℝ) :
    HasFDerivAt punctureLogPolarReal (punctureLogPolarRealFDeriv p) p := by
  unfold punctureLogPolarRealFDeriv punctureLogPolarReal
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (((Real.hasDerivAt_exp (-p.1)).comp_hasFDerivAt p
          hasFDerivAt_fst.neg).mul
        ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))
      (((Real.hasDerivAt_exp (-p.1)).comp_hasFDerivAt p
          hasFDerivAt_fst.neg).mul
        ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p
          hasFDerivAt_snd).neg) using 2 <;>
    simp [smul_smul, add_comm, mul_comm, neg_mul, smul_neg,
      neg_smul] <;>
    module

theorem det_punctureLogPolarRealFDeriv (p : ℝ × ℝ) :
    (punctureLogPolarRealFDeriv p).det = Real.exp (-2 * p.1) := by
  unfold punctureLogPolarRealFDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  rw [show -2 * p.1 = -p.1 + -p.1 by ring, Real.exp_add]
  nlinarith [Real.sin_sq_add_cos_sq p.2]

theorem complexOf_punctureLogPolarReal (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (punctureLogPolarReal p) =
      cylinderPunctureCoord p.1 p.2 := by
  unfold punctureLogPolarReal cylinderPunctureCoord
  rw [show -((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) =
    (-p.1 : ℂ) + (-p.2 : ℂ) * Complex.I by ring,
    Complex.exp_add_mul_I]
  simp [Complex.equivRealProdCLM_symm_apply]
  ring

/-- One injective half-open representative of the quotient cylinder over the
punctured disk of radius `R`. -/
def punctureLogPolarFundamentalStrip (R : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioi (-Real.log R) ×ˢ Set.Ico 0 (0 + 2 * Real.pi)

def punctureLogPolarCartesianDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {q | Complex.equivRealProdCLM.symm q ≠ 0 ∧
    ‖Complex.equivRealProdCLM.symm q‖ < R}

/-- The same punctured disk in the literal complex plane. -/
def punctureLogPolarComplexDisk (R : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ ‖z‖ < R}

theorem preimage_punctureLogPolarComplexDisk (R : ℝ) :
    Complex.measurableEquivRealProd.symm ⁻¹'
        punctureLogPolarComplexDisk R =
      punctureLogPolarCartesianDisk R := by
  ext q
  have heq : Complex.measurableEquivRealProd.symm q =
      Complex.equivRealProdCLM.symm q := by
    apply Complex.ext <;> rfl
  change (Complex.measurableEquivRealProd.symm q ≠ 0 ∧
      ‖Complex.measurableEquivRealProd.symm q‖ < R) ↔
    (Complex.equivRealProdCLM.symm q ≠ 0 ∧
      ‖Complex.equivRealProdCLM.symm q‖ < R)
  rw [heq]

theorem punctureLogPolarComplexDisk_eq_ball_diff (R : ℝ) :
    punctureLogPolarComplexDisk R = Metric.ball 0 R \ {0} := by
  ext z
  simp [punctureLogPolarComplexDisk, Metric.mem_ball, and_comm]

theorem injOn_punctureLogPolarReal_fundamentalStrip (R : ℝ) :
    InjOn punctureLogPolarReal (punctureLogPolarFundamentalStrip R) := by
  intro p hp q hq hpq
  have hc : cylinderPunctureCoord p.1 p.2 =
      cylinderPunctureCoord q.1 q.2 := by
    rw [← complexOf_punctureLogPolarReal,
      ← complexOf_punctureLogPolarReal, hpq]
  have hpair : (p.1, (p.2 : AddCircle (2 * Real.pi))) =
      (q.1, (q.2 : AddCircle (2 * Real.pi))) :=
    injective_cylinderPunctureCoordCircleUncurried (by
      change cylinderPunctureCoordCircle p.1
          (p.2 : AddCircle (2 * Real.pi)) =
        cylinderPunctureCoordCircle q.1
          (q.2 : AddCircle (2 * Real.pi))
      simpa only [cylinderPunctureCoordCircle_coe] using hc)
  have ht : p.1 = q.1 :=
    congrArg (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.1) hpair
  have hcircle : (p.2 : AddCircle (2 * Real.pi)) =
      (q.2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd hpair
  have hangle := congrArg
    (AddCircle.equivIco (2 * Real.pi) 0) hcircle
  have hpI : p.2 ∈ Set.Ico 0 (0 + 2 * Real.pi) := hp.2
  have hqI : q.2 ∈ Set.Ico 0 (0 + 2 * Real.pi) := hq.2
  have htheta : p.2 = q.2 := by
    simpa only [AddCircle.equivIco_coe_eq hpI,
      AddCircle.equivIco_coe_eq hqI] using congrArg Subtype.val hangle
  exact Prod.ext ht htheta

theorem image_punctureLogPolarReal_fundamentalStrip
    {R : ℝ} (hR : 0 < R) :
    punctureLogPolarReal '' punctureLogPolarFundamentalStrip R =
      punctureLogPolarCartesianDisk R := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Complex.equivRealProdCLM.symm (punctureLogPolarReal p) ≠ 0 ∧
      ‖Complex.equivRealProdCLM.symm (punctureLogPolarReal p)‖ < R
    rw [complexOf_punctureLogPolarReal]
    constructor
    · exact cylinderPunctureCoord_ne_zero p.1 p.2
    · rw [norm_cylinderPunctureCoord]
      have ht : -Real.log R < p.1 := hp.1
      have hexp : Real.exp (-p.1) < Real.exp (Real.log R) :=
        Real.exp_lt_exp.mpr (by linarith)
      rwa [Real.exp_log hR] at hexp
  · intro hq
    let z : ℂ := Complex.equivRealProdCLM.symm q
    have hzrange : z ∈ Set.range
        (fun p : Set.Ioi (-Real.log R) × AddCircle (2 * Real.pi) ↦
          cylinderPunctureCoordCircle p.1.1 p.2) := by
      rw [range_cylinderPunctureCoordCircleUncurried_Ioi_of]
      constructor
      · exact hq.1
      · simpa [Real.exp_neg, Real.exp_log hR] using hq.2
    obtain ⟨p, hp⟩ := hzrange
    let θ : Set.Ico 0 (0 + 2 * Real.pi) :=
      AddCircle.equivIco (2 * Real.pi) 0 p.2
    refine ⟨(p.1.1, (θ : ℝ)), ⟨p.1.2, θ.2⟩, ?_⟩
    apply Complex.equivRealProdCLM.symm.injective
    rw [complexOf_punctureLogPolarReal]
    change cylinderPunctureCoord p.1.1 (θ : ℝ) = z
    rw [← cylinderPunctureCoordCircle_coe, AddCircle.coe_equivIco]
    exact hp

/-- Exact flat logarithmic-polar change of variables for a punctured disk. -/
theorem map_punctureLogPolarReal_withDensity_exp_neg_two
    {R : ℝ} (hR : 0 < R) :
    Measure.map punctureLogPolarReal
        ((volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (-2 * p.1)))) =
      volume.restrict (punctureLogPolarCartesianDisk R) := by
  rw [← image_punctureLogPolarReal_fundamentalStrip hR]
  have h := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (f := punctureLogPolarReal) (f' := punctureLogPolarRealFDeriv)
    (s := punctureLogPolarFundamentalStrip R)
    (volume : Measure (ℝ × ℝ))
    (measurableSet_Ioi.prod measurableSet_Ico).nullMeasurableSet
    (fun p _ ↦ (hasFDerivAt_punctureLogPolarReal p).hasFDerivWithinAt)
    (injOn_punctureLogPolarReal_fundamentalStrip R)
  simpa only [det_punctureLogPolarRealFDeriv,
    abs_of_pos (Real.exp_pos _)] using h

/-- Complex form of logarithmic-polar area transport.  It uses the exact
puncture convention of the article and the canonical normalization of
Lebesgue measure on `ℂ`. -/
theorem map_cylinderPunctureCoord_withDensity_exp_neg_two
    {R : ℝ} (hR : 0 < R) :
    Measure.map (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2)
        ((volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (-2 * p.1)))) =
      volume.restrict (punctureLogPolarComplexDisk R) := by
  let μ := (volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp (-2 * p.1)))
  have hf : Measurable punctureLogPolarReal :=
    (continuous_iff_continuousAt.mpr
      (fun p ↦ (hasFDerivAt_punctureLogPolarReal p).continuousAt)).measurable
  have hD : MeasurableSet (punctureLogPolarComplexDisk R) := by
    unfold punctureLogPolarComplexDisk
    exact (measurableSet_singleton (0 : ℂ)).compl.inter
      (measurableSet_lt measurable_norm measurable_const)
  have he := Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage hD
  rw [preimage_punctureLogPolarComplexDisk] at he
  calc
    Measure.map (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2) μ =
        Measure.map Complex.measurableEquivRealProd.symm
          (Measure.map punctureLogPolarReal μ) := by
      rw [Measure.map_map Complex.measurableEquivRealProd.symm.measurable hf]
      congr 1
      funext p
      rw [← complexOf_punctureLogPolarReal]
      apply Complex.ext <;> rfl
    _ = Measure.map Complex.measurableEquivRealProd.symm
        (volume.restrict (punctureLogPolarCartesianDisk R)) := by
      rw [map_punctureLogPolarReal_withDensity_exp_neg_two hR]
    _ = volume.restrict (punctureLogPolarComplexDisk R) := he.map_eq

/-- Integral form of the exact puncture-polar change of variables. -/
theorem lintegral_cylinderPunctureCoord
    {R : ℝ} (hR : 0 < R) {h : ℂ → ENNReal} (hh : Measurable h) :
    ∫⁻ p, h (cylinderPunctureCoord p.1 p.2)
        ∂((volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (-2 * p.1)))) =
      ∫⁻ z in punctureLogPolarComplexDisk R, h z := by
  let μ := (volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp (-2 * p.1)))
  let f : ℝ × ℝ → ℂ := fun p ↦ cylinderPunctureCoord p.1 p.2
  have hf : Measurable f := by
    have hr : Measurable punctureLogPolarReal :=
      (continuous_iff_continuousAt.mpr
        (fun p ↦ (hasFDerivAt_punctureLogPolarReal p).continuousAt)).measurable
    have he : Measurable Complex.measurableEquivRealProd.symm :=
      Complex.measurableEquivRealProd.symm.measurable
    rw [show f = Complex.measurableEquivRealProd.symm ∘
        punctureLogPolarReal by
      funext p
      change cylinderPunctureCoord p.1 p.2 =
        Complex.measurableEquivRealProd.symm (punctureLogPolarReal p)
      rw [← complexOf_punctureLogPolarReal]
      apply Complex.ext <;> rfl]
    exact he.comp hr
  calc
    ∫⁻ p, h (f p) ∂μ = ∫⁻ z, h z ∂Measure.map f μ :=
      (lintegral_map' hh.aemeasurable hf.aemeasurable).symm
    _ = ∫⁻ z, h z ∂(volume.restrict
        (punctureLogPolarComplexDisk R)) := by
      rw [map_cylinderPunctureCoord_withDensity_exp_neg_two hR]
    _ = ∫⁻ z in punctureLogPolarComplexDisk R, h z := rfl

/-- Expanded integral formula with the Jacobian displayed against product
Lebesgue measure on the fundamental strip. -/
theorem lintegral_punctureLogPolar
    {R : ℝ} (hR : 0 < R) {h : ℂ → ENNReal} (hh : Measurable h) :
    ∫⁻ z in punctureLogPolarComplexDisk R, h z =
      ∫⁻ p in punctureLogPolarFundamentalStrip R,
        h (cylinderPunctureCoord p.1 p.2) *
          ENNReal.ofReal (Real.exp (-2 * p.1)) := by
  have hd : Measurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-2 * p.1))) := by
    fun_prop
  have hc : Measurable
      (fun p : ℝ × ℝ ↦ h (cylinderPunctureCoord p.1 p.2)) := by
    have hr : Measurable punctureLogPolarReal :=
      (continuous_iff_continuousAt.mpr
        (fun p ↦ (hasFDerivAt_punctureLogPolarReal p).continuousAt)).measurable
    have hp : Measurable
        (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2) =
          Complex.measurableEquivRealProd.symm ∘ punctureLogPolarReal by
        funext p
        change cylinderPunctureCoord p.1 p.2 =
          Complex.measurableEquivRealProd.symm (punctureLogPolarReal p)
        rw [← complexOf_punctureLogPolarReal]
        apply Complex.ext <;> rfl]
      exact Complex.measurableEquivRealProd.symm.measurable.comp hr
    exact hh.comp hp
  have hpolar := lintegral_cylinderPunctureCoord hR hh
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hc] at hpolar
  simpa only [Pi.mul_apply, mul_comm] using hpolar.symm

/-- Signed Bochner-integral form of the puncture-polar formula. -/
theorem integral_punctureLogPolar
    {R : ℝ} (hR : 0 < R) {h : ℂ → ℝ} (hh : StronglyMeasurable h) :
    ∫ z in punctureLogPolarComplexDisk R, h z =
      ∫ x in punctureLogPolarFundamentalStrip R,
        h (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) := by
  let μ := (volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
    (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x.1)))
  let f : ℝ × ℝ → ℂ := fun x ↦ cylinderPunctureCoord x.1 x.2
  have hf : Measurable f := by
    have hr : Measurable punctureLogPolarReal :=
      (continuous_iff_continuousAt.mpr
        (fun x ↦ (hasFDerivAt_punctureLogPolarReal x).continuousAt)).measurable
    rw [show f = Complex.measurableEquivRealProd.symm ∘
        punctureLogPolarReal by
      funext x
      change cylinderPunctureCoord x.1 x.2 =
        Complex.measurableEquivRealProd.symm (punctureLogPolarReal x)
      rw [← complexOf_punctureLogPolarReal]
      apply Complex.ext <;> rfl]
    exact Complex.measurableEquivRealProd.symm.measurable.comp hr
  have hd : Measurable
      (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x.1))) := by
    fun_prop
  have hdtop : ∀ᵐ x : ℝ × ℝ
      ∂(volume.restrict (punctureLogPolarFundamentalStrip R)),
      ENNReal.ofReal (Real.exp (-2 * x.1)) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  calc
    ∫ z in punctureLogPolarComplexDisk R, h z =
        ∫ z, h z ∂Measure.map f μ := by
      rw [map_cylinderPunctureCoord_withDensity_exp_neg_two hR]
    _ = ∫ x, h (f x) ∂μ :=
      integral_map_of_stronglyMeasurable hf hh
    _ = ∫ x in punctureLogPolarFundamentalStrip R,
        (ENNReal.ofReal (Real.exp (-2 * x.1))).toReal • h (f x) := by
      change ∫ x, h (f x)
          ∂((volume.restrict (punctureLogPolarFundamentalStrip R)).withDensity
            (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x.1)))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
    _ = ∫ x in punctureLogPolarFundamentalStrip R,
        h (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) := by
      apply setIntegral_congr_fun
        (measurableSet_Ioi.prod measurableSet_Ico)
      intro x _
      simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
      exact mul_comm _ _

/-- The physical Riemannian area integral on one genuine end, written on
the article's logarithmic cylinder.  This is the direct composition of the
global puncture-chart transport and the flat polar formula above. -/
theorem lintegral_punctureSource_eq_logPolarDensity
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (h : ℂ → ENNReal) (hh : Measurable h) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        ConformalPunctureMeasureTransport.Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∫⁻ q in (p l).source, h (p l q)
        ∂(riemannianMeasure (M := M) (𝓡∂ 2)
          (volume : Measure ConformalPunctureMeasureTransport.Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫⁻ x in punctureLogPolarFundamentalStrip (R l),
        (h (cylinderPunctureCoord x.1 x.2) *
          complexPunctureDensity G l
            (cylinderPunctureCoord x.1 x.2)) *
          ENNReal.ofReal (Real.exp (-2 * x.1)) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle
      ConformalPunctureMeasureTransport.Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hR : 0 < R l := G.standing.radius_pos l
  have htarget : (p l).target = punctureLogPolarComplexDisk (R l) := by
    rw [G.standing.target_eq l, punctureLogPolarComplexDisk_eq_ball_diff]
  have hD : MeasurableSet (punctureLogPolarComplexDisk (R l)) := by
    rw [punctureLogPolarComplexDisk_eq_ball_diff]
    exact Metric.isOpen_ball.measurableSet.diff
      (measurableSet_singleton (0 : ℂ))
  let k : ℂ → ENNReal := fun z ↦ h z * complexPunctureDensity G l z
  have hk : Measurable k :=
    hh.mul (measurable_complexPunctureDensity G l)
  calc
    ∫⁻ q in (p l).source, h (p l q)
        ∂(riemannianMeasure (M := M) (𝓡∂ 2)
          (volume : Measure ConformalPunctureMeasureTransport.Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫⁻ z in (p l).target,
        h z * ENNReal.ofReal (G.factor l z) ∂(volume : Measure ℂ) :=
      lintegral_punctureSource_eq_complex G l h hh
    _ = ∫⁻ z in punctureLogPolarComplexDisk (R l), k z := by
      rw [htarget]
      apply setLIntegral_congr_fun hD
      intro z hz
      unfold k complexPunctureDensity
      have hzt : z ∈ (p l).target := by
        rw [htarget]
        exact hz
      simp only [hzt, ite_true]
    _ = ∫⁻ x in punctureLogPolarFundamentalStrip (R l),
        k (cylinderPunctureCoord x.1 x.2) *
          ENNReal.ofReal (Real.exp (-2 * x.1)) :=
      lintegral_punctureLogPolar hR hk
    _ = _ := rfl

/-- Signed form of the physical end transport.  The conformal density is
kept as its measurable zero extension, which is exactly the genuine factor
at every cylinder point in the fundamental strip. -/
theorem integral_punctureSource_eq_logPolarDensity
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (h : ℂ → ℝ)
    (hh : StronglyMeasurable h) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle
        ConformalPunctureMeasureTransport.Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∫ q in (p l).source, h (p l q)
        ∂(riemannianMeasure (M := M) (𝓡∂ 2)
          (volume : Measure ConformalPunctureMeasureTransport.Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫ x in punctureLogPolarFundamentalStrip (R l),
        (complexPunctureDensity G l
            (cylinderPunctureCoord x.1 x.2)).toReal *
          h (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle
      ConformalPunctureMeasureTransport.Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μM := riemannianMeasure (M := M) (𝓡∂ 2)
    (volume : Measure ConformalPunctureMeasureTransport.Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let μS := μM.restrict (p l).source
  have hsource : MeasurableSet (p l).source :=
    (p l).open_source.measurableSet
  have htarget : MeasurableSet (p l).target :=
    (p l).open_target.measurableSet
  have hread : Measurable (measurableComplexPunctureRead (p l)) :=
    measurable_measurableComplexPunctureRead (p l)
  have hR : 0 < R l := G.standing.radius_pos l
  have htargetEq : (p l).target = punctureLogPolarComplexDisk (R l) := by
    rw [G.standing.target_eq l, punctureLogPolarComplexDisk_eq_ball_diff]
  let k : ℂ → ℝ := fun z ↦ (complexPunctureDensity G l z).toReal * h z
  have hk : StronglyMeasurable k :=
    (measurable_complexPunctureDensity G l).ennreal_toReal.stronglyMeasurable.mul hh
  have hdtop : ∀ᵐ z : ℂ ∂(volume.restrict (p l).target),
      complexPunctureDensity G l z < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall (fun z ↦ by
      unfold complexPunctureDensity
      split <;> simp)
  calc
    ∫ q in (p l).source, h (p l q) ∂μM =
        ∫ q, h (measurableComplexPunctureRead (p l) q) ∂μS := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hsource] with q hq
      rw [measurableComplexPunctureRead_eq (p l) hq]
    _ = ∫ z, h z ∂Measure.map
        (measurableComplexPunctureRead (p l)) μS := by
      exact (integral_map hread.aemeasurable hh.aestronglyMeasurable).symm
    _ = ∫ z, h z ∂((volume.withDensity
        (complexPunctureDensity G l)).restrict (p l).target) := by
      rw [map_riemannianMeasure_restrict_punctureSource_complex G l]
    _ = ∫ z in (p l).target, k z := by
      rw [restrict_withDensity htarget]
      change ∫ z, h z ∂((volume.restrict (p l).target).withDensity
          (complexPunctureDensity G l)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_complexPunctureDensity G l) hdtop]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z ↦ by
        simp only [k, smul_eq_mul, mul_comm])
    _ = ∫ z in punctureLogPolarComplexDisk (R l), k z := by
      rw [← htargetEq]
    _ = ∫ x in punctureLogPolarFundamentalStrip (R l),
        k (cylinderPunctureCoord x.1 x.2) * Real.exp (-2 * x.1) :=
      integral_punctureLogPolar hR hk
    _ = _ := rfl

end SteklovLean.ConformalPuncturePolarIntegration

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.map_punctureLogPolarReal_withDensity_exp_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.map_punctureLogPolarReal_withDensity_exp_neg_two

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.lintegral_cylinderPunctureCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.lintegral_cylinderPunctureCoord

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.lintegral_punctureLogPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.lintegral_punctureLogPolar

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.integral_punctureLogPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.integral_punctureLogPolar

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.lintegral_punctureSource_eq_logPolarDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.lintegral_punctureSource_eq_logPolarDensity

/-- info: 'SteklovLean.ConformalPuncturePolarIntegration.integral_punctureSource_eq_logPolarDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPuncturePolarIntegration.integral_punctureSource_eq_logPolarDensity
