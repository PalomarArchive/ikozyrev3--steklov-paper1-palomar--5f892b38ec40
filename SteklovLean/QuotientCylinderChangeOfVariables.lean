module

public import SteklovLean.GraphInducedAreaBridge
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open scoped ENNReal Real
open MeasureTheory Set Real

namespace SteklovLean.QuotientCylinderChangeOfVariables

open SteklovLean.HuberOssermanBridge

noncomputable def logPolarReal (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2)

noncomputable def logPolarRealFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.exp p.1 * Real.cos p.2, -Real.exp p.1 * Real.sin p.2;
       Real.exp p.1 * Real.sin p.2,  Real.exp p.1 * Real.cos p.2]).toContinuousLinearMap

theorem hasFDerivAt_logPolarReal (p : ℝ × ℝ) :
    HasFDerivAt logPolarReal (logPolarRealFDeriv p) p := by
  unfold logPolarRealFDeriv logPolarReal
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasDerivAt_exp p.1 |>.comp_hasFDerivAt p hasFDerivAt_fst |>.mul
        ((hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd))
      (hasDerivAt_exp p.1 |>.comp_hasFDerivAt p hasFDerivAt_fst |>.mul
        ((hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd)) using 2 <;>
  simp [smul_smul, add_comm, mul_comm, neg_mul, smul_neg,
    neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem det_logPolarRealFDeriv (p : ℝ × ℝ) :
    (logPolarRealFDeriv p).det = Real.exp (2 * p.1) := by
  unfold logPolarRealFDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, sub_neg_eq_add]
  rw [show 2 * p.1 = p.1 + p.1 by ring, Real.exp_add]
  nlinarith [Real.sin_sq_add_cos_sq p.2]

theorem complexOf_logPolarReal (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (logPolarReal p) =
      cylinderPoleCoordUncurried p := by
  unfold cylinderPoleCoordUncurried cylinderPoleCoord
  rw [show (p.1 : ℂ) + Complex.I * (p.2 : ℂ) =
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by ring,
    Complex.exp_add_mul_I]
  simp [logPolarReal,
    Complex.equivRealProdCLM_symm_apply]
  ring

def logPolarFundamentalStrip (R : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioi (Real.log R) ×ˢ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)

theorem injOn_logPolarReal_fundamentalStrip (R : ℝ) :
    Set.InjOn logPolarReal (logPolarFundamentalStrip R) := by
  intro p hp q hq hpq
  have hc : cylinderPoleCoordUncurried p = cylinderPoleCoordUncurried q := by
    rw [← complexOf_logPolarReal, ← complexOf_logPolarReal, hpq]
  have hpair : (p.1, (p.2 : AddCircle (2 * Real.pi))) =
      (q.1, (q.2 : AddCircle (2 * Real.pi))) :=
    injective_cylinderPoleCoordCircleUncurried (by
      change cylinderPoleCoordCircle p.1 (p.2 : AddCircle (2 * Real.pi)) =
        cylinderPoleCoordCircle q.1 (q.2 : AddCircle (2 * Real.pi))
      change cylinderPoleCoord p.1 p.2 = cylinderPoleCoord q.1 q.2 at hc
      simpa only [cylinderPoleCoordCircle_coe] using hc)
  have ht : p.1 = q.1 :=
    congrArg (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.1) hpair
  have hcircle : (p.2 : AddCircle (2 * Real.pi)) =
      (q.2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd hpair
  have hangle := congrArg (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)) hcircle
  have hpI : p.2 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    exact hp.2
  have hqI : q.2 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    exact hq.2
  have htheta : p.2 = q.2 := by
    simpa only [AddCircle.equivIoc_coe_eq hpI,
      AddCircle.equivIoc_coe_eq hqI] using congrArg Subtype.val hangle
  exact Prod.ext ht htheta

def logPolarCartesianExterior (R : ℝ) : Set (ℝ × ℝ) :=
  {q | R < ‖Complex.equivRealProdCLM.symm q‖}

theorem image_logPolarReal_fundamentalStrip {R : ℝ} (hR : 0 < R) :
    logPolarReal '' logPolarFundamentalStrip R = logPolarCartesianExterior R := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change R < ‖Complex.equivRealProdCLM.symm (logPolarReal p)‖
    rw [complexOf_logPolarReal, cylinderPoleCoordUncurried,
      norm_cylinderPoleCoord]
    calc
      R = Real.exp (Real.log R) := (Real.exp_log hR).symm
      _ < Real.exp p.1 := Real.exp_lt_exp.mpr hp.1
  · intro hq
    let z : ℂ := Complex.equivRealProdCLM.symm q
    have hz : Real.exp (Real.log R) < ‖z‖ := by
      rw [Real.exp_log hR]
      exact hq
    have hzrange : z ∈ Set.range
        (cylinderPoleCoordCircleUncurried_Ioi (Real.log R)) := by
      rw [range_cylinderPoleCoordCircleUncurried_Ioi_of]
      exact hz
    obtain ⟨p, hp⟩ := hzrange
    let θ : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      AddCircle.equivIoc (2 * Real.pi) (-Real.pi) p.2
    refine ⟨(p.1.1, (θ : ℝ)), ⟨p.1.2, θ.2⟩, ?_⟩
    apply Complex.equivRealProdCLM.symm.injective
    rw [complexOf_logPolarReal]
    change cylinderPoleCoord p.1.1 (θ : ℝ) = z
    rw [← cylinderPoleCoordCircle_coe,
      AddCircle.coe_equivIoc]
    exact hp

/-- Exact raw logarithmic-polar change of variables on one half-open fundamental strip. -/
theorem map_logPolarReal_withDensity_exp_two {R : ℝ} (hR : 0 < R) :
    Measure.map logPolarReal
        ((volume.restrict (logPolarFundamentalStrip R)).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (2 * p.1)))) =
      volume.restrict (logPolarCartesianExterior R) := by
  rw [← image_logPolarReal_fundamentalStrip hR]
  have h := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (f := logPolarReal) (f' := logPolarRealFDeriv)
    (s := logPolarFundamentalStrip R) (volume : Measure (ℝ × ℝ))
    (measurableSet_Ioi.prod measurableSet_Ioc).nullMeasurableSet
    (fun p _ ↦ (hasFDerivAt_logPolarReal p).hasFDerivWithinAt)
    (injOn_logPolarReal_fundamentalStrip R)
  simpa only [det_logPolarRealFDeriv, abs_of_pos (Real.exp_pos _)] using h

noncomputable def fundamentalRepresentative {R : ℝ} :
    HuberOssermanGraphCarrier.exteriorCylinderDomain R → ℝ × ℝ :=
  fun p ↦ (p.1.1,
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) p.2 : ℝ))

noncomputable def exteriorCylinderNaturalProductMeasure (R : ℝ) :
    Measure (HuberOssermanGraphCarrier.exteriorCylinderDomain R) :=
  (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume).prod volume

/-- Choosing the half-open representative of the quotient angle preserves the natural
circle-volume product measure and produces restricted Lebesgue measure on the strip. -/
theorem measurePreserving_fundamentalRepresentative (R : ℝ) :
    MeasurePreserving (fundamentalRepresentative (R := R))
      (exteriorCylinderNaturalProductMeasure R)
      (volume.restrict (logPolarFundamentalStrip R)) := by
  letI : IsFiniteMeasureOnCompacts
      (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  letI : LocallyCompactSpace (Set.Ioi (Real.log R)) :=
    isOpen_Ioi.locallyCompactSpace
  have hloc : IsLocallyClosed
      (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) := by
    refine ⟨Set.Ioi (-Real.pi), Set.Iic (-Real.pi + 2 * Real.pi),
      isOpen_Ioi, isClosed_Iic, ?_⟩
    ext x
    simp
  letI : LocallyCompactSpace
      (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) :=
    hloc.locallyCompactSpace
  letI : IsFiniteMeasureOnCompacts
      (Measure.comap (fun t : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) ↦
        (t : ℝ)) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc)
  have hangle := AddCircle.measurePreserving_equivIoc
    (T := 2 * Real.pi) (a := -Real.pi)
  have hprod := (MeasurePreserving.id
    (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume)).prod hangle
  have hcoe :=
    (measurePreserving_subtype_coe (μa := volume)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (Real.log R)))).prod
    (measurePreserving_subtype_coe (μa := volume)
      (measurableSet_Ioc : MeasurableSet
        (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))))
  have hcomp := hcoe.comp hprod
  have hfun : fundamentalRepresentative (R := R) =
      (Prod.map ((↑) : Set.Ioi (Real.log R) → ℝ)
        ((↑) : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ)) ∘
      Prod.map id (AddCircle.equivIoc (2 * Real.pi) (-Real.pi)) := by
    funext p
    rfl
  rw [hfun]
  rw [logPolarFundamentalStrip, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hcomp

theorem map_withDensity_comp_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β}
    (hf : MeasurePreserving f μ ν) {g : β → ENNReal} (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = ν.withDensity g := by
  refine Measure.ext_of_lintegral _ (fun φ hφ ↦ ?_)
  rw [lintegral_map' hφ.aemeasurable
    (hf.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _))]
  change (∫⁻ a : α, (φ ∘ f) a ∂μ.withDensity (g ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hg.comp hf.measurable)
      (hφ.comp hf.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hg hφ]
  simpa only [Function.comp_apply, Pi.mul_apply] using hf.lintegral_comp (hg.mul hφ)

noncomputable def naturalLogPolarAreaMeasure (R : ℝ) :
    Measure (HuberOssermanGraphCarrier.exteriorCylinderDomain R) :=
  (exteriorCylinderNaturalProductMeasure R).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp (2 * (p.1 : ℝ))))

noncomputable def quotientLogPolarAreaMeasure (R : ℝ) :
    Measure (HuberOssermanGraphCarrier.exteriorCylinderDomain R) :=
  ENNReal.ofReal (2 * Real.pi) •
    HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure R

theorem exteriorCylinderNaturalProductMeasure_eq_two_pi_smul (R : ℝ) :
    exteriorCylinderNaturalProductMeasure R =
      ENNReal.ofReal (2 * Real.pi) •
        HuberOssermanGraphCarrier.exteriorCylinderProductMeasure R := by
  unfold exteriorCylinderNaturalProductMeasure
    HuberOssermanGraphCarrier.exteriorCylinderProductMeasure
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.prod_smul_right]

theorem naturalLogPolarAreaMeasure_eq_quotientLogPolarAreaMeasure (R : ℝ) :
    naturalLogPolarAreaMeasure R = quotientLogPolarAreaMeasure R := by
  rw [naturalLogPolarAreaMeasure, quotientLogPolarAreaMeasure,
    exteriorCylinderNaturalProductMeasure_eq_two_pi_smul,
    withDensity_smul_measure]
  rfl

theorem map_fundamentalRepresentative_naturalLogPolarAreaMeasure (R : ℝ) :
    Measure.map (fundamentalRepresentative (R := R))
        (naturalLogPolarAreaMeasure R) =
      (volume.restrict (logPolarFundamentalStrip R)).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (2 * p.1))) := by
  have h := map_withDensity_comp_of_measurePreserving
    (measurePreserving_fundamentalRepresentative R)
    (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (2 * p.1)))
    (by fun_prop)
  have hfactor :
      ((fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (2 * p.1))) ∘
        fundamentalRepresentative (R := R)) =
      (fun p ↦ ENNReal.ofReal (Real.exp (2 * (p.1 : ℝ)))) := by
    funext p
    rfl
  rw [naturalLogPolarAreaMeasure, ← hfactor]
  exact h

theorem logPolarReal_comp_fundamentalRepresentative {R : ℝ} :
    logPolarReal ∘ fundamentalRepresentative (R := R) =
      fun p ↦ Complex.equivRealProdCLM
        (cylinderPoleCoordCircle (p.1 : ℝ) p.2) := by
  funext p
  apply Complex.equivRealProdCLM.symm.injective
  simp only [Function.comp_apply]
  rw [complexOf_logPolarReal]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  change cylinderPoleCoord (p.1 : ℝ)
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) p.2 : ℝ) =
    cylinderPoleCoordCircle (p.1 : ℝ) p.2
  rw [← cylinderPoleCoordCircle_coe, AddCircle.coe_equivIoc]

theorem map_quotient_logPolarReal_eq_cartesianExterior {R : ℝ} (hR : 0 < R) :
    Measure.map (logPolarReal ∘ fundamentalRepresentative (R := R))
        (quotientLogPolarAreaMeasure R) =
      volume.restrict (logPolarCartesianExterior R) := by
  rw [← naturalLogPolarAreaMeasure_eq_quotientLogPolarAreaMeasure,
    ← map_logPolarReal_withDensity_exp_two hR,
    ← map_fundamentalRepresentative_naturalLogPolarAreaMeasure]
  rw [Measure.map_map]
  · exact (continuous_iff_continuousAt.mpr
      (fun p ↦ (hasFDerivAt_logPolarReal p).continuousAt)).measurable
  · exact (measurePreserving_fundamentalRepresentative R).measurable

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

def graphBaseExterior (R : ℝ) : Set GraphBase := {x | R < ‖x‖}

theorem norm_complexOf_ofLp (x : GraphBase) :
    ‖Complex.equivRealProdCLM.symm (WithLp.ofLp x)‖ = ‖x‖ := by
  rw [Complex.norm_def, WithLp.prod_norm_eq_of_L2]
  congr 1
  simp [Complex.normSq, Complex.equivRealProdCLM_symm_apply]
  ring

theorem image_toLp_logPolarCartesianExterior (R : ℝ) :
    WithLp.toLp 2 '' logPolarCartesianExterior R = graphBaseExterior R := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    change R < ‖WithLp.toLp 2 q‖
    change R < ‖Complex.equivRealProdCLM.symm q‖ at hq
    have hnorm := norm_complexOf_ofLp (WithLp.toLp 2 q)
    rw [WithLp.ofLp_toLp] at hnorm
    rw [← hnorm]
    exact hq
  · intro hx
    refine ⟨WithLp.ofLp x, ?_, WithLp.toLp_ofLp 2 x⟩
    change R < ‖Complex.equivRealProdCLM.symm (WithLp.ofLp x)‖
    rw [norm_complexOf_ofLp]
    exact hx

theorem measurePreserving_quotientPole_to_graphBaseExterior
    {R : ℝ} (hR : 0 < R) :
    MeasurePreserving
      (WithLp.toLp 2 ∘ logPolarReal ∘ fundamentalRepresentative (R := R))
      (quotientLogPolarAreaMeasure R)
      (volume.restrict (graphBaseExterior R)) := by
  have hraw : MeasurePreserving
      (logPolarReal ∘ fundamentalRepresentative (R := R))
      (quotientLogPolarAreaMeasure R)
      (volume.restrict (logPolarCartesianExterior R)) :=
    ⟨(continuous_iff_continuousAt.mpr
        (fun p ↦ (hasFDerivAt_logPolarReal p).continuousAt)).measurable.comp
        (measurePreserving_fundamentalRepresentative R).measurable,
      map_quotient_logPolarReal_eq_cartesianExterior hR⟩
  have hto := (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ)).restrict_image_emb
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding
    (logPolarCartesianExterior R)
  rw [image_toLp_logPolarCartesianExterior] at hto
  exact hto.comp hraw

theorem quotientPole_to_graphBaseExterior_eq_exteriorBaseCylinderMap
    {R : ℝ} (hR : 0 < R) :
    (WithLp.toLp 2 ∘ logPolarReal ∘ fundamentalRepresentative (R := R)) =
      fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase) := by
  funext p
  simp only [Function.comp_apply]
  have hp := congrFun (logPolarReal_comp_fundamentalRepresentative (R := R)) p
  change logPolarReal (fundamentalRepresentative p) = _ at hp
  rw [hp]
  rfl

theorem map_exteriorBaseCylinderMap_quotientLogPolarAreaMeasure
    {R : ℝ} (hR : 0 < R) :
    Measure.map
        (fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))
        (quotientLogPolarAreaMeasure R) =
      volume.restrict (graphBaseExterior R) := by
  rw [← quotientPole_to_graphBaseExterior_eq_exteriorBaseCylinderMap hR]
  exact (measurePreserving_quotientPole_to_graphBaseExterior hR).map_eq

/-- Integral-form normalization test.  Since `quotientLogPolarAreaMeasure` is definitionally
`ofReal (2π)` times the model measure built with probability Haar, this checks the direction of
the coefficient against every nonnegative measurable Cartesian test function. -/
theorem lintegral_quotientLogPolarAreaMeasure_test
    {R : ℝ} (hR : 0 < R) {g : GraphBase → ENNReal} (hg : Measurable g) :
    ∫⁻ p, g (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)
      ∂(quotientLogPolarAreaMeasure R) =
      ∫⁻ x in graphBaseExterior R, g x := by
  calc
    _ = ∫⁻ p, g ((WithLp.toLp 2 ∘ logPolarReal ∘
          fundamentalRepresentative (R := R)) p)
          ∂(quotientLogPolarAreaMeasure R) := by
      apply lintegral_congr
      intro p
      exact congrArg g (congrFun
        (quotientPole_to_graphBaseExterior_eq_exteriorBaseCylinderMap hR) p).symm
    _ = _ := (measurePreserving_quotientPole_to_graphBaseExterior hR).lintegral_comp hg

open SteklovLean.RegularEndGraph
open SteklovLean.GraphInducedAreaBridge

noncomputable def quotientLiteralGraphAreaMeasure {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) :
    Measure (HuberOssermanGraphCarrier.exteriorCylinderDomain R) :=
  ENNReal.ofReal (2 * Real.pi) •
    literalGraphCylinderNormalizedAreaMeasure hR f

theorem quotientLogPolarAreaMeasure_withDensity_graph_eq_literal
    {R : ℝ} (hR : 0 < R) {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    (quotientLogPolarAreaMeasure R).withDensity (fun p ↦
        (graphCartesianCoordinateAreaDensityNNReal f
          (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase) : ENNReal)) =
      quotientLiteralGraphAreaMeasure hR f := by
  rw [quotientLogPolarAreaMeasure, quotientLiteralGraphAreaMeasure,
    withDensity_smul_measure]
  congr 1
  unfold HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure
    literalGraphCylinderNormalizedAreaMeasure
  rw [← withDensity_mul]
  · congr 1
    funext p
    rw [Pi.mul_apply]
    change ENNReal.ofReal (Real.exp (2 * (p.1 : ℝ))) *
        (Real.toNNReal (graphCartesianCoordinateAreaDensity f
          (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)) : ENNReal) =
      (Real.toNNReal (literalGraphCylinderNormalizedAreaFactor hR f p) : ENNReal)
    rw [literalGraphCylinderNormalizedAreaFactor]
    have hd : 0 ≤ graphCartesianCoordinateAreaDensity f
        (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase) := by
      unfold graphCartesianCoordinateAreaDensity
      positivity
    calc
      ENNReal.ofReal (Real.exp (2 * (p.1 : ℝ))) *
          (Real.toNNReal (graphCartesianCoordinateAreaDensity f
            (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)) : ENNReal) =
        (Real.toNNReal (Real.exp (2 * (p.1 : ℝ))) : ENNReal) *
          (Real.toNNReal (graphCartesianCoordinateAreaDensity f
            (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)) : ENNReal) := by
            congr 1
      _ = ((Real.toNNReal (Real.exp (2 * (p.1 : ℝ))) *
          Real.toNNReal (graphCartesianCoordinateAreaDensity f
            (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))) : NNReal) := by
            norm_cast
      _ = (Real.toNNReal (Real.exp (2 * (p.1 : ℝ)) *
          graphCartesianCoordinateAreaDensity f
            (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)) : NNReal) := by
            rw [Real.toNNReal_mul (Real.exp_nonneg _)]
  · fun_prop
  · exact (continuous_graphCartesianCoordinateAreaDensityNNReal hf).measurable.coe_nnreal_ennreal.comp
      (continuous_subtype_val.comp
        (HuberOssermanGraphCarrier.continuous_exteriorBaseCylinderMap hR)).measurable

/-- The correctly normalized literal cylinder graph-area measure pushes forward to the exact
Cartesian graph coordinate-area measure on the exterior base. -/
theorem map_exteriorBaseCylinderMap_quotientLiteralGraphAreaMeasure
    {R : ℝ} (hR : 0 < R) {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    Measure.map
        (fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))
        (quotientLiteralGraphAreaMeasure hR f) =
      (graphCartesianCoordinateAreaMeasure f).restrict (graphBaseExterior R) := by
  have hbase : MeasurePreserving
      (fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))
      (quotientLogPolarAreaMeasure R)
      (volume.restrict (graphBaseExterior R)) := by
    rw [← quotientPole_to_graphBaseExterior_eq_exteriorBaseCylinderMap hR]
    exact measurePreserving_quotientPole_to_graphBaseExterior hR
  have hdens := map_withDensity_comp_of_measurePreserving hbase
    (g := fun x ↦ (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal))
    (continuous_graphCartesianCoordinateAreaDensityNNReal hf).measurable.coe_nnreal_ennreal
  have hfun :
      ((fun x ↦ (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal)) ∘
        (fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))) =
      (fun p ↦ (graphCartesianCoordinateAreaDensityNNReal f
        (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase) : ENNReal)) := rfl
  rw [hfun, quotientLogPolarAreaMeasure_withDensity_graph_eq_literal hR hf] at hdens
  rw [graphCartesianCoordinateAreaMeasure, graphBaseExterior,
    restrict_withDensity (isOpen_lt continuous_const continuous_norm).measurableSet]
  exact hdens

noncomputable def exteriorGraphCylinderAmbientMap {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) :
    HuberOssermanGraphCarrier.exteriorCylinderDomain R →
      WithLp 2 (GraphBase × ℝ) :=
  fun p ↦ graphMap f
    (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase)

/-- Composing with the already proved Cartesian graph area formula gives literal Euclidean
two-dimensional Hausdorff measure on the exterior graph range. -/
theorem map_exteriorGraphCylinderAmbientMap_quotientLiteralGraphAreaMeasure
    {R : ℝ} (hR : 0 < R) {f : GraphBase → ℝ} (hf : ContDiff ℝ 1 f) :
    Measure.map (exteriorGraphCylinderAmbientMap hR f)
        (quotientLiteralGraphAreaMeasure hR f) =
      (μHE[2].restrict (Set.range (graphMap f))).restrict
        (graphMap f '' graphBaseExterior R) := by
  have hbase : MeasurePreserving
      (fun p ↦ (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))
      (quotientLiteralGraphAreaMeasure hR f)
      ((graphCartesianCoordinateAreaMeasure f).restrict (graphBaseExterior R)) :=
    ⟨(continuous_subtype_val.comp
        (HuberOssermanGraphCarrier.continuous_exteriorBaseCylinderMap hR)).measurable,
      map_exteriorBaseCylinderMap_quotientLiteralGraphAreaMeasure hR hf⟩
  have hgraphFull : MeasurePreserving (graphMap f)
      (graphCartesianCoordinateAreaMeasure f)
      (μHE[2].restrict (Set.range (graphMap f))) :=
    ⟨(continuous_graphMap hf.continuous).measurable, by
      have heq := graphCartesianCoordinateAreaMeasureOnAmbient_eq_hausdorff_restrict_range hf
      unfold graphCartesianCoordinateAreaMeasureOnAmbient at heq
      exact heq⟩
  have hgraph := hgraphFull.restrict_image_emb
    (measurableEmbedding_graphMap hf.continuous) (graphBaseExterior R)
  have hcomp := hgraph.comp hbase
  change Measure.map (graphMap f ∘ fun p ↦
      (HuberOssermanGraphCarrier.exteriorBaseCylinderMap hR p : GraphBase))
      (quotientLiteralGraphAreaMeasure hR f) = _
  exact hcomp.map_eq

section AxiomCheck

/-- info: 'SteklovLean.QuotientCylinderChangeOfVariables.map_exteriorBaseCylinderMap_quotientLogPolarAreaMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_exteriorBaseCylinderMap_quotientLogPolarAreaMeasure

/-- info: 'SteklovLean.QuotientCylinderChangeOfVariables.map_exteriorGraphCylinderAmbientMap_quotientLiteralGraphAreaMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_exteriorGraphCylinderAmbientMap_quotientLiteralGraphAreaMeasure

end AxiomCheck

end SteklovLean.QuotientCylinderChangeOfVariables
