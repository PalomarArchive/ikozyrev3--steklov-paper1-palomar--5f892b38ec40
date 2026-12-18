module

public import SteklovLean.ConformalEndCutoffCoordinateFlux
public import SteklovLean.ConformalPunctureChartTransitionMetric
public import SteklovLean.InducedLeviChristoffelTransition
public import SteklovLean.HuberOssermanConformalMetric

@[expose] public section

/-!
# Riemannian area in a genuine conformal puncture coordinate

This file starts the measure-theoretic part of the end cutoff argument.  The
complex puncture coordinate is transported isometrically to the same
Euclidean two-plane used by the manifold atlas.  Its transition from an
ordinary atlas chart is therefore an endomorphism of that plane, so the
project's existing Jacobian change-of-variables theorem applies without a
change of Haar normalisation.

The pointwise metric and determinant identities below are derived from the
article's actual conformal metric hypothesis and the derivatives of the two
genuine charts.  No density or measure identity is assumed.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Filter InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

namespace SteklovLean.ConformalPunctureMeasureTransport

open ConformalArticleAsymptoticExtraction
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open InducedLeviChristoffelTransition

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean inner product as a bilinear form on the atlas model
plane. -/
def euclideanModelBilinForm : LinearMap.BilinForm ℝ Model2 :=
  LinearMap.mk₂ ℝ (fun v w ↦ inner ℝ v w)
    (by intro v₁ v₂ w; rw [inner_add_left])
    (by intro a v w; simpa [smul_eq_mul] using real_inner_smul_left v w a)
    (by intro v w₁ w₂; rw [inner_add_right])
    (by intro a v w; simpa [smul_eq_mul] using real_inner_smul_right v w a)

@[simp] theorem euclideanModelBilinForm_apply (v w : Model2) :
    euclideanModelBilinForm v w = inner ℝ v w := rfl

/-- In the standard orthonormal basis the Euclidean Gram determinant is
one. -/
theorem euclideanModelBilinForm_toMatrix_det :
    (LinearMap.BilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      euclideanModelBilinForm).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply,
    euclideanModelBilinForm_apply]
  let o := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb (i : Fin 2) : o.toBasis i = o i :=
    congrFun o.coe_toBasis i
  rw [hb 0, hb 1]
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one,
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_one,
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero
      (by decide : (0 : Fin 2) ≠ 1),
    (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero
      (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

/-- The canonical identification of the atlas model plane with the complex
plane. -/
def modelComplex : Model2 ≃ₗᵢ[ℝ] ℂ :=
  (Complex.isometryOfOrthonormal
    (EuclideanSpace.basisFun (Fin 2) ℝ)).symm

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The puncture coordinate, written in the same Euclidean model plane as
the manifold atlas. -/
def modelPunctureChart (e : OpenPartialHomeomorph M ℂ) : M → Model2 :=
  modelComplex.symm ∘ e

/-- The genuine overlap of a puncture chart with the canonical manifold
chart centered at `c`. -/
def punctureChartOverlap (e : OpenPartialHomeomorph M ℂ) (c : M) : Set M :=
  e.source ∩ (chartAt (EuclideanHalfSpace 2) c).source

/-- The same overlap in the ordinary atlas coordinate. -/
def atlasPunctureOverlap (e : OpenPartialHomeomorph M ℂ) (c : M) : Set Model2 :=
  extChartAt (𝓡∂ 2) c '' punctureChartOverlap e c

/-- The conformal area density in the model-plane version of the puncture
coordinate, extended by zero off the genuine puncture target. -/
def punctureDensity {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (x : Model2) : ENNReal :=
  by
    classical
    exact if modelComplex x ∈ (p l).target then
      ENNReal.ofReal (G.factor l (modelComplex x))
    else 0

/-- The same zero-extended conformal density in the literal complex
puncture coordinate used by the article. -/
def complexPunctureDensity
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (z : ℂ) : ENNReal :=
  by
    classical
    exact if z ∈ (p l).target then ENNReal.ofReal (G.factor l z) else 0

/-- A globally measurable representative of the puncture coordinate.  On
the genuine source this is exactly the model-plane puncture chart; the zero
extension is used only to make `Measure.map` well-typed globally. -/
def measurablePunctureRead (e : OpenPartialHomeomorph M ℂ) (q : M) : Model2 :=
  by
    classical
    exact if q ∈ e.source then modelComplex.symm (e q) else 0

/-- The globally measurable puncture reading in the literal complex plane. -/
def measurableComplexPunctureRead
    (e : OpenPartialHomeomorph M ℂ) (q : M) : ℂ :=
  modelComplex (measurablePunctureRead e q)

/-- The genuine puncture target transported to the atlas model plane. -/
def modelPunctureTarget (e : OpenPartialHomeomorph M ℂ) : Set Model2 :=
  modelComplex ⁻¹' e.target

theorem measurableSet_modelPunctureTarget
    (e : OpenPartialHomeomorph M ℂ) :
    MeasurableSet (modelPunctureTarget e) :=
  (e.open_target.preimage modelComplex.continuous).measurableSet

theorem measurable_measurablePunctureRead
    (e : OpenPartialHomeomorph M ℂ) :
    Measurable (measurablePunctureRead e) := by
  classical
  have hread : ContinuousOn (modelComplex.symm ∘ (e : M → ℂ)) e.source :=
    modelComplex.symm.continuous.comp_continuousOn e.continuousOn
  unfold measurablePunctureRead
  change Measurable (e.source.piecewise
    (modelComplex.symm ∘ (e : M → ℂ)) (fun _ ↦ 0))
  exact hread.measurable_piecewise continuousOn_const e.open_source.measurableSet

theorem measurablePunctureRead_eq_modelPunctureChart
    (e : OpenPartialHomeomorph M ℂ) {q : M} (hq : q ∈ e.source) :
    measurablePunctureRead e q = modelPunctureChart e q := by
  unfold measurablePunctureRead modelPunctureChart
  simp only [hq, ite_true, Function.comp_apply]

theorem measurable_measurableComplexPunctureRead
    (e : OpenPartialHomeomorph M ℂ) :
    Measurable (measurableComplexPunctureRead e) :=
  modelComplex.continuous.measurable.comp
    (measurable_measurablePunctureRead e)

theorem measurableComplexPunctureRead_eq
    (e : OpenPartialHomeomorph M ℂ) {q : M} (hq : q ∈ e.source) :
    measurableComplexPunctureRead e q = e q := by
  unfold measurableComplexPunctureRead
  rw [measurablePunctureRead_eq_modelPunctureChart e hq]
  change modelComplex (modelComplex.symm (e q)) = e q
  exact modelComplex.apply_symm_apply _

theorem measurablePunctureRead_injOn
    (e : OpenPartialHomeomorph M ℂ) :
    InjOn (measurablePunctureRead e) e.source := by
  intro q₁ hq₁ q₂ hq₂ h
  rw [measurablePunctureRead_eq_modelPunctureChart e hq₁,
    measurablePunctureRead_eq_modelPunctureChart e hq₂] at h
  exact e.injOn hq₁ hq₂ (modelComplex.symm.injective h)

theorem measurablePunctureRead_image_source
    (e : OpenPartialHomeomorph M ℂ) :
    measurablePunctureRead e '' e.source = modelPunctureTarget e := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [measurablePunctureRead_eq_modelPunctureChart e hq]
    change modelComplex (modelComplex.symm (e q)) ∈ e.target
    rw [modelComplex.apply_symm_apply]
    exact e.map_source hq
  · intro hx
    have hxt : modelComplex x ∈ e.target := hx
    let q := e.symm (modelComplex x)
    have hq : q ∈ e.source := e.map_target hxt
    refine ⟨q, hq, ?_⟩
    rw [measurablePunctureRead_eq_modelPunctureChart e hq]
    change modelComplex.symm (e (e.symm (modelComplex x))) = x
    rw [e.right_inv hxt, modelComplex.symm_apply_apply]

theorem measurable_punctureDensity
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    Measurable (punctureDensity G l) := by
  classical
  let S : Set Model2 := modelComplex ⁻¹' (p l).target
  have hS : MeasurableSet S :=
    ((p l).open_target.preimage modelComplex.continuous).measurableSet
  have hfactor : ContinuousOn
      (fun x : Model2 ↦ ENNReal.ofReal (G.factor l (modelComplex x))) S := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    change ContinuousOn (fun x : Model2 ↦ G.factor l (modelComplex x))
      (modelComplex ⁻¹' (p l).target)
    have hf : ContinuousOn (G.factor l) (p l).target := by
      simpa only [G.standing.target_eq l] using
        (G.factor_smooth l).continuousOn
    have hmc : ContinuousOn (modelComplex : Model2 → ℂ)
        (modelComplex ⁻¹' (p l).target) := by
      intro x _
      exact modelComplex.continuousAt.continuousWithinAt
    change ContinuousOn (G.factor l ∘ (modelComplex : Model2 → ℂ))
      (modelComplex ⁻¹' (p l).target)
    exact hf.comp hmc (fun _ hx ↦ hx)
  unfold punctureDensity
  change Measurable (S.piecewise
    (fun x : Model2 ↦ ENNReal.ofReal (G.factor l (modelComplex x)))
    (fun _ ↦ 0))
  exact hfactor.measurable_piecewise continuousOn_const hS

theorem measurable_complexPunctureDensity
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    Measurable (complexPunctureDensity G l) := by
  classical
  have hfactor : ContinuousOn
      (fun z : ℂ ↦ ENNReal.ofReal (G.factor l z)) (p l).target := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    simpa only [G.standing.target_eq l] using
      (G.factor_smooth l).continuousOn
  unfold complexPunctureDensity
  change Measurable ((p l).target.piecewise
    (fun z : ℂ ↦ ENNReal.ofReal (G.factor l z)) (fun _ ↦ 0))
  exact hfactor.measurable_piecewise continuousOn_const
    (p l).open_target.measurableSet

theorem punctureDensity_eq_complexPunctureDensity_comp
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    punctureDensity G l = complexPunctureDensity G l ∘ modelComplex := by
  funext x
  unfold punctureDensity complexPunctureDensity
  rfl

/-- The transition from an ordinary atlas coordinate to the model-plane
version of a puncture coordinate.  Only its restriction to the genuine
overlap is used. -/
def atlasPunctureTransition (e : OpenPartialHomeomorph M ℂ) (c : M)
    (y : Model2) : Model2 :=
  modelPunctureChart e ((extChartAt (𝓡∂ 2) c).symm y)

/-- The intrinsic differential of the puncture reading, expressed in the
frame of the atlas chart centered at `c`. -/
def atlasPunctureDifferential (e : OpenPartialHomeomorph M ℂ)
    (c q : M) : Model2 →L[ℝ] Model2 :=
  (mvfderiv (𝓡∂ 2) (modelPunctureChart e) q).comp
    (tangentCoordChange (𝓡∂ 2) c q q)

/-- Postcomposing a manifold-valued reading with a continuous linear
equivalence postcomposes its genuine vector differential. -/
private theorem mvfderiv_comp_continuousLinearEquiv
    {E H N F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃L[ℝ] G) (f : N → F) {q : N}
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ F) f q) :
    mvfderiv I (L ∘ f) q =
      L.toContinuousLinearMap.comp (mvfderiv I f q) := by
  have hL : MDifferentiableAt (modelWithCornersSelf ℝ F)
      (modelWithCornersSelf ℝ G) L (f q) := L.mdifferentiableAt
  have hchain := mfderiv_comp q hL hf
  rw [mfderiv_eq_fderiv, L.fderiv] at hchain
  unfold mvfderiv
  rw [hchain]
  ext v
  rfl

/-- The actual transition from an atlas chart to the puncture plane has the
named intrinsic derivative on the model range. -/
theorem hasFDerivWithinAt_atlasPunctureTransition
    (e : OpenPartialHomeomorph M ℂ)
    (he : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      e e.source)
    (c q : M) (hqChart : q ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hqEnd : q ∈ e.source) :
    HasFDerivWithinAt (atlasPunctureTransition e c)
      (atlasPunctureDifferential e c q)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) c q) := by
  have heAt : MDifferentiableAt (𝓡∂ 2)
      (modelWithCornersSelf ℝ ℂ) e q :=
    ((he.contMDiffAt (e.open_source.mem_nhds hqEnd)).mdifferentiableAt
      (by simp))
  have hf : MDifferentiableAt (𝓡∂ 2)
      (modelWithCornersSelf ℝ Model2) (modelPunctureChart e) q := by
    exact modelComplex.symm.toContinuousLinearEquiv.mdifferentiableAt.comp q heAt
  convert (hasFDerivWithinAt_comp_chart_vector
    (I := (𝓡∂ 2)) hqChart hf) using 1 <;>
    rfl

theorem isOpen_punctureChartOverlap
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    IsOpen (punctureChartOverlap e c) :=
  e.open_source.inter (chartAt (EuclideanHalfSpace 2) c).open_source

theorem measurableSet_atlasPunctureOverlap
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    MeasurableSet (atlasPunctureOverlap e c) := by
  apply measurableSet_extChartAt_image c
  · exact (isOpen_punctureChartOverlap e c).measurableSet
  · intro q hq
    simpa only [extChartAt_source] using hq.2

/-- The atlas-to-puncture transition has its genuine intrinsic derivative
when restricted to the measurable overlap used for change of variables. -/
theorem hasFDerivWithinAt_atlasPunctureOverlap
    (e : OpenPartialHomeomorph M ℂ)
    (he : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      e e.source)
    (c : M) (y : Model2) (hy : y ∈ atlasPunctureOverlap e c) :
    HasFDerivWithinAt (atlasPunctureTransition e c)
      (atlasPunctureDifferential e c ((extChartAt (𝓡∂ 2) c).symm y))
      (atlasPunctureOverlap e c) y := by
  rcases hy with ⟨q, hq, rfl⟩
  have hqChart : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := hq.2
  have hqExt : q ∈ (extChartAt (𝓡∂ 2) c).source := by
    simpa only [extChartAt_source] using hqChart
  have hsub : atlasPunctureOverlap e c ⊆ range (𝓡∂ 2) := by
    rintro _ ⟨r, hr, rfl⟩
    exact extChartAt_target_subset_range c
      ((extChartAt (𝓡∂ 2) c).map_source (by
        simpa only [extChartAt_source] using hr.2))
  rw [(extChartAt (𝓡∂ 2) c).left_inv hqExt]
  exact (hasFDerivWithinAt_atlasPunctureTransition e he c q
    hqChart hq.1).mono hsub

/-- The genuine chart transition is injective on the actual overlap. -/
theorem atlasPunctureTransition_injOn
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    InjOn (atlasPunctureTransition e c) (atlasPunctureOverlap e c) := by
  rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ heq
  have hq₁Ext : q₁ ∈ (extChartAt (𝓡∂ 2) c).source := by
    simpa only [extChartAt_source] using hq₁.2
  have hq₂Ext : q₂ ∈ (extChartAt (𝓡∂ 2) c).source := by
    simpa only [extChartAt_source] using hq₂.2
  unfold atlasPunctureTransition modelPunctureChart at heq
  rw [(extChartAt (𝓡∂ 2) c).left_inv hq₁Ext,
    (extChartAt (𝓡∂ 2) c).left_inv hq₂Ext] at heq
  have hpuncture : e q₁ = e q₂ := modelComplex.symm.injective heq
  have hq : q₁ = q₂ := e.injOn hq₁.1 hq₂.1 hpuncture
  exact congrArg (extChartAt (𝓡∂ 2) c) hq

/-- Exact pointwise metric identity for the genuine transition from a
canonical atlas chart to the puncture plane. -/
theorem chartMetric_eq_factor_smul_puncturePullback
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) {q : M}
    (hqEnd : q ∈ (p l).source) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    chartMetric (𝓡∂ 2) c q =
      G.factor l (p l q) •
        (euclideanModelBilinForm.comp
          (atlasPunctureDifferential (p l) c q).toLinearMap
          (atlasPunctureDifferential (p l) c q).toLinearMap) := by
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  let D := atlasPunctureDifferential (p l) c q
  have hpSmooth := (G.chart_smooth l).of_le
    (by norm_num : (↑(1 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))
  have hpAt : MDifferentiableAt (𝓡∂ 2)
      (modelWithCornersSelf ℝ ℂ) (p l) q :=
    ((hpSmooth.contMDiffAt ((p l).open_source.mem_nhds hqEnd)).mdifferentiableAt
      (by simp))
  have hread := mvfderiv_comp_continuousLinearEquiv (𝓡∂ 2)
    modelComplex.symm.toContinuousLinearEquiv (p l) hpAt
  have hread' : mvfderiv (𝓡∂ 2) (modelPunctureChart (p l)) q =
      modelComplex.symm.toContinuousLinearMap.comp
        (mvfderiv (𝓡∂ 2) (p l) q) := by
    change mvfderiv (𝓡∂ 2) (modelComplex.symm ∘ (p l)) q = _
    exact hread
  ext a b
  simp only [LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.comp_apply, euclideanModelBilinForm_apply]
  rw [chartMetric_apply]
  change G.metric.inner q (chartFrameFib (𝓡∂ 2) c q a)
      (chartFrameFib (𝓡∂ 2) c q b) = _
  have hconf := G.conformal l q hqEnd
    (chartFrameFib (𝓡∂ 2) c q a) (chartFrameFib (𝓡∂ 2) c q b)
  rw [hconf]
  have hDa : D a = modelComplex.symm
      (mvfderiv (𝓡∂ 2) (p l) q
        (chartFrameFib (𝓡∂ 2) c q a)) := by
    change (mvfderiv (𝓡∂ 2) (modelPunctureChart (p l)) q)
        (chartFrameFib (𝓡∂ 2) c q a) = _
    have ha := DFunLike.congr_fun hread'
      (chartFrameFib (𝓡∂ 2) c q a)
    calc
      (mvfderiv (𝓡∂ 2) (modelPunctureChart (p l)) q)
          (chartFrameFib (𝓡∂ 2) c q a) =
        modelComplex.symm.toContinuousLinearMap
          (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q a)) := by
              simpa only [ContinuousLinearMap.comp_apply] using ha
      _ = _ := rfl
  have hDb : D b = modelComplex.symm
      (mvfderiv (𝓡∂ 2) (p l) q
        (chartFrameFib (𝓡∂ 2) c q b)) := by
    change (mvfderiv (𝓡∂ 2) (modelPunctureChart (p l)) q)
        (chartFrameFib (𝓡∂ 2) c q b) = _
    have hb := DFunLike.congr_fun hread'
      (chartFrameFib (𝓡∂ 2) c q b)
    calc
      (mvfderiv (𝓡∂ 2) (modelPunctureChart (p l)) q)
          (chartFrameFib (𝓡∂ 2) c q b) =
        modelComplex.symm.toContinuousLinearMap
          (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q b)) := by
              simpa only [ContinuousLinearMap.comp_apply] using hb
      _ = _ := rfl
  calc
    G.factor l (p l q) *
        inner ℝ
          (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q a))
          (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q b)) =
      G.factor l (p l q) *
        inner ℝ
          (modelComplex.symm (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q a)))
          (modelComplex.symm (mvfderiv (𝓡∂ 2) (p l) q
            (chartFrameFib (𝓡∂ 2) c q b))) := by
              rw [modelComplex.symm.inner_map_map]
    _ = G.factor l (p l q) * inner ℝ (D a) (D b) := by
      rw [hDa, hDb]
    _ = _ := rfl

/-- Determinant form of the same identity.  The physical chart density is
the puncture conformal factor times the absolute Jacobian of the genuine
atlas-to-puncture transition. -/
theorem sqrt_det_chartMetric_eq_abs_det_mul_factor
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) {q : M}
    (hqEnd : q ∈ (p l).source) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    Real.sqrt ((LinearMap.BilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (chartMetric (𝓡∂ 2) c q)).det) =
      |LinearMap.det
        (atlasPunctureDifferential (p l) c q).toLinearMap| *
        G.factor l (p l q) := by
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let D := atlasPunctureDifferential (p l) c q
  have hpos : 0 < G.factor l (p l q) := G.factor_pos l (p l q) (by
    rw [← G.standing.target_eq l]
    exact (p l).map_source hqEnd)
  rw [chartMetric_eq_factor_smul_puncturePullback G l c hqEnd]
  rw [HuberOssermanConformal.sqrt_det_toMatrix_smul_bilinForm_fin_two_of_nonneg
      hpos.le (euclideanModelBilinForm.comp D.toLinearMap D.toLinearMap) b]
  rw [sqrt_det_toMatrix_bilin_comp b euclideanModelBilinForm D.toLinearMap,
    euclideanModelBilinForm_toMatrix_det, Real.sqrt_one]
  ring

/-- Exact density cocycle on an ordinary-chart/puncture-chart overlap. -/
theorem punctureDensity_cocycle
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) (y : Model2)
    (hy : y ∈ atlasPunctureOverlap (p l) c) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    riemannianChartDensity (𝓡∂ 2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c y =
      ENNReal.ofReal |LinearMap.det
        (atlasPunctureDifferential (p l) c
          ((extChartAt (𝓡∂ 2) c).symm y)).toLinearMap| *
        punctureDensity G l (atlasPunctureTransition (p l) c y) := by
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  rcases hy with ⟨q, hq, rfl⟩
  have hqExt : q ∈ (extChartAt (𝓡∂ 2) c).source := by
    simpa only [extChartAt_source] using hq.2
  have htarget : modelComplex
      (atlasPunctureTransition (p l) c (extChartAt (𝓡∂ 2) c q)) ∈
      (p l).target := by
    rw [atlasPunctureTransition, (extChartAt (𝓡∂ 2) c).left_inv hqExt]
    change modelComplex (modelComplex.symm (p l q)) ∈ (p l).target
    rw [modelComplex.apply_symm_apply]
    exact (p l).map_source hq.1
  have hread : modelComplex
      (atlasPunctureTransition (p l) c (extChartAt (𝓡∂ 2) c q)) =
      p l q := by
    rw [atlasPunctureTransition, (extChartAt (𝓡∂ 2) c).left_inv hqExt]
    change modelComplex (modelComplex.symm (p l q)) = p l q
    exact modelComplex.apply_symm_apply _
  rw [riemannianChartDensity_of_mem (𝓡∂ 2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c
    ((extChartAt (𝓡∂ 2) c).map_source hqExt)]
  rw [(extChartAt (𝓡∂ 2) c).left_inv hqExt]
  change ENNReal.ofReal (Real.sqrt ((LinearMap.BilinForm.toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (chartMetric (𝓡∂ 2) c q)).det)) = _
  rw [sqrt_det_chartMetric_eq_abs_det_mul_factor G l c hq.1]
  rw [ENNReal.ofReal_mul (abs_nonneg _)]
  unfold punctureDensity
  split_ifs with h
  · rw [hread]
  · exact (h htarget).elim

/-- On every genuine overlap, Riemannian chart area pushes forward to the
conformal-factor area in the puncture coordinate. -/
theorem map_riemannianChartDensity_restrict_atlasPunctureOverlap
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map (atlasPunctureTransition (p l) c)
        ((volume.withDensity (riemannianChartDensity (𝓡∂ 2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c)).restrict
            (atlasPunctureOverlap (p l) c)) =
      (volume.withDensity (punctureDensity G l)).restrict
        (atlasPunctureTransition (p l) c ''
          atlasPunctureOverlap (p l) c) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact map_withDensity_restrict_of_cocycle (volume : Measure Model2)
    (measurableSet_atlasPunctureOverlap (p l) c)
    (fun y hy ↦ hasFDerivWithinAt_atlasPunctureOverlap (p l)
      ((G.chart_smooth l).of_le
        (by norm_num : (↑(1 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))) c y hy)
    (atlasPunctureTransition_injOn (p l) c)
    (measurable_punctureDensity G l)
    (punctureDensity_cocycle G l c)

/-- The named intrinsic Riemannian measure on a physical overlap is the
ordinary chart pullback of its exact coordinate density restricted to the
corresponding atlas overlap. -/
theorem riemannianMeasure_restrict_punctureChartOverlap
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict
        (punctureChartOverlap (p l) c) =
      Measure.map (chartPull (𝓡∂ 2) c)
        ((volume.withDensity (riemannianChartDensity (𝓡∂ 2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c)).restrict
            (atlasPunctureOverlap (p l) c)) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let V := punctureChartOverlap (p l) c
  let U := atlasPunctureOverlap (p l) c
  let η := volume.withDensity (riemannianChartDensity (𝓡∂ 2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c)
  have hVmeas : MeasurableSet V :=
    (isOpen_punctureChartOverlap (p l) c).measurableSet
  have hVsub : V ⊆ (chartAt (EuclideanHalfSpace 2) c).source :=
    inter_subset_right
  have hpre : chartPull (𝓡∂ 2) c ⁻¹' V ∩
      (extChartAt (𝓡∂ 2) c).target = U := by
    exact chartPull_preimage_eq_image c hVsub
  calc
    (riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict V =
      ((riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict
          (chartAt (EuclideanHalfSpace 2) c).source).restrict V := by
            rw [Measure.restrict_restrict hVmeas]
            congr 1
            exact (inter_eq_left.mpr hVsub).symm
    _ = (chartPullback (𝓡∂ 2) c η).restrict V := by
      rw [riemannianMeasure_restrict]
      rw [← chartPullback_eq]
      rw [RefIcc.chartPullback_restrict_self]
    _ = Measure.map (chartPull (𝓡∂ 2) c) (η.restrict U) := by
      unfold chartPullback
      rw [Measure.restrict_map (measurable_chartPull c) hVmeas]
      rw [Measure.restrict_restrict ((measurable_chartPull c) hVmeas), hpre]

theorem measurablePunctureRead_comp_chartPull_eq_transition
    (e : OpenPartialHomeomorph M ℂ) (c : M) {y : Model2}
    (hy : y ∈ atlasPunctureOverlap e c) :
    measurablePunctureRead e (chartPull (𝓡∂ 2) c y) =
      atlasPunctureTransition e c y := by
  rcases hy with ⟨q, hq, rfl⟩
  have hqExt : q ∈ (extChartAt (𝓡∂ 2) c).source := by
    simpa only [extChartAt_source] using hq.2
  have htarget := (extChartAt (𝓡∂ 2) c).map_source hqExt
  rw [chartPull_eqOn c htarget,
    (extChartAt (𝓡∂ 2) c).left_inv hqExt]
  unfold measurablePunctureRead atlasPunctureTransition modelPunctureChart
  simp only [hq.1, ite_true, Function.comp_apply,
    (extChartAt (𝓡∂ 2) c).left_inv hqExt]

theorem measurableSet_atlasPunctureTransition_image
    (e : OpenPartialHomeomorph M ℂ)
    (he : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      e e.source)
    (c : M) :
    MeasurableSet (atlasPunctureTransition e c ''
      atlasPunctureOverlap e c) :=
  measurable_image_of_fderivWithin
    (measurableSet_atlasPunctureOverlap e c)
    (fun y hy ↦ hasFDerivWithinAt_atlasPunctureOverlap e he c y hy)
    (atlasPunctureTransition_injOn e c)

theorem atlasPunctureTransition_image_eq_read_image_overlap
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    atlasPunctureTransition e c '' atlasPunctureOverlap e c =
      measurablePunctureRead e '' punctureChartOverlap e c := by
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    have hqExt : q ∈ (extChartAt (𝓡∂ 2) c).source := by
      simpa only [extChartAt_source] using hq.2
    rw [measurablePunctureRead_eq_modelPunctureChart e hq.1]
    unfold atlasPunctureTransition
    rw [(extChartAt (𝓡∂ 2) c).left_inv hqExt]
  · rintro ⟨q, hq, rfl⟩
    have hqExt : q ∈ (extChartAt (𝓡∂ 2) c).source := by
      simpa only [extChartAt_source] using hq.2
    refine ⟨extChartAt (𝓡∂ 2) c q, ⟨q, hq, rfl⟩, ?_⟩
    rw [measurablePunctureRead_eq_modelPunctureChart e hq.1]
    unfold atlasPunctureTransition
    rw [(extChartAt (𝓡∂ 2) c).left_inv hqExt]

theorem measurablePunctureRead_preimage_transitionImage_inter_source
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    measurablePunctureRead e ⁻¹'
        (atlasPunctureTransition e c '' atlasPunctureOverlap e c) ∩
      e.source = punctureChartOverlap e c := by
  rw [atlasPunctureTransition_image_eq_read_image_overlap e c]
  ext q
  constructor
  · rintro ⟨⟨r, hr, heq⟩, hq⟩
    have hqr : q = r := measurablePunctureRead_injOn e hq hr.1 heq.symm
    simpa only [hqr] using hr
  · intro hq
    exact ⟨⟨q, hq, rfl⟩, hq.1⟩

theorem atlasPunctureTransition_image_subset_modelPunctureTarget
    (e : OpenPartialHomeomorph M ℂ) (c : M) :
    atlasPunctureTransition e c '' atlasPunctureOverlap e c ⊆
      modelPunctureTarget e := by
  rw [atlasPunctureTransition_image_eq_read_image_overlap e c,
    ← measurablePunctureRead_image_source e]
  exact image_mono inter_subset_left

theorem atlasPunctureTransition_image_cover
    (e : OpenPartialHomeomorph M ℂ)
    (C : BoundaryInteriorAtlas.CountableChartCover (M := M) (𝓡∂ 2)) :
    (⋃ n, atlasPunctureTransition e (C.centres n) ''
      atlasPunctureOverlap e (C.centres n)) = modelPunctureTarget e := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    exact atlasPunctureTransition_image_subset_modelPunctureTarget
      e (C.centres n) hn
  · intro hx
    rw [← measurablePunctureRead_image_source e] at hx
    rcases hx with ⟨q, hq, rfl⟩
    obtain ⟨n, hn⟩ := C.cover q
    have hqChart : q ∈
        (chartAt (EuclideanHalfSpace 2) (C.centres n)).source := by
      simpa only [extChartAt_source] using hn
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    rw [atlasPunctureTransition_image_eq_read_image_overlap]
    exact ⟨q, ⟨hq, hqChart⟩, rfl⟩

/-- Fully intrinsic local transport: pushing the actual Riemannian area on
the physical overlap through the genuine puncture reading gives precisely
the conformal-factor area measure on the corresponding puncture-coordinate
overlap. -/
theorem map_riemannianMeasure_restrict_punctureChartOverlap
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (c : M) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map (measurablePunctureRead (p l))
        ((riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict
            (punctureChartOverlap (p l) c)) =
      (volume.withDensity (punctureDensity G l)).restrict
        (atlasPunctureTransition (p l) c ''
          atlasPunctureOverlap (p l) c) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let ν := (volume.withDensity (riemannianChartDensity (𝓡∂ 2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis c)).restrict
      (atlasPunctureOverlap (p l) c)
  rw [riemannianMeasure_restrict_punctureChartOverlap G l c]
  calc
    Measure.map (measurablePunctureRead (p l))
        (Measure.map (chartPull (𝓡∂ 2) c) ν) =
      Measure.map (measurablePunctureRead (p l) ∘
        chartPull (𝓡∂ 2) c) ν := by
          exact (measurable_measurablePunctureRead (p l)).aemeasurable
            |>.map_map_of_aemeasurable (measurable_chartPull c).aemeasurable
    _ = Measure.map (atlasPunctureTransition (p l) c) ν := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem
        (measurableSet_atlasPunctureOverlap (p l) c)] with y hy
      exact measurablePunctureRead_comp_chartPull_eq_transition (p l) c hy
    _ = (volume.withDensity (punctureDensity G l)).restrict
        (atlasPunctureTransition (p l) c ''
          atlasPunctureOverlap (p l) c) := by
      exact map_riemannianChartDensity_restrict_atlasPunctureOverlap G l c

/-- Global conformal area transport on a complete puncture-chart source.
The proof glues the preceding local identities over a constructed countable
atlas cover; no preferred adapted chart is assumed. -/
theorem map_riemannianMeasure_restrict_punctureSource
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map (measurablePunctureRead (p l))
        ((riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict
            (p l).source) =
      (volume.withDensity (punctureDensity G l)).restrict
        (modelPunctureTarget (p l)) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover
    (M := M) (𝓡∂ 2)
  let μM := riemannianMeasure (M := M) (𝓡∂ 2)
    (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let μP := Measure.map (measurablePunctureRead (p l))
    (μM.restrict (p l).source)
  let ν := volume.withDensity (punctureDensity G l)
  let T := modelPunctureTarget (p l)
  let V : ℕ → Set M := fun n ↦ punctureChartOverlap (p l) (C.centres n)
  let W : ℕ → Set Model2 := fun n ↦
    atlasPunctureTransition (p l) (C.centres n) ''
      atlasPunctureOverlap (p l) (C.centres n)
  have hreadMeas : Measurable (measurablePunctureRead (p l)) :=
    measurable_measurablePunctureRead (p l)
  have htargetMeas : MeasurableSet T := measurableSet_modelPunctureTarget (p l)
  have hsmooth1 : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p l) (p l).source :=
    (G.chart_smooth l).of_le
      (by norm_num : (↑(1 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))
  have hlocal : ∀ n, μP.restrict (W n) = (ν.restrict T).restrict (W n) := by
    intro n
    have hWmeas : MeasurableSet (W n) :=
      measurableSet_atlasPunctureTransition_image (p l) hsmooth1 (C.centres n)
    have hpre : measurablePunctureRead (p l) ⁻¹' (W n) ∩ (p l).source = V n :=
      measurablePunctureRead_preimage_transitionImage_inter_source
        (p l) (C.centres n)
    have hWsub : W n ⊆ T :=
      atlasPunctureTransition_image_subset_modelPunctureTarget
        (p l) (C.centres n)
    calc
      μP.restrict (W n) =
        Measure.map (measurablePunctureRead (p l))
          ((μM.restrict (p l).source).restrict
            (measurablePunctureRead (p l) ⁻¹' (W n))) := by
              exact Measure.restrict_map hreadMeas hWmeas
      _ = Measure.map (measurablePunctureRead (p l))
          (μM.restrict (V n)) := by
            rw [Measure.restrict_restrict (hreadMeas hWmeas), hpre]
      _ = ν.restrict (W n) := by
        exact map_riemannianMeasure_restrict_punctureChartOverlap
          G l (C.centres n)
      _ = (ν.restrict T).restrict (W n) := by
        exact (Measure.restrict_restrict_of_subset hWsub).symm
  have hglue : μP.restrict T = (ν.restrict T).restrict T := by
    have h := (Measure.restrict_iUnion_congr (μ := μP)
      (ν := ν.restrict T)).2 hlocal
    rw [atlasPunctureTransition_image_cover (p l) C] at h
    exact h
  have hsupport : ∀ᵐ x ∂μP, x ∈ T := by
    unfold μP
    change ∀ᵐ x ∂Measure.map (measurablePunctureRead (p l))
      (μM.restrict (p l).source), x ∈ modelPunctureTarget (p l)
    refine (ae_map_iff hreadMeas.aemeasurable
      (measurableSet_modelPunctureTarget (p l))).2 ?_
    filter_upwards [ae_restrict_mem (p l).open_source.measurableSet] with q hq
    change modelComplex (measurablePunctureRead (p l) q) ∈ (p l).target
    rw [measurablePunctureRead_eq_modelPunctureChart (p l) hq]
    change modelComplex (modelComplex.symm (p l q)) ∈ (p l).target
    rw [modelComplex.apply_symm_apply]
    exact (p l).map_source hq
  have hleft : μP.restrict T = μP :=
    Measure.restrict_eq_self_of_ae_mem hsupport
  have hright : (ν.restrict T).restrict T = ν.restrict T :=
    Measure.restrict_restrict_of_subset (subset_refl T)
  rw [hleft, hright] at hglue
  exact hglue

/-- Literal complex-coordinate form of the global area transport.  The
linear isometry `modelComplex` preserves the canonically normalized
Lebesgue measures, so no hidden Haar scalar remains. -/
theorem map_riemannianMeasure_restrict_punctureSource_complex
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map (measurableComplexPunctureRead (p l))
        ((riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict
            (p l).source) =
      (volume.withDensity (complexPunctureDensity G l)).restrict
        (p l).target := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μR := (riemannianMeasure (M := M) (𝓡∂ 2)
    (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).restrict (p l).source
  calc
    Measure.map (measurableComplexPunctureRead (p l)) μR =
      Measure.map modelComplex
        (Measure.map (measurablePunctureRead (p l)) μR) := by
          rw [Measure.map_map modelComplex.continuous.measurable
            (measurable_measurablePunctureRead (p l))]
          rfl
    _ = Measure.map modelComplex
        ((volume.withDensity (punctureDensity G l)).restrict
          (modelPunctureTarget (p l))) := by
      rw [map_riemannianMeasure_restrict_punctureSource G l]
    _ = (Measure.map modelComplex
        (volume.withDensity (punctureDensity G l))).restrict
          (p l).target := by
      exact (modelComplex.toHomeomorph.measurableEmbedding.restrict_map
        (volume.withDensity (punctureDensity G l)) (p l).target).symm
    _ = ((Measure.map modelComplex (volume : Measure Model2)).withDensity
        (complexPunctureDensity G l)).restrict (p l).target := by
      rw [punctureDensity_eq_complexPunctureDensity_comp G l]
      rw [map_withDensity_comp modelComplex.continuous.measurable.aemeasurable
        (measurable_complexPunctureDensity G l)]
    _ = (volume.withDensity (complexPunctureDensity G l)).restrict
        (p l).target := by
      rw [modelComplex.measurePreserving.map_eq]

/-- Nonnegative integral form of the global conformal area identity.  This
is the direct consumer needed before the logarithmic-polar change of
variables: the physical area integral becomes the flat complex integral
with the literal conformal factor. -/
theorem lintegral_punctureSource_eq_complex
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (h : ℂ → ENNReal) (hh : Measurable h) :
    letI : RiemannianBundle
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∫⁻ q in (p l).source, h (p l q)
        ∂(riemannianMeasure (M := M) (𝓡∂ 2) (volume : Measure Model2)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      ∫⁻ z in (p l).target,
        h z * ENNReal.ofReal (G.factor l z) ∂(volume : Measure ℂ) := by
  let g1 := metricAtOne G.metric
  letI : RiemannianBundle
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let μM := riemannianMeasure (M := M) (𝓡∂ 2)
    (volume : Measure Model2)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let μS := μM.restrict (p l).source
  have hsource : MeasurableSet (p l).source := (p l).open_source.measurableSet
  have htarget : MeasurableSet (p l).target := (p l).open_target.measurableSet
  have hread : Measurable (measurableComplexPunctureRead (p l)) :=
    measurable_measurableComplexPunctureRead (p l)
  calc
    ∫⁻ q in (p l).source, h (p l q) ∂μM =
      ∫⁻ q, h (measurableComplexPunctureRead (p l) q) ∂μS := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hsource] with q hq
        rw [measurableComplexPunctureRead_eq (p l) hq]
    _ = ∫⁻ z, h z ∂Measure.map
        (measurableComplexPunctureRead (p l)) μS := by
      exact (lintegral_map' hh.aemeasurable hread.aemeasurable).symm
    _ = ∫⁻ z, h z ∂((volume.withDensity
        (complexPunctureDensity G l)).restrict (p l).target) := by
      rw [map_riemannianMeasure_restrict_punctureSource_complex G l]
    _ = ∫⁻ z in (p l).target,
        (complexPunctureDensity G l * h) z ∂(volume : Measure ℂ) := by
      rw [restrict_withDensity htarget]
      exact lintegral_withDensity_eq_lintegral_mul
        (volume.restrict (p l).target)
        (measurable_complexPunctureDensity G l) hh
    _ = ∫⁻ z in (p l).target,
        h z * ENNReal.ofReal (G.factor l z) ∂(volume : Measure ℂ) := by
      apply setLIntegral_congr_fun htarget
      intro z hz
      unfold complexPunctureDensity
      simp only [hz, ite_true, Pi.mul_apply, mul_comm]

end SteklovLean.ConformalPunctureMeasureTransport

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalPunctureMeasureTransport.chartMetric_eq_factor_smul_puncturePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureMeasureTransport.chartMetric_eq_factor_smul_puncturePullback

/-- info: 'SteklovLean.ConformalPunctureMeasureTransport.sqrt_det_chartMetric_eq_abs_det_mul_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureMeasureTransport.sqrt_det_chartMetric_eq_abs_det_mul_factor

/-- info: 'SteklovLean.ConformalPunctureMeasureTransport.map_riemannianMeasure_restrict_punctureSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureMeasureTransport.map_riemannianMeasure_restrict_punctureSource

/-- info: 'SteklovLean.ConformalPunctureMeasureTransport.map_riemannianMeasure_restrict_punctureSource_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureMeasureTransport.map_riemannianMeasure_restrict_punctureSource_complex

/-- info: 'SteklovLean.ConformalPunctureMeasureTransport.lintegral_punctureSource_eq_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureMeasureTransport.lintegral_punctureSource_eq_complex
