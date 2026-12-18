module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndArticleConformalEnd
public import SteklovLean.RegularEndOrderOneAdmissibility
public import SteklovLean.RegularEndCoordinatePaperHarmonicSpace
public import SteklovLean.ConformalTransitionOrientation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import SteklovLean.SmoothInverseFromDifferentiable

@[expose] public section

/-! # Smooth conformal puncture data from an article regular end

The reusable regular-end carrier deliberately retains only the C2 immersion
regularity needed by the geometric construction.  The article assumes a
smooth proper minimal immersion. This file uses smoothness of the original map
and the constructed C2 end inverse to upgrade the conformal end: both directions of
the puncture chart are smooth, its positive conformal factor is a named smooth
function, and the chosen Cartesian orientation has positive Jacobian.
-/

noncomputable section
open Set Metric Manifold Bundle InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.RegularEndSmoothConformalEnd

set_option linter.unusedSectionVars false
open ImmersionCoordinates RegularEndGraph RegularEndSmoothParametrization
open RegularEndHorizontalClosedForm RegularEndHorizontalPeriod
open HorizontalConjugateMetric PlanarFluxPrimitive
open ExteriorGraphImmersionWitness
open RegularEndArticleCarrier RegularEndCompactCore RegularEndClosedTail
open RegularEndCartesianParametrization RegularEndPhysicalChart
open ExteriorPunctureChart
open RegularEndCartesianRestriction RegularEndConformalEmbedding
open RegularEndConjugateAsymptotics
open RegularEndOrderOneAdmissibility
open PuncturedInverseRemainder RegularEndCoordinateGrowth
open HigherOrderPuncturePrincipalParts
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- Smooth height gives a smooth horizontal conjugate one-form. -/
theorem contDiffOn_horizontalConjugateForm_top {f : GraphBase → ℝ} {U : Set GraphBase}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (horizontalConjugateForm f) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf |>.2
  have hp := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 0))
  have hq := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 1))
  have hs : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt
      (1 + (fderiv ℝ f z (polarCoordinateOrthonormalBasis 0)) ^ 2 +
        (fderiv ℝ f z (polarCoordinateOrthonormalBasis 1)) ^ 2)) U :=
    ((contDiffOn_const.add (hp.pow 2)).add (hq.pow 2)).sqrt
      (fun z _ ↦ by positivity)
  have hflux : ∀ i : Fin 2, ContDiffOn ℝ ∞ (horizontalFlux f i) U := by
    intro i
    unfold horizontalFlux
    split
    · exact (contDiffOn_const.add (hq.pow 2)).div hs (fun z _ ↦ by positivity)
    · exact (hp.mul hq).neg.div hs (fun z _ ↦ by positivity)
  unfold horizontalConjugateForm PlanarFluxPrimitive.rotatedForm
  exact ((hflux 1).neg.smul contDiffOn_const).add
    ((hflux 0).smul contDiffOn_const)

/-- A function with a smooth prescribed derivative on an open set is smooth. -/
theorem contDiffOn_top_of_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {f' : E → E →L[ℝ] F}
    (hf' : ContDiffOn ℝ ∞ f' U)
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) :
    ContDiffOn ℝ ∞ f U := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hf'.congr (fun x hx ↦ (hf x hx).fderiv)

/-- The explicit horizontal coordinate pair preserves smoothness. -/
theorem contDiffOn_coordinateMap_top {u : GraphBase → ℝ} {U : Set GraphBase}
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (coordinateMap u) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp_contDiffOn
    (firstHorizontal.contDiff.contDiffOn.prodMk hu)

/-- The differential of the constructed coordinate pair is an equivalence. -/
theorem coordinateDerivativeEquiv {u f : GraphBase → ℝ} {x : GraphBase}
    (hu : HasFDerivAt u (horizontalConjugateForm f x) x) :
    ∃ L : GraphBase ≃L[ℝ] GraphBase,
      HasFDerivAt (coordinateMap u) (L : GraphBase →L[ℝ] GraphBase) x := by
  have hj := jacobian_pos hu
  rw [SteklovLean.PlanarLocalInverse.jacobian, firstHorizontal.fderiv, hu.fderiv] at hj
  let L := (SteklovLean.PlanarLocalInverse.pairEquiv
    polarCoordinateOrthonormalBasis.toBasis firstHorizontal
    (horizontalConjugateForm f x) (ne_of_gt hj)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  refine ⟨L, ?_⟩
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp x
    (firstHorizontal.hasFDerivAt.prodMk hu)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ rfl))

/-- A globally constructed exterior coordinate homeomorphism with smooth
forward coordinate and the exact nondegenerate differential has smooth inverse. -/
theorem contDiffOn_symm_top_of_coordinateMap
    (e : OpenPartialHomeomorph GraphBase GraphBase) {u f : GraphBase → ℝ}
    (he : ∀ x, e x = coordinateMap u x)
    (hce : ContDiffOn ℝ ∞ e e.source)
    (hdu : ∀ x ∈ e.source, HasFDerivAt u (horizontalConjugateForm f x) x) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  intro y hy
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  obtain ⟨L, hL⟩ := coordinateDerivativeEquiv (hdu x hx)
  have heq : (e : GraphBase → GraphBase) = coordinateMap u := funext he
  have hLe : HasFDerivAt e (L : GraphBase →L[ℝ] GraphBase) x := by
    rw [heq]
    exact hL
  exact (e.contDiffAt_symm hy hLe
    (hce.contDiffAt (e.open_source.mem_nhds hx))).contDiffWithinAt

/-- The graph metric factor is smooth whenever the height is smooth. -/
theorem contDiffOn_metricFactor_top {f : GraphBase → ℝ} {U : Set GraphBase}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (metricFactor f) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf |>.2
  have h0 := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 0))
  have h1 := hd.clm_apply (contDiffOn_const (c := polarCoordinateOrthonormalBasis 1))
  exact (contDiffOn_const.add (h1.pow 2)).div
    ((contDiffOn_const.add (h0.pow 2)).add (h1.pow 2)) (fun _ _ ↦ by positivity)

/-- Article-smooth height and the already constructed exact differential
upgrade the horizontal conjugate to smoothness without reconstructing it. -/
theorem contDiffOn_horizontalConjugate_top
    {f u : GraphBase → ℝ} {U : Set GraphBase} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hdu : ∀ x ∈ U, HasFDerivAt u (horizontalConjugateForm f x) x) :
    ContDiffOn ℝ ∞ u U :=
  contDiffOn_top_of_hasFDerivAt hU
    (contDiffOn_horizontalConjugateForm_top hU hf) hdu

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- A smooth height gives a smooth graph parametrization. -/
theorem graph_contMDiff_top {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ ∞ f {x | R < ‖x‖}) :
    letI := positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel 𝓘(ℝ, Ambient3) ∞
      (positiveExteriorGraphAmbient3 (R := R) f) := by
  let := positiveExteriorBaseChartedSpace R
  have hv : ContMDiff positiveExteriorGraphModel 𝓘(ℝ, GraphBase) ∞
      (Subtype.val : positiveExteriorBase R → GraphBase) :=
    contMDiff_isOpenEmbedding (I := positiveExteriorGraphModel)
      (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  intro x
  have hfAt := hf.contDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  have hL : ContDiff ℝ ∞ (Lce : (GraphBase × ℝ) → Ambient3) := Lce.contDiff
  have hLM : ContMDiff 𝓘(ℝ, GraphBase × ℝ) 𝓘(ℝ, Ambient3) ∞
      (Lce : (GraphBase × ℝ) → Ambient3) := hL.contMDiff
  have h := hLM.contMDiffAt.comp x
    ((hv x).prodMk_space (hfAt.contMDiffAt.comp x (hv x)))
  convert! h using 1

/-- The smooth-immersion premise of the article reflects smoothness of the
explicit graph into smoothness of the original end parametrization. -/
theorem chart_contMDiff_top
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ ∞ f {x | R < ‖x‖}) {U : Set M}
    (φ : positiveExteriorBase R ≃ₜ U)
    (frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3)
    (hgraph : ∀ x, frame (F.toFun (φ x : M)) =
      positiveExteriorGraphAmbient3 f x) :
    letI := positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel I ∞ (fun x ↦ (φ x : M)) := by
  let := positiveExteriorBaseChartedSpace R
  apply (ContMDiff.iff_comp_isImmersion hImm).mpr
  refine ⟨continuous_subtype_val.comp φ.continuous, ?_⟩
  have heq : F.toFun ∘ (fun x ↦ (φ x : M)) =
      frame.symm ∘ positiveExteriorGraphAmbient3 f := by
    funext x
    apply frame.injective
    simp only [Function.comp_apply, frame.apply_symm_apply, hgraph]
  rw [heq]
  have hframe : ContDiff ℝ ∞ (frame.symm : Ambient3 → Ambient3) :=
    frame.symm.toAffineIsometry.toContinuousAffineMap.contDiff
  exact hframe.contMDiff.comp (graph_contMDiff_top hf)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [IsManifold I ∞ M]

/-- Restricting an article-smooth height to the constructed tail retains
smoothness on the whole exterior base. -/
theorem restricted_height_contDiffOn_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f) :
    ContDiffOn ℝ ∞ D.f {x | D.R < ‖x‖} := by
  rw [hf]
  exact G.hf.mono (fun _ hx ↦ hRD.trans_lt hx)

/-- The actual restricted article chart is smooth when the article's ambient
immersion is supplied with its stated smooth-immersion structure. -/
theorem article_chart_contMDiff_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    letI := positiveExteriorBaseChartedSpace D.R
    ContMDiff positiveExteriorGraphModel I ∞ (fun x ↦ (D.chart x : M)) := by
  exact chart_contMDiff_top hImm (restricted_height_contDiffOn_top G D hRD hf)
    D.chart D.frame D.immersion_chart

/-- The global planar projection in an article end is smooth. -/
theorem frameBase_contMDiff_top_of_contMDiff (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiff I 𝓘(ℝ, GraphBase) ∞ (frameBase D) := by
  have hframe : ContMDiff 𝓘(ℝ, Ambient3) 𝓘(ℝ, Ambient3) ∞
      (D.frame : Ambient3 → Ambient3) := by
    exact D.frame.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  have hframed := hframe.comp hF
  have h0 := (ambientCoordinate 0).contMDiff.comp hframed
  have h1 := (ambientCoordinate 1).contMDiff.comp hframed
  have hp := h0.prodMk_space h1
  change ContMDiff I 𝓘(ℝ, GraphBase) ∞
    (fun p ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      ((D.frame (F.toFun p)) 0, (D.frame (F.toFun p)) 1))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.contDiff.contMDiff.comp hp

/-- Compatibility wrapper for the previous smooth-immersion interface. -/
theorem frameBase_contMDiff_top (D : ExteriorRegularGraphEnd F)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiff I 𝓘(ℝ, GraphBase) ∞ (frameBase D) :=
  frameBase_contMDiff_top_of_contMDiff D hImm.contMDiff

/-- The actual inverse projection is smooth in the fixed atlas at every end
point. Interiorness is derived from the constructed end chart, rather than
assuming the whole surface is boundaryless. -/
theorem frameBaseInChart_contDiffAt_top (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    {p : M} (hp : p ∈ D.endSet) :
    ContDiffAt ℝ ∞ (frameBase D ∘ (extChartAt I p).symm)
      (extChartAt I p p) := by
  have h := (contMDiffAt_iff.mp
    ((frameBase_contMDiff_top_of_contMDiff D hF) p)).2
  have hI := RegularEndCutoffWeight.isInteriorPoint_of_mem_end D hp
  have hnhds : Set.range I ∈ nhds (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp hI
  change ContDiffWithinAt ℝ ∞ (frameBase D ∘ (extChartAt I p).symm)
    (Set.range I) (extChartAt I p p) at h
  exact h.contDiffAt hnhds

/-- Smoothness of the original map upgrades the existing physical inverse
at every end point. The C² immersion is used only for the already established
C² chart; no separate smooth immersion structure is assumed. -/
theorem cartesianParam_contMDiffAt_top_of_contMDiff
    (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    {p : M} (hp : p ∈ D.endSet) :
    ContMDiffAt 𝓘(ℝ, GraphBase) I ∞ (cartesianParam D) (frameBase D p) := by
  let c := physicalChart D
  let q := extChartAt I p
  let y := frameBase D p
  let z := q p
  let a : GraphBase → GraphBase := frameBase D ∘ q.symm
  let b : GraphBase → GraphBase := q ∘ cartesianParam D
  have hy : y ∈ c.target := c.map_source hp
  have hinv : cartesianParam D y = p := c.left_inv hp
  have hqinv : q.symm z = p := q.left_inv (mem_extChartAt_source p)
  have haz : a z = y := by simp only [a, Function.comp_apply, hqinv, y]
  have ha : ContDiffAt ℝ ∞ a z := frameBaseInChart_contDiffAt_top D hF hp
  have hcart : ContMDiffAt 𝓘(ℝ, GraphBase) I 2 (cartesianParam D) y :=
    (contMDiffOn_cartesianParam D).contMDiffAt (c.open_target.mem_nhds hy)
  have hq : ContMDiffAt I 𝓘(ℝ, GraphBase) 2 q p :=
    (contMDiffOn_extChartAt (I := I) (x := p)).contMDiffAt
      (chart_source_mem_nhds H p)
  have hb : ContDiffAt ℝ 2 b y := by
    have hq' : ContMDiffAt I 𝓘(ℝ, GraphBase) 2 q (cartesianParam D y) := by
      rwa [hinv]
    exact (hq'.comp y hcart).contDiffAt
  have htarget : q.target ∈ nhds z := by
    have hrange : Set.range I ∈ nhds z :=
      mem_interior_iff_mem_nhds.mp
        (RegularEndCutoffWeight.isInteriorPoint_of_mem_end D hp)
    have h := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.mpr hrange] at h
  have hqin : ContinuousAt q.symm z := continuousAt_extChartAt_symm p
  have hqsource : q.symm ⁻¹' c.source ∈ nhds z := by
    apply hqin.preimage_mem_nhds
    rw [hqinv]
    exact c.open_source.mem_nhds hp
  have hleft : b ∘ a =ᶠ[nhds z] id := by
    filter_upwards [htarget, hqsource] with w hw hs
    change q (cartesianParam D (frameBase D (q.symm w))) = w
    rw [show cartesianParam D (frameBase D (q.symm w)) = q.symm w from c.left_inv hs]
    exact q.right_inv hw
  have hcartsource : cartesianParam D ⁻¹' q.source ∈ nhds y := by
    apply hcart.continuousAt.preimage_mem_nhds
    rw [hinv]
    exact extChartAt_source_mem_nhds p
  have hright : a ∘ b =ᶠ[nhds y] id := by
    filter_upwards [c.open_target.mem_nhds hy, hcartsource] with w hw hs
    change frameBase D (q.symm (q (cartesianParam D w))) = w
    rw [q.left_inv hs]
    exact c.right_inv hw
  have hsmooth : ContDiffAt ℝ ∞ b y := by
    have h := SmoothInverseFromDifferentiable.contDiffAt_inverse_of_eventuallyEq
      a b (by simp) ha (ha.differentiableAt (by simp))
      (by rw [haz]; exact hb.differentiableAt (by norm_num))
      hleft (by rw [haz]; exact hright)
    rwa [haz] at h
  apply contMDiffAt_iff.mpr
  refine ⟨hcart.continuousAt, ?_⟩
  rw [hinv]
  simpa only [b, q, y, mfld_simps, chartAt_self_eq] using
    (hsmooth.contDiffWithinAt (s := Set.univ))

/-- The physical inverse is smooth on its entire genuine exterior domain. -/
theorem cartesianParam_contMDiffOn_top_of_contMDiff
    (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ (cartesianParam D)
      {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
  intro x hx
  have hp : cartesianParam D x ∈ D.endSet := (physicalChart D).map_target hx
  have h := cartesianParam_contMDiffAt_top_of_contMDiff D hF hp
  rw [show frameBase D (cartesianParam D x) = x from
    (physicalChart D).right_inv hx] at h
  exact h.contMDiffWithinAt

/-- Both physical directions are smooth from the smoothness of the original map. -/
theorem physicalChart_contMDiff_top_of_contMDiff
    (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ (physicalChart D) (physicalChart D).source ∧
      ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ (physicalChart D).symm
        (physicalChart D).target :=
  ⟨(frameBase_contMDiff_top_of_contMDiff D hF).contMDiffOn,
    cartesianParam_contMDiffOn_top_of_contMDiff D hF⟩

/-- The total Cartesian parametrization inherited from the article chart is
smooth on its genuine exterior domain. -/
theorem cartesianParam_contMDiffOn_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ (cartesianParam D)
      {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
  let := positiveExteriorBaseChartedSpace D.R
  let b := (positiveExteriorBaseSubtypePartialDiffeomorph D.R).symm
  have hb : ContMDiffOn positiveExteriorGraphModel positiveExteriorGraphModel ∞ b
      {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
    have h := contMDiffOn_isOpenEmbedding_symm
      (I := positiveExteriorGraphModel) (n := (∞ : ℕ∞ω))
      (isOpen_positiveExteriorBase_set D.R).isOpenEmbedding_subtypeVal
    exact h.mono (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  exact (article_chart_contMDiff_top G D hRD hf hImm).comp_contMDiffOn hb

/-- Both directions of the original physical article chart are smooth. -/
theorem physicalChart_contMDiff_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ (physicalChart D) (physicalChart D).source ∧
      ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ (physicalChart D).symm
        (physicalChart D).target := by
  exact ⟨(frameBase_contMDiff_top D hImm).contMDiffOn,
    cartesianParam_contMDiffOn_top G D hRD hf hImm⟩

/-- The article height upgrades every Euclidean component of the already
constructed conformal chart, including its inverse and metric factor. -/
theorem conformalBase_contDiff_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    {u : GraphBase → ℝ} (e : OpenPartialHomeomorph GraphBase GraphBase)
    (he : ∀ x, e x = coordinateMap u x)
    (hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (hdu : ∀ x : positiveExteriorBase D.R,
      HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) :
    ContDiffOn ℝ ∞ u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (metricFactor D.f) {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
  let U : Set GraphBase := {x | D.R < ‖x‖ ∧ 1 < ‖x‖}
  have hU : IsOpen U := isOpen_positiveExteriorBase_set D.R
  have hfU : ContDiffOn ℝ ∞ D.f U :=
    (restricted_height_contDiffOn_top G D hRD hf).mono (fun _ hx ↦ hx.1)
  have hduU : ∀ x ∈ U, HasFDerivAt u (horizontalConjugateForm D.f x) x :=
    fun x hx ↦ hdu ⟨x, hx⟩
  have hu : ContDiffOn ℝ ∞ u U :=
    contDiffOn_horizontalConjugate_top hU hfU hduU
  have heTop : ContDiffOn ℝ ∞ e e.source := by
    have hcoord := (contDiffOn_coordinateMap_top hu).mono hsource
    exact hcoord.congr (fun x _ ↦ he x)
  have heiTop : ContDiffOn ℝ ∞ e.symm e.target :=
    contDiffOn_symm_top_of_coordinateMap e he heTop
      (fun x hx ↦ hduU x (hsource hx))
  exact ⟨hu, heTop, heiTop, contDiffOn_metricFactor_top hU hfU⟩

/-- Composition of the smooth physical and Euclidean charts gives a smooth
chart on the original surface in both directions. -/
theorem conformalPhysicalChart_contMDiff_top_of_contMDiff
    (D : ExteriorRegularGraphEnd F)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (e : OpenPartialHomeomorph GraphBase GraphBase)
    (hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    let c := (physicalChart D).trans e
    ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ c.symm c.target := by
  dsimp only
  let c := (physicalChart D).trans e
  obtain ⟨hphys, hphysi⟩ := physicalChart_contMDiff_top_of_contMDiff D hF
  refine ⟨?_, ?_⟩
  · exact he.contMDiffOn.comp (hphys.mono (fun _ hp ↦ hp.1))
      (fun _ hp ↦ hp.2)
  · exact hphysi.comp (hi.contMDiffOn.mono (fun _ hp ↦ hp.1))
      (fun _ hp ↦ hsource (e.map_target hp.1))

/-- Compatibility with the earlier smooth-immersion formulation. -/
theorem conformalPhysicalChart_contMDiff_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (e : OpenPartialHomeomorph GraphBase GraphBase)
    (hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    let c := (physicalChart D).trans e
    ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ c.symm c.target :=
  conformalPhysicalChart_contMDiff_top_of_contMDiff D hImm.contMDiff e hsource he hi

/-- Reciprocal complexification of a smooth physical exterior chart is a
smooth punctured-disk chart in both directions. -/
theorem punctureChart_contMDiff_top
    (c : OpenPartialHomeomorph M GraphBase)
    (p : OpenPartialHomeomorph M ℂ) {T : ℝ} (hT : 0 < T)
    (hct : c.target = {y | T < ‖y‖})
    (hp : ∀ q, p q = (baseComplex (c q))⁻¹)
    (hpi : ∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹))
    (hps : p.source = c.source)
    (hpt : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹})
    (hc : ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ c.symm c.target) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ p p.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p.symm p.target := by
  constructor
  · rw [hps]
    intro q hq
    have hcAt := hc.contMDiffAt (c.open_source.mem_nhds hq)
    have hbAt : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (baseComplex ∘ c) q :=
      baseComplex.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp q hcAt
    have hnonzero : baseComplex (c q) ≠ 0 := by
      have hcq := c.map_source hq
      rw [hct] at hcq
      change T < ‖c q‖ at hcq
      intro hzero
      have : c q = 0 := baseComplex.injective (by simpa using hzero)
      rw [this, norm_zero] at hcq
      linarith
    have hinv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z⁻¹) (baseComplex (c q)) :=
      contDiffAt_id.inv hnonzero
    have hcomp : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
        ((fun z : ℂ ↦ z⁻¹) ∘ baseComplex ∘ c) q :=
      hinv.contMDiffAt.comp q hbAt
    have heq : (p : M → ℂ) = (fun z : ℂ ↦ z⁻¹) ∘ baseComplex ∘ c := by
      funext x
      exact hp x
    rw [heq]
    exact hcomp.contMDiffWithinAt
  · intro z hz
    have hz' : z ≠ 0 ∧ ‖z‖ < T⁻¹ := by rwa [hpt] at hz
    have hzinv : baseComplex.symm z⁻¹ ∈ c.target := by
      rw [hct]
      change T < ‖baseComplex.symm z⁻¹‖
      rw [baseComplex.symm.norm_map, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hz'.1) hT).mp hz'.2
    have hInv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w⁻¹) z :=
      contDiffAt_id.inv hz'.1
    have hlin : ContDiffAt ℝ ∞ (fun w : ℂ ↦ baseComplex.symm w⁻¹) z :=
      baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hInv
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) I ∞
        (c.symm ∘ fun w : ℂ ↦ baseComplex.symm w⁻¹) z :=
      (hci.contMDiffAt (c.open_target.mem_nhds hzinv)).comp z hlin.contMDiffAt
    have heq : (p.symm : ℂ → M) =
        c.symm ∘ fun w : ℂ ↦ baseComplex.symm w⁻¹ := by
      funext w
      exact hpi w
    rw [heq]
    exact hcomp.contMDiffWithinAt

/-- The conformal coefficient in the puncture coordinate.  The factor
`‖z‖^4` is the reciprocal map's exact fourth-power scale. -/
def punctureMetricFactor (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph GraphBase GraphBase) (z : ℂ) : ℝ :=
  ‖z‖ ^ 4 * metricFactor D.f (e.symm (baseComplex.symm z⁻¹))

/-- The puncture-coordinate metric factor is smooth on the punctured disk. -/
theorem punctureMetricFactor_contDiffOn_top
    (G : ArticleRegularGraphEnd F) (D : ExteriorRegularGraphEnd F)
    (hRD : G.R ≤ D.R) (hf : D.f = G.f)
    (e : OpenPartialHomeomorph GraphBase GraphBase) {T : ℝ} (hT : 0 < T)
    (het : e.target = {y | T < ‖y‖})
    (hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖})
    (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (punctureMetricFactor D e)
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹} := by
  intro z hz
  have hz0 : z ≠ 0 := hz.1
  have hy : baseComplex.symm z⁻¹ ∈ e.target := by
    rw [het]
    change T < ‖baseComplex.symm z⁻¹‖
    rw [baseComplex.symm.norm_map, norm_inv]
    exact (lt_inv_comm₀ (norm_pos_iff.mpr hz0) hT).mp hz.2
  have hx : e.symm (baseComplex.symm z⁻¹) ∈ e.source := e.map_target hy
  have hInv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w⁻¹) z := contDiffAt_id.inv hz0
  have hlin : ContDiffAt ℝ ∞ (fun w : ℂ ↦ baseComplex.symm w⁻¹) z :=
    baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hInv
  have hread : ContDiffAt ℝ ∞
      (fun w : ℂ ↦ e.symm (baseComplex.symm w⁻¹)) z :=
    (hi.contDiffAt (e.open_target.mem_nhds hy)).comp z hlin
  let U : Set GraphBase := {x | D.R < ‖x‖ ∧ 1 < ‖x‖}
  have hU : IsOpen U := isOpen_positiveExteriorBase_set D.R
  have hfU : ContDiffOn ℝ ∞ D.f U :=
    (restricted_height_contDiffOn_top G D hRD hf).mono (fun _ hx ↦ hx.1)
  have hfactor : ContDiffOn ℝ ∞ (metricFactor D.f) U :=
    contDiffOn_metricFactor_top hU hfU
  have hfactorRead : ContDiffAt ℝ ∞
      (fun w : ℂ ↦ metricFactor D.f (e.symm (baseComplex.symm w⁻¹))) z :=
    by
      have hc := (hfactor.contDiffAt (hU.mem_nhds (hsource hx))).comp z hread
      convert hc using 1
      funext w
      rfl
  have hnorm : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z :=
    contDiffAt_norm ℝ hz0
  exact ((hnorm.pow 4).mul hfactorRead).contDiffWithinAt

/-- The puncture metric factor is strictly positive. -/
theorem punctureMetricFactor_pos
    (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph GraphBase GraphBase) {z : ℂ} (hz : z ≠ 0) :
    0 < punctureMetricFactor D e z := by
  unfold punctureMetricFactor
  exact mul_pos (pow_pos (norm_pos_iff.mpr hz) _) (metricFactor_pos D.f _)

/-- The named puncture factor equals the coefficient produced by the physical
metric calculation. -/
theorem physicalFactor_eq_punctureMetricFactor
    (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph GraphBase GraphBase) {z : ℂ}
    (hy : baseComplex.symm z⁻¹ ∈ e.target) :
    (‖e (e.symm (baseComplex.symm z⁻¹))‖⁻¹) ^ 4 *
        metricFactor D.f (e.symm (baseComplex.symm z⁻¹)) =
      punctureMetricFactor D e z := by
  rw [e.right_inv hy]
  unfold punctureMetricFactor
  rw [baseComplex.symm.norm_map, norm_inv]
  simp

/-- At a physical point of the end, the named puncture factor is exactly the
coefficient in the previously proved metric identity. -/
theorem punctureMetricFactor_physicalPoint
    (D : ExteriorRegularGraphEnd F)
    {e : OpenPartialHomeomorph GraphBase GraphBase}
    {c : OpenPartialHomeomorph M GraphBase}
    {p : OpenPartialHomeomorph M ℂ}
    {T : ℝ} (hT : 0 < T) (het : e.target = {y | T < ‖y‖})
    (hceq : c = (physicalChart D).trans e)
    (hp : ∀ q, p q = (baseComplex (c q))⁻¹)
    (x : positiveExteriorBase D.R) (hx : x.1 ∈ e.source) :
    punctureMetricFactor D e (p (D.chart x : M)) =
      (‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1 := by
  have hex : e x.1 ∈ e.target := e.map_source hx
  have hne : baseComplex (e x.1) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [baseComplex.norm_map]
    rw [het] at hex
    change T < ‖e x.1‖ at hex
    exact hT.trans hex
  rw [hp, hceq]
  change punctureMetricFactor D e ((baseComplex (e (frameBase D (D.chart x : M))))⁻¹) = _
  rw [frameBase_chart]
  unfold punctureMetricFactor
  rw [norm_inv, baseComplex.norm_map]
  have hbinv : baseComplex.symm ((baseComplex (e x.1))⁻¹)⁻¹ = e x.1 := by
    rw [inv_inv, baseComplex.symm_apply_apply]
  rw [hbinv, e.left_inv hx]

/-- Complex reciprocal, the last step in the puncture coordinate, preserves
the complex orientation away from zero. -/
theorem det_fderiv_reciprocal_pos {z : ℂ} (hz : z ≠ 0) :
    0 < (fderiv ℝ (fun w : ℂ ↦ w⁻¹) z).det := by
  exact ConformalTransitionOrientation.det_fderiv_pos_of_differentiableAt_complex_of_conformalAt
    (hasDerivAt_inv hz).differentiableAt
    (HuberOssermanBridge.conformalAt_reciprocal z hz)

/-- The smooth conformal puncture data required by item (1) of the article's
regular-end lemma.  The orientation field is an explicit positive Jacobian
certificate in the original Cartesian frame. -/
structure ArticleSmoothPunctureData (G : ArticleRegularGraphEnd F) where
  S : ℝ
  hRS : G.R ≤ S
  D : ExteriorRegularGraphEnd F
  radius_eq : D.R = S
  height_eq : D.f = G.f
  logRate_eq : D.a = G.a
  constant_eq : D.b = G.b
  dipole_eq : D.C = G.C
  endSet_eq : D.endSet = restrictedEnd hRS G.chart
  u : GraphBase → ℝ
  e : OpenPartialHomeomorph GraphBase GraphBase
  c : OpenPartialHomeomorph M GraphBase
  puncture : OpenPartialHomeomorph M ℂ
  e_eq : ∀ x, e x = coordinateMap u x
  c_eq : c = (physicalChart D).trans e
  e_target : e.target = {y | targetRadius D < ‖y‖}
  e_source_subset : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖}
  derivative : ∀ x : positiveExteriorBase D.R,
    HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1
  puncture_eq : ∀ q, puncture q = (baseComplex (c q))⁻¹
  puncture_inv_eq : ∀ z, puncture.symm z = c.symm (baseComplex.symm z⁻¹)
  puncture_source : puncture.source = c.source
  puncture_target : puncture.target =
    {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹}
  puncture_source_subset_end : puncture.source ⊆ D.endSet
  inverse_normal_form : ∀ z ∈ puncture.target,
    baseComplex (frameBase D (puncture.symm z)) = z⁻¹ + remainder e z
  inverse_remainder_bound : ∀ z ∈ puncture.target,
    ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖
  puncture_tail :
    {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆
      puncture.source
  u_smooth : ContDiffOn ℝ ∞ u {x | D.R < ‖x‖ ∧ 1 < ‖x‖}
  e_smooth : ContDiffOn ℝ ∞ e e.source
  e_inv_smooth : ContDiffOn ℝ ∞ e.symm e.target
  c_smooth : ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ c c.source
  c_inv_smooth : ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ c.symm c.target
  puncture_smooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ puncture puncture.source
  puncture_inv_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ puncture.symm puncture.target
  factor_smooth : ContDiffOn ℝ ∞ (punctureMetricFactor D e) puncture.target
  factor_pos : ∀ z ∈ puncture.target, 0 < punctureMetricFactor D e z
  framed_admissible : FrameCoordinatesAdmissible D puncture (targetRadius D)⁻¹
  original_admissible :
    AmbientLinearCoordinatesAdmissible (F := F) puncture (targetRadius D)⁻¹
  oriented : ∀ x ∈ e.source,
    0 < SteklovLean.PlanarLocalInverse.jacobian
      polarCoordinateOrthonormalBasis.toBasis firstHorizontal u x
  reciprocal_oriented : ∀ z : ℂ, z ≠ 0 →
    0 < (fderiv ℝ (fun w : ℂ ↦ w⁻¹) z).det
  metric_conformal :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨metric.toRiemannianMetric⟩
    ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
      ∀ a b : GraphBase,
        inner ℝ
          (mvfderiv I puncture (D.chart x : M)
            (RegularEndTangentFrame.tangentFrame D x a))
          (mvfderiv I puncture (D.chart x : M)
            (RegularEndTangentFrame.tangentFrame D x b)) =
          punctureMetricFactor D e (puncture (D.chart x : M)) *
            inner ℝ (RegularEndTangentFrame.tangentFrame D x a)
              (RegularEndTangentFrame.tangentFrame D x b)

/-- Smoothness of the original immersion map upgrades the constructed C2
puncture chart and metric factor to the full smooth conformal data. -/
theorem articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff
    (G : ArticleRegularGraphEnd F)
    (hgraphEquation : ∀ D : ExteriorRegularGraphEnd F,
      RegularEndMinimalHeightTrace.MinimalGraphEquation D)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    Nonempty (ArticleSmoothPunctureData G) := by
  obtain ⟨S, hRS, D, hD, hcarrier⟩ := exists_exterior_carrier G
  obtain ⟨hGR, hS1, hf, hframe, ha, hb, hC, hend, hchart⟩ := hcarrier
  obtain ⟨u, e, c, p, ψ, h₁, h₂,
    heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu, hm, hH,
    hphysical, hR, hone, hp, hpi, hps, hpt, hphysicalTail, hpc, hpic,
    hψ0, hψa, h₁a, h₂a, hrema, hremh, hremder, hmetric, hnormal⟩ :=
      SteklovLean.RegularEndPoleNormalForm.exists_original_pole_normal_form_of_minimalGraphEquation
        D (hgraphEquation D)
  have hRD : G.R ≤ D.R := by rw [hD]; exact hRS
  obtain ⟨huTop, heTop, hiTop, hfactorBaseTop⟩ :=
    conformalBase_contDiff_top G D hRD hf e heq hs hdu
  obtain ⟨hcTop, hciTop⟩ :=
    conformalPhysicalChart_contMDiff_top_of_contMDiff D hF e hs heTop hiTop
  have hcTop' : ContMDiffOn I 𝓘(ℝ, GraphBase) ∞ c c.source := by
    rw [hceq]
    exact hcTop
  have hciTop' : ContMDiffOn 𝓘(ℝ, GraphBase) I ∞ c.symm c.target := by
    rw [hceq]
    exact hciTop
  have hT : 0 < targetRadius D := inv_pos.mp hR
  obtain ⟨hpTop, hpiTop⟩ := punctureChart_contMDiff_top c p hT
    (hct.trans het) hp hpi hps hpt hcTop' hciTop'
  have hmuTop : ContDiffOn ℝ ∞ (punctureMetricFactor D e) p.target := by
    rw [hpt]
    exact punctureMetricFactor_contDiffOn_top G D hRD hf e hT het hs hiTop
  have hmuPos : ∀ z ∈ p.target, 0 < punctureMetricFactor D e z := by
    intro z hz
    have hz' : z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹ := by rwa [hpt] at hz
    exact punctureMetricFactor_pos D e hz'.1
  have hpSource : p.source ⊆ D.endSet := by
    intro q hq
    rw [hps, hcs] at hq
    exact hq.1
  have hinverseNormal : ∀ z ∈ p.target,
      baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
    intro z hz
    have hform := hnormal z hz
    rw [hform.2.1, hform.2.2.2.2.1]
    ring
  have hinverseBound : ∀ z ∈ p.target,
      ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ := by
    intro z hz
    exact (hnormal z hz).2.2.2.2.2.1
  have hadm : FrameCoordinatesAdmissible D p (targetRadius D)⁻¹ := by
    change _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro l
      refine ⟨2 * valueConstant D * (targetRadius D)⁻¹, ?_⟩
      intro z hz
      have hzTarget : z ∈ p.target := by
        rw [hpt]
        exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
      have hform := hnormal z hzTarget
      have hbase : baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
        rw [hform.2.1, hform.2.2.2.2.1]
        ring
      rw [show principalPart 1 ((fun _ : Unit ↦ realCoefficients) l) z = (z⁻¹).re by simp]
      change |(baseComplex (frameBase D (p.symm z))).re - (z⁻¹).re| ≤ _
      rw [hbase]
      have hre : |(remainder e z).re| ≤ ‖remainder e z‖ := Complex.abs_re_le_norm _
      have hzle : ‖z‖ ≤ (targetRadius D)⁻¹ :=
        le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.1)
      simpa only [Complex.add_re, add_sub_cancel_left] using
        hre.trans (hform.2.2.2.2.2.1.trans
          (mul_le_mul_of_nonneg_left hzle
            (mul_nonneg (by norm_num) (valueConstant_nonneg D))))
    · intro l
      refine ⟨2 * valueConstant D * (targetRadius D)⁻¹, ?_⟩
      intro z hz
      have hzTarget : z ∈ p.target := by
        rw [hpt]
        exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
      have hform := hnormal z hzTarget
      have hbase : baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
        rw [hform.2.1, hform.2.2.2.2.1]
        ring
      rw [show principalPart 1 ((fun _ : Unit ↦ imagCoefficients) l) z = (z⁻¹).im by simp]
      change |(baseComplex (frameBase D (p.symm z))).im - (z⁻¹).im| ≤ _
      rw [hbase]
      have him : |(remainder e z).im| ≤ ‖remainder e z‖ := Complex.abs_im_le_norm _
      have hzle : ‖z‖ ≤ (targetRadius D)⁻¹ :=
        le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.1)
      simpa only [Complex.add_im, add_sub_cancel_left] using
        him.trans (hform.2.2.2.2.2.1.trans
          (mul_le_mul_of_nonneg_left hzle
            (mul_nonneg (by norm_num) (valueConstant_nonneg D))))
    · intro l
      refine ⟨|D.a| * (2 * valueConstant D) + |D.b| + |D.C.1| + |D.C.2| + D.A₀, ?_⟩
      intro z hz
      have hzTarget : z ∈ p.target := by
        rw [hpt]
        exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
      let q : M := p.symm z
      let x : WithLp 2 (ℝ × ℝ) := frameBase D q
      have hqSource : q ∈ c.source := by
        rw [← hps]
        exact p.map_target hzTarget
      have hxSource : x ∈ e.source := by
        rw [hcs] at hqSource
        exact hqSource.2
      have hxFar : D.R < ‖x‖ ∧ 1 < ‖x‖ := hs hxSource
      have hxPos : 0 < ‖x‖ := zero_lt_one.trans hxFar.2
      have hyTarget : baseComplex.symm z⁻¹ ∈ c.target := by
        rw [hct, het]
        change targetRadius D < ‖baseComplex.symm z⁻¹‖
        rw [baseComplex.symm.norm_map, norm_inv]
        exact (lt_inv_comm₀ (norm_pos_iff.mpr hz.2) (inv_pos.mp hR)).mp
          (by simpa only [mem_ball, dist_zero_right] using hz.1)
      have heqPoint : e x = baseComplex.symm z⁻¹ := by
        have hcpoint : c q = e x := by
          rw [hceq]
          rfl
        rw [← hcpoint]
        dsimp only [q]
        rw [hpi]
        exact c.right_inv hyTarget
      have hsourceRadius : sourceRadius D < ‖x‖ := by
        rw [hes] at hxSource
        exact hxSource.1
      have htwo : 2 ≤ derivativeRadius D := by
        have hh := le_max_right (max (2 * D.R) 1)
          (2 * HorizontalConjugateError.errorConstant D + 2)
        change 2 ≤ max (max (2 * D.R) 1)
          (2 * HorizontalConjugateError.errorConstant D + 2)
        linarith [HorizontalConjugateError.errorConstant_nonneg D]
      have hfar : 2 * valueConstant D ≤ ‖x‖ ^ 2 := by
        dsimp only [sourceRadius] at hsourceRadius
        have : 2 + 2 * valueConstant D < ‖x‖ := by linarith
        nlinarith [sq_nonneg (‖x‖ - 1)]
      have hlog0 := NearIdentityRadius.log_radius_error hxPos hfar (hm x hxSource).1
      have hlog : |Real.log ‖x‖ + Real.log ‖z‖| ≤ 2 * valueConstant D := by
        have hbound : 2 * valueConstant D / ‖x‖ ^ 2 ≤ 2 * valueConstant D := by
          apply div_le_self
          · exact mul_nonneg (by norm_num) (valueConstant_nonneg D)
          · nlinarith
        have hrewrite : Real.log ‖e x‖ = -Real.log ‖z‖ := by
          rw [heqPoint, baseComplex.symm.norm_map, norm_inv, Real.log_inv]
        rw [hrewrite] at hlog0
        have habs : |-Real.log ‖z‖ - Real.log ‖x‖| =
            |Real.log ‖x‖ + Real.log ‖z‖| := by
          rw [show -Real.log ‖z‖ - Real.log ‖x‖ =
            -(Real.log ‖x‖ + Real.log ‖z‖) by ring, abs_neg]
        rw [habs] at hlog0
        exact hlog0.trans hbound
      let dip : ℝ :=
        (D.C.1 * (WithLp.ofLp x).1 + D.C.2 * (WithLp.ofLp x).2) / ‖x‖ ^ 2
      let res : ℝ := cartesianRegularResidual D.f D.a D.b D.C x
      have hres : |res| ≤ D.A₀ := by
        have hraw := D.residual_value ⟨x, hxFar.1⟩
        have hraw' : |res| ≤ D.A₀ / ‖x‖ ^ 2 := by
          simpa only [res] using hraw
        exact hraw'.trans (by
          apply div_le_self D.hA₀
          nlinarith)
      have hdip : |dip| ≤ |D.C.1| + |D.C.2| := by
        have hnum := abs_cartesianDipoleNumerator_le_norm_mul D.C x
        have hnorm : 0 ≤ |D.C.1| + |D.C.2| := by positivity
        dsimp only [dip]
        rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
        calc
          |D.C.1 * (WithLp.ofLp x).1 + D.C.2 * (WithLp.ofLp x).2| / ‖x‖ ^ 2 ≤
              ((|D.C.1| + |D.C.2|) * ‖x‖) / ‖x‖ ^ 2 := by
                exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = (|D.C.1| + |D.C.2|) / ‖x‖ := by field_simp
          _ ≤ |D.C.1| + |D.C.2| := div_le_self hnorm hxFar.2.le
      rw [show principalPart 1 ((fun _ : Unit ↦ verticalCoefficients D.a) l) z =
        D.a * (-Real.log ‖z‖) by simp]
      change |D.f x - D.a * (-Real.log ‖z‖)| ≤ _
      have hdecomp : D.f x - D.a * (-Real.log ‖z‖) =
          res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b + dip := by
        dsimp only [res, dip, cartesianRegularResidual, cartesianRegularLeading]
        ring
      rw [hdecomp]
      calc
        |res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b + dip| ≤
            |res| + |D.a * (Real.log ‖x‖ + Real.log ‖z‖)| + |D.b| + |dip| := by
              have h₁ := abs_add_le
                (res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b) dip
              have h₂ := abs_add_le
                (res + D.a * (Real.log ‖x‖ + Real.log ‖z‖)) D.b
              have h₃ := abs_add_le res (D.a * (Real.log ‖x‖ + Real.log ‖z‖))
              linarith
        _ ≤ D.A₀ + (|D.a| * (2 * valueConstant D)) + |D.b| +
            (|D.C.1| + |D.C.2|) := by
              rw [abs_mul]
              gcongr
        _ = |D.a| * (2 * valueConstant D) + |D.b| + |D.C.1| + |D.C.2| + D.A₀ := by
              ring
  have horiginal : AmbientLinearCoordinatesAdmissible (F := F) p
      (targetRadius D)⁻¹ :=
    ambientLinearCoordinatesAdmissible_of_frame D p (targetRadius D)⁻¹
      hpt hpSource hadm
  have horiented : ∀ x ∈ e.source,
      0 < SteklovLean.PlanarLocalInverse.jacobian
        polarCoordinateOrthonormalBasis.toBasis firstHorizontal u x :=
    fun x hx ↦ (hm x hx).2.1
  have hmetricNamed :
      let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
      let : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
        ⟨metric.toRiemannianMetric⟩
      ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
        ∀ a b : GraphBase,
          inner ℝ
            (mvfderiv I p (D.chart x : M)
              (RegularEndTangentFrame.tangentFrame D x a))
            (mvfderiv I p (D.chart x : M)
              (RegularEndTangentFrame.tangentFrame D x b)) =
            punctureMetricFactor D e (p (D.chart x : M)) *
              inner ℝ (RegularEndTangentFrame.tangentFrame D x a)
                (RegularEndTangentFrame.tangentFrame D x b) := by
    dsimp only
    intro x hx a b
    have hmtr := (hmetric x hx).2 a b
    rw [punctureMetricFactor_physicalPoint D hT het hceq hp x hx]
    exact hmtr
  exact ⟨{
    S := S
    hRS := hRS
    D := D
    radius_eq := hD
    height_eq := hf
    logRate_eq := ha
    constant_eq := hb
    dipole_eq := hC
    endSet_eq := hend
    u := u
    e := e
    c := c
    puncture := p
    e_eq := heq
    c_eq := hceq
    e_target := het
    e_source_subset := hs
    derivative := hdu
    puncture_eq := hp
    puncture_inv_eq := hpi
    puncture_source := hps
    puncture_target := hpt
    puncture_source_subset_end := hpSource
    inverse_normal_form := hinverseNormal
    inverse_remainder_bound := hinverseBound
    puncture_tail := hphysicalTail
    u_smooth := huTop
    e_smooth := heTop
    e_inv_smooth := hiTop
    c_smooth := hcTop'
    c_inv_smooth := hciTop'
    puncture_smooth := hpTop
    puncture_inv_smooth := hpiTop
    factor_smooth := hmuTop
    factor_pos := hmuPos
    framed_admissible := hadm
    original_admissible := horiginal
    oriented := horiented
    reciprocal_oriented := fun _ hz ↦ det_fderiv_reciprocal_pos hz
    metric_conformal := hmetricNamed }⟩

/-- Compatibility wrapper for the previously required smooth-immersion input. -/
theorem articleSmoothPunctureData_nonempty_of_minimalGraphEquation
    (G : ArticleRegularGraphEnd F)
    (hgraphEquation : ∀ D : ExteriorRegularGraphEnd F,
      RegularEndMinimalHeightTrace.MinimalGraphEquation D)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    Nonempty (ArticleSmoothPunctureData G) :=
  articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff
    G hgraphEquation hImm.contMDiff

/-- The geometric-minimality formulation of
`articleSmoothPunctureData_nonempty_of_minimalGraphEquation`. -/
theorem articleSmoothPunctureData_nonempty
    (G : ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    Nonempty (ArticleSmoothPunctureData G) :=
  articleSmoothPunctureData_nonempty_of_minimalGraphEquation G
    (fun D ↦ RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal) hImm

/-- A finite family of article ends admits simultaneous smooth puncture data. -/
theorem finite_articleSmoothPunctureData_nonempty_of_contMDiff
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    Nonempty (∀ l : J, ArticleSmoothPunctureData (G l)) :=
  ⟨fun l ↦ Classical.choice
    (articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff
      (G l) (fun D ↦ RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal
        D hE hminimal) hF)⟩

/-- Compatibility with the earlier smooth-immersion interface. -/
theorem finite_articleSmoothPunctureData_nonempty
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    Nonempty (∀ l : J, ArticleSmoothPunctureData (G l)) := by
  exact ⟨fun l ↦ Classical.choice
    (articleSmoothPunctureData_nonempty (G l) hE hminimal hImm)⟩

/-- The original-coordinate expansions use the very same smooth puncture
charts and assemble into the article's finite-family coefficient relation. -/
theorem finite_smooth_original_coordinate_hasCoefficients
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (data : ∀ l : J, ArticleSmoothPunctureData (G l))
    (L : Ambient3 →L[ℝ] ℝ) :
    ∃ coeff : Coefficients J (fun _ ↦ 1),
      HasCoefficients (fun _ : J ↦ 1)
        (fun l ↦ (targetRadius (data l).D)⁻¹)
        (fun l z ↦ ambientLinearReading (F := F) (data l).puncture L z) coeff := by
  have hlocal : ∀ l : J, ∃ coeff : Fin 3 → ℝ,
      HasCoefficients (fun _ : Unit ↦ 1)
        (fun _ : Unit ↦ (targetRadius (data l).D)⁻¹)
        (fun _ z ↦ ambientLinearReading (F := F) (data l).puncture L z)
        (fun _ ↦ coeff) := fun l ↦ (data l).original_admissible L
  let coeff : Coefficients J (fun _ ↦ 1) := fun l ↦ Classical.choose (hlocal l)
  refine ⟨coeff, ?_⟩
  intro l
  simpa only [coeff] using (Classical.choose_spec (hlocal l)) ()

/-- Every ambient coordinate belongs to the literal smooth harmonic space
using the same smooth conformal puncture charts. -/
theorem immersionCoordinate_mem_smooth_puncture_paperHarmonicSpace_of_contMDiff
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (data : ∀ l : J, ArticleSmoothPunctureData (G l))
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (i : Fin 3) :
    C2Immersion.immersionCoordinate F i ∈
      ConformalSmoothHarmonicSpace.paperHarmonicSpace I (fun _ : J ↦ 1)
        (fun l ↦ (targetRadius (data l).D)⁻¹)
        (fun l ↦ (data l).puncture)
        (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) := by
  rw [ConformalSmoothHarmonicSpace.mem_paperHarmonicSpace_iff]
  refine ⟨RegularEndCoordinatePaperHarmonicSpace.immersionCoordinate_contMDiff_top
    hF i, ?_, ?_⟩
  · exact RegularEndCoordinatePaperHarmonicSpace.intrinsicLaplacianOf_immersionCoordinate_eq_zero
      hE hminimal i
  · simpa [ConformalGlobalAdmissibleSpace.chartReadings, ambientLinearReading,
      C2Immersion.immersionCoordinate] using
      finite_smooth_original_coordinate_hasCoefficients G data (ambientCoordinate i)

/-- Compatibility with the earlier smooth-immersion interface. -/
theorem immersionCoordinate_mem_smooth_puncture_paperHarmonicSpace
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (data : ∀ l : J, ArticleSmoothPunctureData (G l))
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (i : Fin 3) :
    C2Immersion.immersionCoordinate F i ∈
      ConformalSmoothHarmonicSpace.paperHarmonicSpace I (fun _ : J ↦ 1)
        (fun l ↦ (targetRadius (data l).D)⁻¹)
        (fun l ↦ (data l).puncture)
        (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) :=
  immersionCoordinate_mem_smooth_puncture_paperHarmonicSpace_of_contMDiff
    G data hE hminimal hImm.contMDiff i

/-- Final simultaneous endpoint for item (1) and the `N_l = 1` conclusion:
all ends use smooth positively oriented conformal puncture charts, and all
three coordinates lie in the corresponding literal article space `H`. -/
theorem exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace_of_contMDiff
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ∃ data : ∀ l : J, ArticleSmoothPunctureData (G l),
      ∀ i : Fin 3,
        C2Immersion.immersionCoordinate F i ∈
          ConformalSmoothHarmonicSpace.paperHarmonicSpace I (fun _ : J ↦ 1)
            (fun l ↦ (targetRadius (data l).D)⁻¹)
            (fun l ↦ (data l).puncture)
            (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) := by
  let data : ∀ l : J, ArticleSmoothPunctureData (G l) :=
    Classical.choice (finite_articleSmoothPunctureData_nonempty_of_contMDiff G hE hminimal hF)
  exact ⟨data, fun i ↦
    immersionCoordinate_mem_smooth_puncture_paperHarmonicSpace_of_contMDiff
      G data hE hminimal hF i⟩

/-- Compatibility with the earlier smooth-immersion interface. -/
theorem exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ GraphBase = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hImm : IsImmersion I 𝓘(ℝ, Ambient3) ∞ F.toFun) :
    ∃ data : ∀ l : J, ArticleSmoothPunctureData (G l),
      ∀ i : Fin 3,
        C2Immersion.immersionCoordinate F i ∈
          ConformalSmoothHarmonicSpace.paperHarmonicSpace I (fun _ : J ↦ 1)
            (fun l ↦ (targetRadius (data l).D)⁻¹)
            (fun l ↦ (data l).puncture)
            (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) :=
  exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace_of_contMDiff
    G hE hminimal hImm.contMDiff

end SteklovLean.RegularEndSmoothConformalEnd

section AxiomCheck

open SteklovLean.RegularEndSmoothConformalEnd

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace_of_contMDiff

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.cartesianParam_contMDiffAt_top_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartesianParam_contMDiffAt_top_of_contMDiff

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.physicalChart_contMDiff_top_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physicalChart_contMDiff_top_of_contMDiff

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms articleSmoothPunctureData_nonempty_of_minimalGraphEquation_of_contMDiff

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.frameBase_contMDiff_top_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frameBase_contMDiff_top_of_contMDiff

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.articleSmoothPunctureData_nonempty_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms articleSmoothPunctureData_nonempty_of_minimalGraphEquation

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.articleSmoothPunctureData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms articleSmoothPunctureData_nonempty

/-- info: 'SteklovLean.RegularEndSmoothConformalEnd.exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_family_smoothPunctures_all_coordinates_mem_paperHarmonicSpace

end AxiomCheck
