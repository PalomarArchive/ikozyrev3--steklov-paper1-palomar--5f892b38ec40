module

public import SteklovLean.RegularEndCoordinateHessianCompatibility
public import SteklovLean.RegularEndGraphMetricCompatibility

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Bundle RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateHessianCompatibility

open RegularEndSmoothParametrization
open HuberOssermanGraphCarrier
open ImmersionCoordinates
open ImmersionGaussFormula ImmersionGaussTensoriality
open ImmersionNormalProjection ImmersionPointwiseSecondFundamentalForm
open ImmersionSecondFundamentalFormSymmetry
open NormalSecondChain
open ImmersionDifferentialInjective ImmersionInducedMetric ImmersionLeviCivita
open ImmersionPullbackMetric
open ImmersionCoordinateHessian
open RegularEndGraph RegularEndCoordinateGrowth
open MinimalCoordinateTrace RegularEndCoordinateGradientNorm
open RegularEndCoordinateHessianNorm
open RegularEndFirstDerivativeCompatibility
open RegularEndGraphMetricCompatibility
open RegularEndGraphTransportConstructor
open RegularEndCoordinateStrongW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

theorem C2SmoothImmersedRegularGraphEndIdentification.target_isInterior
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    I.IsInteriorPoint (G.toSmooth.cartesianParam I x) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  apply ((G.toSmooth.cartesianParam_isLocalDiffeomorph x).isInteriorPoint_iff
    (by norm_num)).mp
  simp [ModelWithCorners.IsInteriorPoint, positiveExteriorGraphModel]

theorem C2SmoothImmersedRegularGraphEndIdentification.immersionInChart_contDiffAt
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    ContDiffAt ℝ 2
      (ImmersionSecondFundamentalFormSymmetry.immersionInChart F
        (G.toSmooth.cartesianParam I x))
      (extChartAt I (G.toSmooth.cartesianParam I x)
        (G.toSmooth.cartesianParam I x)) := by
  apply (ImmersionSecondFundamentalFormSymmetry.immersionInChart_contDiffWithinAt
    F (G.toSmooth.cartesianParam I x)).contDiffAt
  exact mem_interior_iff_mem_nhds.mp (G.target_isInterior x)

/-- The Cartesian end parametrization written in the fixed source and target charts. -/
def C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) : GraphBase → E :=
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  writtenInExtChartAt positiveExteriorGraphModel I x
    (G.toSmooth.cartesianParam I)

theorem C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart_contDiffAt
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ContDiffAt ℝ 2 (G.cartesianParamInChart x)
      (extChartAt positiveExteriorGraphModel x x) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  have hM := G.cartesianParam_contMDiff_two.contMDiffAt (x := x)
  have h := (contMDiffAt_iff
    (I := positiveExteriorGraphModel) (I' := I) (x := x)).1 hM
  have hwithin := h.2
  have hrange : range positiveExteriorGraphModel = (Set.univ : Set GraphBase) := by
    simp [positiveExteriorGraphModel]
  rw [hrange] at hwithin
  simpa [C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart,
    writtenInExtChartAt] using hwithin.contDiffAt Filter.univ_mem

@[simp]
theorem C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart_center
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    G.cartesianParamInChart x (extChartAt positiveExteriorGraphModel x x) =
      extChartAt I (G.toSmooth.cartesianParam I x)
        (G.toSmooth.cartesianParam I x) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  unfold C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart
  unfold writtenInExtChartAt
  simp only [Function.comp_apply]
  rw [show (extChartAt positiveExteriorGraphModel x).symm
      (extChartAt positiveExteriorGraphModel x x) = x by
    exact (extChartAt positiveExteriorGraphModel x).left_inv (by simp)]

theorem C2SmoothImmersedRegularGraphEndIdentification.chartFactorization_eventuallyEq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    (ImmersionSecondFundamentalFormSymmetry.immersionInChart F
        (G.toSmooth.cartesianParam I x) ∘ G.cartesianParamInChart x) =ᶠ[
      nhds (extChartAt positiveExteriorGraphModel x x)]
      graphAmbientParam f := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let P := G.toSmooth.cartesianParam I
  let y := extChartAt positiveExteriorGraphModel x x
  have hP : ContinuousAt P x :=
    (G.toSmooth.cartesianParam_isLocalDiffeomorph x).mdifferentiableAt
      (by norm_num) |>.continuousAt
  have hInv : ContinuousAt (extChartAt positiveExteriorGraphModel x).symm y :=
    continuousAt_extChartAt_symm x
  have hQ : ContinuousAt (P ∘ (extChartAt positiveExteriorGraphModel x).symm) y := by
    have hxinv : (extChartAt positiveExteriorGraphModel x).symm y = x :=
      (extChartAt positiveExteriorGraphModel x).left_inv (by simp)
    exact hP.comp_of_eq hInv hxinv
  have hQsource :
      (P ∘ (extChartAt positiveExteriorGraphModel x).symm) ⁻¹'
          (extChartAt I (P x)).source ∈ nhds y := by
    have hxinv : (extChartAt positiveExteriorGraphModel x).symm y = x :=
      (extChartAt positiveExteriorGraphModel x).left_inv (by simp)
    have hsource : (extChartAt I (P x)).source ∈
        nhds ((P ∘ (extChartAt positiveExteriorGraphModel x).symm) y) := by
      have hQy : (P ∘ (extChartAt positiveExteriorGraphModel x).symm) y = P x :=
        congrArg P hxinv
      rw [hQy, extChartAt_source]
      exact chart_source_mem_nhds H (P x)
    exact hQ.preimage_mem_nhds hsource
  have hs : (extChartAt positiveExteriorGraphModel x).target ∈ nhds y :=
    by
      simpa [y, positiveExteriorGraphModel] using
        (extChartAt_target_mem_nhdsWithin (I := positiveExteriorGraphModel) x)
  filter_upwards [hs, hQsource] with z hz hPz
  let q := (extChartAt positiveExteriorGraphModel x).symm z
  have hqval : (q : GraphBase) = z := by
    have hright := (extChartAt positiveExteriorGraphModel x).right_inv hz
    change (((extChartAt positiveExteriorGraphModel x).symm z :
      positiveExteriorBase R) : GraphBase) = z
    simpa [positiveExteriorGraphModel] using hright
  have hleft : (extChartAt I (P x)).symm (extChartAt I (P x) (P q)) = P q :=
    (extChartAt I (P x)).left_inv hPz
  unfold ImmersionSecondFundamentalFormSymmetry.immersionInChart
  unfold C2SmoothImmersedRegularGraphEndIdentification.cartesianParamInChart
  unfold writtenInExtChartAt graphAmbientParam
  simp only [Function.comp_apply]
  rw [hleft]
  rw [G.toSmooth.immersion_cartesianParam I q]
  unfold positiveExteriorGraphAmbient3
  rw [hqval]
  rfl

theorem C2SmoothImmersedRegularGraphEndIdentification.ambientDifferentialChart_center_eq_fderiv
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    ambientDifferentialChart F (G.toSmooth.cartesianParam I x)
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) =
      fderiv ℝ (immersionInChart F (G.toSmooth.cartesianParam I x))
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) := by
  let p := G.toSmooth.cartesianParam I x
  have hrange : range I ∈ nhds (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (G.target_isInterior x)
  rw [ambientDifferentialChart_center_eq_fderivWithin]
  exact fderivWithin_of_mem_nhds hrange

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.pointwiseSecondFundamentalForm_eq_normal_fderiv
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R)
    (Y X : TangentSpace I (G.toSmooth.cartesianParam I x)) :
    (pointwiseSecondFundamentalForm F (G.toSmooth.cartesianParam I x) Y X : Ambient3) =
      normalComponent F (G.toSmooth.cartesianParam I x)
        (fderiv ℝ
          (fun z ↦ fderiv ℝ
            (immersionInChart F (G.toSmooth.cartesianParam I x)) z Y)
          (extChartAt I (G.toSmooth.cartesianParam I x)
            (G.toSmooth.cartesianParam I x)) X) := by
  have hrange : range I ∈ nhds (extChartAt I
      (G.toSmooth.cartesianParam I x) (G.toSmooth.cartesianParam I x)) :=
    mem_interior_iff_mem_nhds.mp (G.target_isInterior x)
  rw [pointwiseSecondFundamentalForm_apply]
  rw [pointwiseSecondFundamentalFormNormalRaw_coe]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv]
  have hsecond := fderivWithin_fderivWithin_eq_of_mem_nhds
    (𝕜 := ℝ) (f := immersionInChart F (G.toSmooth.cartesianParam I x)) hrange
  change normalComponent F (G.toSmooth.cartesianParam I x)
      (fderivWithin ℝ
        (fun z ↦ fderivWithin ℝ
          (immersionInChart F (G.toSmooth.cartesianParam I x)) (range I) z Y)
        (range I) (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) X) = _
  rw [show fderivWithin ℝ
      (fun z ↦ fderivWithin ℝ
        (immersionInChart F (G.toSmooth.cartesianParam I x)) (range I) z Y)
      (range I) (extChartAt I (G.toSmooth.cartesianParam I x)
        (G.toSmooth.cartesianParam I x)) X =
      fderiv ℝ (fun z ↦ fderiv ℝ
        (immersionInChart F (G.toSmooth.cartesianParam I x)) z Y)
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) X by
    have hAw : DifferentiableWithinAt ℝ
        (fderivWithin ℝ
          (immersionInChart F (G.toSmooth.cartesianParam I x)) (range I))
        (range I) (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) :=
      ((immersionInChart_contDiffWithinAt F (G.toSmooth.cartesianParam I x)).fderivWithin_right (m := 1)
        I.uniqueDiffOn (by norm_num) (mem_range_self _)).differentiableWithinAt one_ne_zero
    have hA : DifferentiableAt ℝ
        (fderiv ℝ (immersionInChart F (G.toSmooth.cartesianParam I x)))
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) :=
      ((G.immersionInChart_contDiffAt x).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hYw := fderivWithin_clm_apply I.uniqueDiffWithinAt_image hAw
      (differentiableWithinAt_const (c := Y))
    have hY := fderiv_clm_apply hA (differentiableAt_const (c := Y))
    calc
      fderivWithin ℝ
          (fun z ↦ fderivWithin ℝ
            (immersionInChart F (G.toSmooth.cartesianParam I x)) (range I) z Y)
          (range I) (extChartAt I (G.toSmooth.cartesianParam I x)
            (G.toSmooth.cartesianParam I x)) X =
          (fderivWithin ℝ
            (fderivWithin ℝ
              (immersionInChart F (G.toSmooth.cartesianParam I x)) (range I))
            (range I) (extChartAt I (G.toSmooth.cartesianParam I x)
              (G.toSmooth.cartesianParam I x)) X) Y := by
        simpa using congrArg (fun L ↦ L X) hYw
      _ = (fderiv ℝ
          (fderiv ℝ (immersionInChart F (G.toSmooth.cartesianParam I x)))
          (extChartAt I (G.toSmooth.cartesianParam I x)
            (G.toSmooth.cartesianParam I x)) X) Y :=
        congrArg (fun L : E →L[ℝ] E →L[ℝ] Ambient3 ↦ L X Y) hsecond
      _ = fderiv ℝ (fun z ↦ fderiv ℝ
          (immersionInChart F (G.toSmooth.cartesianParam I x)) z Y)
          (extChartAt I (G.toSmooth.cartesianParam I x)
            (G.toSmooth.cartesianParam I x)) X := by
        simpa using (congrArg (fun L ↦ L X) hY).symm]

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.ambientDifferentialChart_fderiv_cartesianParamInChart
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) (v : GraphBase) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ambientDifferentialChart F (G.toSmooth.cartesianParam I x)
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x))
        (fderiv ℝ (G.cartesianParamInChart x)
          (extChartAt positiveExteriorGraphModel x x) v) =
      graphAmbientToAmbient3CLM
        (graphDifferential (fderiv ℝ f x.1) v) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let p := G.toSmooth.cartesianParam I x
  let y := extChartAt positiveExteriorGraphModel x x
  let T := G.cartesianParamInChart x
  let φ := immersionInChart F p
  have hφ : ContDiffAt ℝ 2 φ (T y) := by
    rw [show T y = extChartAt I p p by
      exact G.cartesianParamInChart_center x]
    exact G.immersionInChart_contDiffAt x
  have hT : ContDiffAt ℝ 2 T y := G.cartesianParamInChart_contDiffAt x
  have hEq := (G.chartFactorization_eventuallyEq x).fderiv ( 𝕜 := ℝ)
  have hDeriv : fderiv ℝ (φ ∘ T) y = fderiv ℝ (graphAmbientParam f) y :=
    hEq.self_of_nhds
  have hchain : fderiv ℝ (φ ∘ T) y =
      (fderiv ℝ φ (T y)).comp (fderiv ℝ T y) :=
    fderiv_comp (f := T) (g := φ) (x := y)
      (hφ.differentiableAt (by norm_num))
      (hT.differentiableAt (by norm_num))
  rw [hchain] at hDeriv
  have hv := congrArg (fun L : GraphBase →L[ℝ] Ambient3 ↦ L v) hDeriv
  rw [show T y = extChartAt I p p by
    exact G.cartesianParamInChart_center x] at hv
  rw [← G.ambientDifferentialChart_center_eq_fderiv x] at hv
  have hgraph : fderiv ℝ (graphAmbientParam f) y =
      graphAmbientToAmbient3CLM.comp (graphDifferential (fderiv ℝ f y)) := by
    exact (graphAmbientToAmbient3CLM.hasFDerivAt.comp y
      (hasFDerivAt_graphMap
        ((hf.differentiable (by norm_num) y).hasFDerivAt))).fderiv
  rw [hgraph] at hv
  simpa [T, y, positiveExteriorGraphModel] using hv

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.ambientDifferential_eq_fderiv_immersionInChart
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    ambientDifferential F (G.toSmooth.cartesianParam I x) =
      fderiv ℝ (immersionInChart F (G.toSmooth.cartesianParam I x))
        (extChartAt I (G.toSmooth.cartesianParam I x)
          (G.toSmooth.cartesianParam I x)) := by
  let p := G.toSmooth.cartesianParam I x
  have hF : MDifferentiableAt I (modelWithCornersSelf ℝ Ambient3) F.toFun p :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  have hrange : range I ∈ nhds (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (G.target_isInterior x)
  unfold ambientDifferential mvfderiv
  apply ContinuousLinearMap.ext
  intro v
  change (mfderiv I (modelWithCornersSelf ℝ Ambient3) F.toFun p) v = _
  unfold mfderiv
  rw [if_pos hF]
  rw [fderivWithin_of_mem_nhds hrange]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.fderiv_cartesianParamInChart_graphIntrinsicFrame
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R)
    (hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range)
    (j : Fin 2) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    fderiv ℝ (G.cartesianParamInChart x)
        (extChartAt positiveExteriorGraphModel x x)
        (graphIntrinsicFrame (fderiv ℝ f x.1) j) =
      graphIntrinsicFrameLift F (G.toSmooth.cartesianParam I x)
        (fderiv ℝ f x.1) j := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  apply ambientDifferential_injective F (G.toSmooth.cartesianParam I x)
  rw [ambientDifferential_graphIntrinsicFrameLift F
    (G.toSmooth.cartesianParam I x) (fderiv ℝ f x.1) hrange j]
  have h := G.ambientDifferentialChart_fderiv_cartesianParamInChart x
    (graphIntrinsicFrame (fderiv ℝ f x.1) j)
  rw [G.ambientDifferential_eq_fderiv_immersionInChart x]
  rw [← G.ambientDifferentialChart_center_eq_fderiv x]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.pointwiseSecondFundamentalForm_fderiv_cartesianParamInChart
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R)
    (hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range)
    (v w : GraphBase) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    (pointwiseSecondFundamentalForm F (G.toSmooth.cartesianParam I x)
        (fderiv ℝ (G.cartesianParamInChart x)
          (extChartAt positiveExteriorGraphModel x x) v)
        (fderiv ℝ (G.cartesianParamInChart x)
          (extChartAt positiveExteriorGraphModel x x) w) : Ambient3) =
      graphAmbientToAmbient3
        (graphParametricSecondNormalComponent f x.1 hf.contDiffAt ![w, v]) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let p := G.toSmooth.cartesianParam I x
  let y := extChartAt positiveExteriorGraphModel x x
  let T := G.cartesianParamInChart x
  let φ := immersionInChart F p
  have hTy : T y = extChartAt I p p := G.cartesianParamInChart_center x
  have hφ : ContDiffAt ℝ 2 φ (T y) := by
    rw [hTy]
    exact G.immersionInChart_contDiffAt x
  have hT : ContDiffAt ℝ 2 T y := G.cartesianParamInChart_contDiffAt x
  have hN0 := normalComponent_comp_ambientDifferentialChart_center F p
  rw [G.ambientDifferentialChart_center_eq_fderiv x] at hN0
  have hN : (normalComponent F p).comp (fderiv ℝ φ (T y)) = 0 := by
    rw [hTy]
    exact hN0
  have hchain := map_outer_second_eq_composite_second_of_eventuallyEq
    hφ hT (G.chartFactorization_eventuallyEq x) (normalComponent F p) v w hN
  have hA : DifferentiableAt ℝ (fderiv ℝ φ) (T y) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hslice := fderiv_clm_apply hA
    (differentiableAt_const (c := fderiv ℝ T y v))
  rw [G.pointwiseSecondFundamentalForm_eq_normal_fderiv x]
  rw [hTy] at hchain
  rw [hTy] at hslice
  calc
    normalComponent F p
        (fderiv ℝ (fun z ↦ fderiv ℝ φ z (fderiv ℝ T y v))
          (extChartAt I p p) (fderiv ℝ T y w)) =
        normalComponent F p
          (fderiv ℝ (fun z ↦ fderiv ℝ (graphAmbientParam f) z v) y w) := by
      rw [hslice]
      simpa using hchain
    _ = graphAmbientToAmbient3
        (graphParametricSecondNormalComponent f x.1 hf.contDiffAt ![w, v]) := by
      simpa [y, positiveExteriorGraphModel] using
        (normalComponent_graphAmbientParam_second F p hf x.1 v w hrange)

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.pointwiseSecondFundamentalForm_graphIntrinsicFrameLift
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R)
    (hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range)
    (j k : Fin 2) :
    (pointwiseSecondFundamentalForm F (G.toSmooth.cartesianParam I x)
        (graphIntrinsicFrameLift F (G.toSmooth.cartesianParam I x)
          (fderiv ℝ f x.1) j)
        (graphIntrinsicFrameLift F (G.toSmooth.cartesianParam I x)
          (fderiv ℝ f x.1) k) : Ambient3) =
      graphAmbientToAmbient3
        (graphParametricSecondNormalComponent f x.1 hf.contDiffAt
          ![graphIntrinsicFrame (fderiv ℝ f x.1) k,
            graphIntrinsicFrame (fderiv ℝ f x.1) j]) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  have h := G.pointwiseSecondFundamentalForm_fderiv_cartesianParamInChart
    x hrange (graphIntrinsicFrame (fderiv ℝ f x.1) j)
      (graphIntrinsicFrame (fderiv ℝ f x.1) k)
  rw [G.fderiv_cartesianParamInChart_graphIntrinsicFrame x hrange j] at h
  rw [G.fderiv_cartesianParamInChart_graphIntrinsicFrame x hrange k] at h
  exact h

/-- The ambient coordinate contraction of the genuine normal-valued pointwise second
fundamental form, bundled as a real continuous bilinear form. -/
def coordinatePointwiseSecondFundamentalForm
    (F : C2Immersion (M := M) I) (p : M) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  let ell : (tangentImage F p)ᗮ →L[ℝ] ℝ :=
    (innerSL ℝ (ambientStandardVector i)).comp ((tangentImage F p)ᗮ.subtypeL)
  ((ContinuousLinearMap.compL ℝ (TangentSpace I p)
      ((tangentImage F p)ᗮ) ℝ ell).comp
    (pointwiseSecondFundamentalForm F p))

@[simp]
theorem coordinatePointwiseSecondFundamentalForm_apply
    (F : C2Immersion (M := M) I) (p : M) (i : Fin 3)
    (Y X : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    coordinatePointwiseSecondFundamentalForm F p i Y X =
      inner ℝ (ambientStandardVector i)
        (pointwiseSecondFundamentalForm F p Y X : Ambient3) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem C2SmoothImmersedRegularGraphEndIdentification.coordinatePointwiseSecondFundamentalForm_graphIntrinsicFrameLift
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R)
    (hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range)
    (i : Fin 3) (j k : Fin 2) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    coordinatePointwiseSecondFundamentalForm F
        (G.toSmooth.cartesianParam I x) i
        (graphIntrinsicFrameLift F (G.toSmooth.cartesianParam I x)
          (fderiv ℝ f x.1) j)
        (graphIntrinsicFrameLift F (G.toSmooth.cartesianParam I x)
          (fderiv ℝ f x.1) k) =
      graphCoordinateHessianCoefficient i f x.1 hf.contDiffAt j k := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  rw [coordinatePointwiseSecondFundamentalForm_apply]
  rw [pointwiseSecondFundamentalForm_symm F
    (G.toSmooth.cartesianParam I x)]
  rw [G.pointwiseSecondFundamentalForm_graphIntrinsicFrameLift x hrange k j]
  rw [graphParametricSecondNormalComponent_eq_secondFundamentalForm_smul]
  rw [← graphAmbientToAmbient3_graphAmbientStandardVector i]
  change inner ℝ (graphAmbientAmbient3LinearIsometryEquiv (graphAmbientStandardVector i))
      (graphAmbientAmbient3LinearIsometryEquiv
        (graphParametricSecondFundamentalForm f x.1 hf.contDiffAt
          ![graphIntrinsicFrame (fderiv ℝ f x.1) j,
            graphIntrinsicFrame (fderiv ℝ f x.1) k] •
          graphUnitNormal (fderiv ℝ f x.1))) = _
  rw [map_smul]
  rw [real_inner_smul_right]
  rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]
  simp [graphCoordinateHessianCoefficient, mul_comm]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem C2SmoothImmersedRegularGraphEndIdentification.hessianHilbertSchmidtNorm_coordinate_eq_graph
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [T2Space M] [IsManifold I ∞ M]
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ E = 2) (x : positiveExteriorBase R)
    (hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range)
    (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    SecondOrderPre.hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i)
        (G.toSmooth.cartesianParam I x) =
      graphCoordinateHessianNorm i f x.1 hf.contDiffAt := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  let p := G.toSmooth.cartesianParam I x
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ (TangentSpace I p)
  let B := coordinatePointwiseSecondFundamentalForm F p i
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  let c := graphIntrinsicFrameOrthonormalBasis F hE p (fderiv ℝ f x.1) hrange
  have hbc := BilinearHilbertSchmidt.sum_sq_apply_eq_sum_sq_apply B b c
  change SecondOrderPre.hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (C2Immersion.immersionCoordinate F i) p = _
  rw [hessianHilbertSchmidtNorm_coordinate_eq F hE i p]
  unfold graphCoordinateHessianNorm
  congr 1
  calc
    (∑ a : Fin 2, ∑ d : Fin 2,
        inner ℝ (ambientStandardVector i)
          (pointwiseSecondFundamentalForm F p (b a) (b d) : Ambient3) ^ 2) =
        ∑ a : Fin 2, ∑ d : Fin 2, B (b a) (b d) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro d hd
      rw [coordinatePointwiseSecondFundamentalForm_apply]
    _ = ∑ a : Fin 2, ∑ d : Fin 2, B (c a) (c d) ^ 2 := hbc
    _ = ∑ a : Fin 2, ∑ d : Fin 2,
        graphCoordinateHessianCoefficient i f x.1 hf.contDiffAt a d ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro d hd
      have hca : c a = graphIntrinsicFrameLift F p (fderiv ℝ f x.1) a := by
        simp [c, graphIntrinsicFrameOrthonormalBasis]
      have hcd : c d = graphIntrinsicFrameLift F p (fderiv ℝ f x.1) d := by
        simp [c, graphIntrinsicFrameOrthonormalBasis]
      rw [hca, hcd]
      rw [G.coordinatePointwiseSecondFundamentalForm_graphIntrinsicFrameLift
        x hrange i a d]

set_option linter.style.haveILetI false in
theorem C2SmoothImmersedRegularGraphEndIdentification.hessianHilbertSchmidtNorm_coordinate_eq_graph_no_range
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [T2Space M] [IsManifold I ∞ M]
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ E = 2) (x : positiveExteriorBase R)
    (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    SecondOrderPre.hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i)
        (G.toSmooth.cartesianParam I x) =
      graphCoordinateHessianNorm i f x.1 hf.contDiffAt := by
  let p := (positiveExteriorBaseHomeomorph hR).symm x
  have hp := G.toSmooth.tangentImage_chart_eq_graph_range I p
  have hpoint : G.toSmooth.cartesianParam I x =
      (G.toSmooth.toImmersed.chart I hf.continuous p : M) := by
    have hx : positiveExteriorBaseHomeomorph hR p = x :=
      (positiveExteriorBaseHomeomorph hR).apply_symm_apply x
    rw [← hx]
    exact G.toSmooth.cartesianParam_baseMap I p
  have hbase : (exteriorBaseCylinderMap hR p.1 : GraphBase) = x.1 := by
    have hx : positiveExteriorBaseHomeomorph hR p = x :=
      (positiveExteriorBaseHomeomorph hR).apply_symm_apply x
    exact congrArg Subtype.val hx
  have hrange : tangentImage F (G.toSmooth.cartesianParam I x) =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range := by
    rw [← hpoint] at hp
    rw [hbase] at hp
    exact hp
  exact G.hessianHilbertSchmidtNorm_coordinate_eq_graph hE x hrange i

set_option linter.style.haveILetI false in
theorem C2SmoothImmersedRegularGraphEndIdentification.hessianHilbertSchmidtNorm_coordinate_eq_exterior
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [T2Space M] [IsManifold I ∞ M]
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ E = 2) (i : Fin 3)
    (p : positiveExteriorCylinderDomain R) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    ((SecondOrderPre.hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
        (C2Immersion.immersionCoordinate F i)
        (G.toSmooth.toImmersed.chart I hf.continuous p : M) : ℝ) : ℂ) =
      exteriorCoordinateHessianNorm hR f hf i p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  let x := positiveExteriorBaseHomeomorph hR p
  have hpoint : G.toSmooth.cartesianParam I x =
      (G.toSmooth.toImmersed.chart I hf.continuous p : M) :=
    G.toSmooth.cartesianParam_baseMap I p
  have h := G.hessianHilbertSchmidtNorm_coordinate_eq_graph_no_range hE x i
  rw [hpoint] at h
  change ((SecondOrderPre.hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (C2Immersion.immersionCoordinate F i)
      (G.toSmooth.toImmersed.chart I hf.continuous p : M) : ℝ) : ℂ) = _
  rw [h]
  rfl

section LiteralTransport

variable {M₀ : Type*} [TopologicalSpace M₀] [MeasurableSpace M₀] [BorelSpace M₀]
  [SecondCountableTopology M₀] [T2Space M₀]
  {I₀ : ModelWithCorners ℝ GraphBase GraphBase} [ChartedSpace GraphBase M₀]
  [IsManifold I₀ ∞ M₀]

set_option linter.style.haveILetI false in
/-- End-to-end literal transport for a genuine C² regular graph end.  Exact chart/atlas
compatibility supplies the area identity; the theorem above supplies the invariant Hessian
identity.  In particular, no tangent-range, area, or Hessian equality is accepted here. -/
def C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M₀) I₀}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (A : SmoothEndAtlasCompatibility I₀ hR f hf F G.toSmooth)
    (hE : Module.finrank ℝ GraphBase = 2) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M₀ ↦ TangentSpace I₀ q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M₀ ↦ TangentSpace I₀ q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralGraphEndTransport I₀ (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
      (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
      (fun p ↦ ((Pointwise.dfNorm I₀ (F.immersionCoordinate i) p : ℝ) : ℂ))
      (fun p ↦ ((SecondOrderPre.hessianHilbertSchmidtNorm I₀ hE
        (inducedLeviConnection F) (F.immersionCoordinate i) p : ℝ) : ℂ))
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M₀ ↦ TangentSpace I₀ q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M₀ ↦ TangentSpace I₀ q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact RegularEndGraphMetricCompatibility.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility
    I₀ G.toSmooth A (inducedLeviConnection F) hE i
      (G.hessianHilbertSchmidtNorm_coordinate_eq_exterior hE i)

end LiteralTransport

end SteklovLean.RegularEndCoordinateHessianCompatibility

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateHessianCompatibility.C2SmoothImmersedRegularGraphEndIdentification.hessianHilbertSchmidtNorm_coordinate_eq_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianCompatibility.C2SmoothImmersedRegularGraphEndIdentification.hessianHilbertSchmidtNorm_coordinate_eq_exterior

/-- info: 'SteklovLean.RegularEndCoordinateHessianCompatibility.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateHessianCompatibility.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_atlasCompatibility

end AxiomCheck
