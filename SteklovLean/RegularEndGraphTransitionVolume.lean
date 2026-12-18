module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphAtlasConstructor
public import SteklovLean.ChartOverlap
public import SteklovLean.RegularEndChartSecond

@[expose] public section

/-!
# Riemannian volume in the canonical transition atlas of a regular graph end

This module supplies the change-of-variables step omitted from
`RegularEndGraphAtlasConstructor`.  The Cartesian end parameter is a local diffeomorphism, so
interior points remain interior even when the target model has corners.  The remaining local
volume calculation is performed in the genuine, generally nontrivial, transition coordinates.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace ENNReal

noncomputable section

namespace SteklovLean.RegularEndGraphTransitionVolume

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionGaussTensoriality
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphAreaTransport
open SteklovLean.RegularEndGraphAtlasConstructor
open SteklovLean.RegularEndGraphMetricCompatibility
open SteklovLean.RegularEndGraphLocalAtlas
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.RegularEndCoordinateHessianCompatibility
open SteklovLean.SecondOrderPre

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I 2 M]

theorem positiveExteriorBase_isInteriorPoint
    {R : ℝ} (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    positiveExteriorGraphModel.IsInteriorPoint x := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hx : x ∈ Φ.source := by
    change x ∈ Set.univ
    simp
  have hamb : positiveExteriorGraphModel.IsInteriorPoint (x : GraphBase) := by
    rw [ModelWithCorners.IsInteriorPoint]
    have hrange : Set.range (positiveExteriorGraphModel : GraphBase → GraphBase) = Set.univ := by
      ext y
      simp [positiveExteriorGraphModel, modelWithCornersSelf_coe]
    rw [hrange, interior_univ]
    exact Set.mem_univ _
  exact ((PartialDiffeomorph.isLocalDiffeomorphAt
      (I := positiveExteriorGraphModel) (J := positiveExteriorGraphModel)
      (n := (1 : WithTop ℕ∞)) (φ := Φ) hx).isInteriorPoint_iff
    (show (1 : WithTop ℕ∞) ≠ 0 by norm_num)).2 hamb

theorem SmoothImmersedRegularGraphEndIdentification.cartesianParam_isInteriorPoint
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) :
    I.IsInteriorPoint (G.cartesianParam I x) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact ((G.cartesianParam_isLocalDiffeomorph x).isInteriorPoint_iff (by norm_num)).1
    (positiveExteriorBase_isInteriorPoint x)

theorem SmoothEndTransitionAtlasCompatibility.transition_mem_interior_target
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    A.transition I n x ∈ interior (extChartAt I (A.center n)).target := by
  have hs : G.cartesianParam I x ∈ (chartAt H (A.center n)).source :=
    A.cartesianParam_mem_source n x hx
  exact (I.isInteriorPoint_iff_of_mem_atlas
      (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)
      (chart_mem_atlas H (A.center n)) hs).1
    (SteklovLean.RegularEndGraphTransitionVolume.SmoothImmersedRegularGraphEndIdentification.cartesianParam_isInteriorPoint
      I G x)

/-- Ambient Cartesian realization of one transition-atlas patch. -/
def transitionBasePatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) : Set GraphBase :=
  Subtype.val '' A.patch n

/-- The corresponding open patch of the actual immersed end. -/
def transitionEndPatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) : Set M :=
  G.cartesianParam I '' A.patch n

theorem transitionBasePatch_open
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    IsOpen (transitionBasePatch I A n) := by
  exact (isOpen_positiveExteriorBase_set R).isOpenMap_subtype_val _ (A.patch_open n)

theorem transitionEndPatch_open
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    IsOpen (transitionEndPatch I A n) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact G.cartesianParam_isLocalDiffeomorph.isOpenMap _ (A.patch_open n)

/-- Total ambient representative of the transition map.  Only its restriction to `basePatch`
is used; the partial-diffeomorphism inverse supplies the canonical subtype point there. -/
def transitionAmbient
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    GraphBase → GraphBase := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact A.transition I n ∘ (positiveExteriorBaseSubtypePartialDiffeomorph R).symm

theorem transitionAmbient_eq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    transitionAmbient I A n x = A.transition I n x := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hinv : Φ.symm (x : GraphBase) = x := by
    exact Φ.left_inv (by
      change x ∈ Set.univ
      simp)
  change A.transition I n (Φ.symm (x : GraphBase)) = A.transition I n x
  rw [hinv]

theorem transitionAmbient_hasFDerivWithinAt
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (y : GraphBase) (hy : y ∈ transitionBasePatch I A n) :
    HasFDerivWithinAt (transitionAmbient I A n)
      (fderiv ℝ (transitionAmbient I A n) y) (transitionBasePatch I A n) y := by
  rcases hy with ⟨x, hx, rfl⟩
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hxTarget : (x : GraphBase) ∈ Φ.target := by
    simpa [Φ, positiveExteriorBaseSubtypePartialDiffeomorph,
      positiveGraphBaseExterior] using x.2
  have hinvEq : Φ.symm (x : GraphBase) = x := by
    exact Φ.left_inv (by
      change x ∈ Set.univ
      simp)
  have hInv : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (Φ.symm : GraphBase → positiveExteriorBase R) (x : GraphBase) :=
    Φ.symm.mdifferentiableAt (by norm_num) hxTarget
  have hTrans : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (A.transition I n) x :=
    (A.transition_contMDiffAt I n x hx).mdifferentiableAt (by norm_num)
  have hComp : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (transitionAmbient I A n) (x : GraphBase) := by
    have hTrans' : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
        (A.transition I n) (Φ.symm (x : GraphBase)) := hinvEq.symm ▸ hTrans
    simpa [transitionAmbient, Φ] using hTrans'.comp (x : GraphBase) hInv
  have hDiff : DifferentiableAt ℝ (transitionAmbient I A n) (x : GraphBase) :=
    mdifferentiableAt_iff_differentiableAt.mp hComp
  exact hDiff.hasFDerivAt.hasFDerivWithinAt

theorem transitionAmbient_injectiveOn
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    Set.InjOn (transitionAmbient I A n) (transitionBasePatch I A n) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ heq
  rw [transitionAmbient_eq I A n x hx, transitionAmbient_eq I A n z hz] at heq
  have hsx := A.cartesianParam_mem_source n x hx
  have hsz := A.cartesianParam_mem_source n z hz
  have hG : G.cartesianParam I x = G.cartesianParam I z := by
    exact (extChartAt I (A.center n)).injOn
      (by simpa only [extChartAt_source] using hsx)
      (by simpa only [extChartAt_source] using hsz) heq
  exact congrArg Subtype.val
    (SteklovLean.RegularEndGraphLocalAtlas.SmoothImmersedRegularGraphEndIdentification.cartesianParam_injective
      I G hG)

theorem transitionAmbient_immersionInChart_eventuallyEq
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (y : GraphBase) (hy : y ∈ transitionBasePatch I A n) :
    (immersionInChart F (A.center n) ∘ transitionAmbient I A n) =ᶠ[nhds y]
      graphMapAmbient3 f := by
  filter_upwards [(transitionBasePatch_open I A n).mem_nhds hy] with z hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [Function.comp_apply, transitionAmbient_eq I A n x hx]
  exact A.immersionInChart_transition I n x hx

theorem transitionAmbient_outer_differentiableAt
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    DifferentiableAt ℝ (immersionInChart F (A.center n)) (A.transition I n x) := by
  have hi := SmoothEndTransitionAtlasCompatibility.transition_mem_interior_target I A n x hx
  have hInv : ContMDiffAt positiveExteriorGraphModel I 1
      (extChartAt I (A.center n)).symm (A.transition I n x) :=
    (contMDiffWithinAt_extChartAt_symm_target (A.center n)
      (A.transition_mem_target I n x hx)).contMDiffAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hi) interior_subset)
  have hF : ContMDiffAt I 𝓘(ℝ, Ambient3) 1 F.toFun
      ((extChartAt I (A.center n)).symm (A.transition I n x)) :=
    F.contMDiff_two.contMDiffAt.of_le (by norm_num)
  have hComp : ContMDiffAt positiveExteriorGraphModel 𝓘(ℝ, Ambient3) 1
      (immersionInChart F (A.center n)) (A.transition I n x) := by
    exact hF.comp (A.transition I n x) hInv
  exact (contMDiffAt_iff_contDiffAt.mp hComp).differentiableAt (by norm_num)

theorem ambientDifferentialChart_comp_transitionDerivative
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    (ambientDifferentialChart F (A.center n) (A.transition I n x)).comp
        (fderiv ℝ (transitionAmbient I A n) x) =
      transportedGraphDifferential (fderiv ℝ f x) := by
  let T := transitionAmbient I A n
  have hT : DifferentiableAt ℝ T (x : GraphBase) := by
    exact (transitionAmbient_hasFDerivWithinAt I A n x ⟨x, hx, rfl⟩).differentiableWithinAt
      |>.differentiableAt ((transitionBasePatch_open I A n).mem_nhds ⟨x, hx, rfl⟩)
  have hOuter := transitionAmbient_outer_differentiableAt I A n x hx
  have hy : T (x : GraphBase) = A.transition I n x := transitionAmbient_eq I A n x hx
  have hcomp : fderiv ℝ (immersionInChart F (A.center n) ∘ T) x =
      (fderiv ℝ (immersionInChart F (A.center n)) (T x)).comp (fderiv ℝ T x) :=
    fderiv_comp (x : GraphBase) (hy ▸ hOuter) hT
  have heq : fderiv ℝ (immersionInChart F (A.center n) ∘ T) (x : GraphBase) =
      fderiv ℝ (graphMapAmbient3 f) (x : GraphBase) :=
    (transitionAmbient_immersionInChart_eventuallyEq I A n x ⟨x, hx, rfl⟩).fderiv_eq
  have hgraph : fderiv ℝ (graphMapAmbient3 f) (x : GraphBase) =
      transportedGraphDifferential (fderiv ℝ f x) :=
    (hasFDerivAt_graphMapAmbient3
      ((hf.differentiable (by norm_num)) x).hasFDerivAt).fderiv
  have ht := A.transition_mem_target I n x hx
  rw [ambientDifferentialChart_eq_fderivWithin_of_mem_target F (A.center n) ht]
  have hwithin : fderivWithin ℝ (immersionInChart F (A.center n)) (range I)
      (A.transition I n x) =
      fderiv ℝ (immersionInChart F (A.center n)) (A.transition I n x) := by
    rw [fderivWithin_eq_fderiv]
    · exact I.uniqueDiffOn.uniqueDiffWithinAt
        (extChartAt_target_subset_range (A.center n) ht)
    · exact hOuter
  rw [hwithin, ← hy, ← hcomp, heq, hgraph]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem chartMetric_comp_transitionDerivative
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    (chartMetric I (A.center n) (G.cartesianParam I x)).comp
        (fderiv ℝ (transitionAmbient I A n) x)
        (fderiv ℝ (transitionAmbient I A n) x) =
      graphPullbackBilinForm (fderiv ℝ f x) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let L := fderiv ℝ (transitionAmbient I A n) (x : GraphBase)
  have hp : G.cartesianParam I x ∈ (extChartAt I (A.center n)).source := by
    simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx
  have hcoord : extChartAt I (A.center n) (G.cartesianParam I x) = A.transition I n x := rfl
  have hD := ambientDifferentialChart_comp_transitionDerivative I A n x hx
  ext v w
  rw [LinearMap.BilinForm.comp_apply]
  change chartMetric I (A.center n) (G.cartesianParam I x) (L v) (L w) = _
  rw [chartMetric_eq_pullbackInnerInCoordinates I F (A.center n)
    (G.cartesianParam I x) hp (L v) (L w)]
  unfold pullbackInnerInCoordinates
  have hcoordD : ambientDifferentialInCoordinates F (A.center n)
      (G.cartesianParam I x) =
      ambientDifferentialChart F (A.center n) (A.transition I n x) := by
    unfold ambientDifferentialChart
    rw [show (extChartAt I (A.center n)).symm (A.transition I n x) =
        G.cartesianParam I x by exact A.chartInverse_transition I n x hx]
  rw [hcoordD]
  change inner ℝ
      (((ambientDifferentialChart F (A.center n) (A.transition I n x)).comp L) v)
      (((ambientDifferentialChart F (A.center n) (A.transition I n x)).comp L) w) = _
  rw [hD]
  change inner ℝ (graphAmbientToAmbient3CLM (graphDifferential (fderiv ℝ f x) v))
      (graphAmbientToAmbient3CLM (graphDifferential (fderiv ℝ f x) w)) = _
  change inner ℝ
      (graphAmbientAmbient3LinearIsometryEquiv (graphDifferential (fderiv ℝ f x) v))
      (graphAmbientAmbient3LinearIsometryEquiv (graphDifferential (fderiv ℝ f x) w)) = _
  rw [graphAmbientAmbient3LinearIsometryEquiv.inner_map_map]
  rfl

set_option linter.style.haveILetI false in
/-- Exact determinant cocycle for the nontrivial transition from Cartesian graph coordinates to
the selected target chart. -/
theorem transitionDensity_cocycle
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) =
      ENNReal.ofReal |LinearMap.det (fderiv ℝ (transitionAmbient I A n) x).toLinearMap| *
        riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis
          (A.center n) (transitionAmbient I A n x) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let L := fderiv ℝ (transitionAmbient I A n) (x : GraphBase)
  let B := chartMetric I (A.center n) (G.cartesianParam I x)
  have hmetric : B.comp L L = graphPullbackBilinForm (fderiv ℝ f x) := by
    exact chartMetric_comp_transitionDerivative I A n x hx
  have hreal : graphCartesianCoordinateAreaDensity f x =
      |LinearMap.det L.toLinearMap| *
        Real.sqrt ((LinearMap.BilinForm.toMatrix
          polarCoordinateOrthonormalBasis.toBasis B).det) := by
    rw [← sqrt_graphPullbackBilinForm_toMatrix_det_cartesian_of_fderiv]
    rw [← hmetric]
    exact sqrt_det_toMatrix_bilin_comp polarCoordinateOrthonormalBasis.toBasis B L
  have ht := A.transition_mem_target I n x hx
  have hT : transitionAmbient I A n (x : GraphBase) = A.transition I n x :=
    transitionAmbient_eq I A n x hx
  have hchart : riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis
      (A.center n) (transitionAmbient I A n x) =
      ENNReal.ofReal (Real.sqrt ((LinearMap.BilinForm.toMatrix
        polarCoordinateOrthonormalBasis.toBasis B).det)) := by
    rw [hT, riemannianChartDensity_of_mem I polarCoordinateOrthonormalBasis.toBasis
      (A.center n) ht]
    rw [A.chartInverse_transition I n x hx]
    rfl
  rw [hchart]
  have hleft : (graphCartesianCoordinateAreaDensityNNReal f x : ENNReal) =
      ENNReal.ofReal (graphCartesianCoordinateAreaDensity f x) := by
    unfold graphCartesianCoordinateAreaDensityNNReal
    rw [ENNReal.coe_nnreal_eq]
    congr 1
    exact Real.coe_toNNReal _
      (le_trans zero_le_one (one_le_graphCartesianCoordinateAreaDensity f x))
  rw [hleft, hreal, ENNReal.ofReal_mul (abs_nonneg _)]

set_option linter.style.haveILetI false in
/-- The graph-area coordinate measure pushes forward to the actual Riemannian chart density on
each canonical transition patch.  This is the local change-of-variables theorem, including its
Jacobian; no measure identity is an input. -/
theorem map_graphArea_restrict_transitionBasePatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Measure.map (transitionAmbient I A n)
        ((graphCartesianCoordinateAreaMeasure f).restrict (transitionBasePatch I A n)) =
      (volume.withDensity
        (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis (A.center n))).restrict
          (transitionAmbient I A n '' transitionBasePatch I A n) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  unfold graphCartesianCoordinateAreaMeasure
  exact map_withDensity_restrict_of_cocycle (volume : Measure GraphBase)
    (transitionBasePatch_open I A n).measurableSet
    (fun y hy ↦ transitionAmbient_hasFDerivWithinAt I A n y hy)
    (transitionAmbient_injectiveOn I A n)
    (measurable_riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis (A.center n))
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact transitionDensity_cocycle I A n x hx)

set_option linter.style.haveILetI false in
/-- Local intrinsic area in one genuine target chart is the pushforward of Cartesian graph area
through the actual nontrivial transition and chart inverse. -/
theorem riemannianMeasure_restrict_transitionEndPatch
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict (transitionEndPatch I A n) =
      Measure.map (chartPull I (A.center n) ∘ transitionAmbient I A n)
        ((graphCartesianCoordinateAreaMeasure f).restrict (transitionBasePatch I A n)) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let c := A.center n
  let U := transitionBasePatch I A n
  let V := transitionEndPatch I A n
  let T := transitionAmbient I A n
  let W := T '' U
  let η := volume.withDensity
    (riemannianChartDensity I polarCoordinateOrthonormalBasis.toBasis c)
  have hVopen : IsOpen V := transitionEndPatch_open I A n
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hVsub : V ⊆ (chartAt H c).source := by
    rintro p ⟨x, hx, rfl⟩
    exact A.cartesianParam_mem_source n x hx
  have hWsub : W ⊆ (extChartAt I c).target := by
    rintro y ⟨z, hz, rfl⟩
    rcases hz with ⟨x, hx, rfl⟩
    change transitionAmbient I A n (x : GraphBase) ∈ _
    rw [transitionAmbient_eq I A n x hx]
    exact A.transition_mem_target I n x hx
  have hpre : chartPull I c ⁻¹' V ∩ (extChartAt I c).target = W := by
    ext y
    constructor
    · rintro ⟨hyV, hyt⟩
      rcases hyV with ⟨x, hx, hxy⟩
      have hcp : chartPull I c y = (extChartAt I c).symm y := chartPull_eqOn c hyt
      have hyEq : y = T (x : GraphBase) := by
        rw [hcp] at hxy
        have h := congrArg (fun p : M ↦ extChartAt I c p) hxy
        rw [(extChartAt I c).right_inv hyt] at h
        change y = transitionAmbient I A n (x : GraphBase)
        rw [transitionAmbient_eq I A n x hx]
        exact h.symm
      rw [hyEq]
      exact ⟨(x : GraphBase), ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hz with ⟨x, hx, rfl⟩
      change transitionAmbient I A n (x : GraphBase) ∈ _
      rw [transitionAmbient_eq I A n x hx]
      have ht := A.transition_mem_target I n x hx
      refine ⟨?_, ht⟩
      refine ⟨x, hx, ?_⟩
      rw [chartPull_eqOn c ht]
      exact (A.chartInverse_transition I n x hx).symm
  have hTae : AEMeasurable T
      ((graphCartesianCoordinateAreaMeasure f).restrict U) := by
    unfold graphCartesianCoordinateAreaMeasure
    exact aemeasurable_restrict_withDensity
      (transitionBasePatch_open I A n).measurableSet
      (fun y hy ↦ transitionAmbient_hasFDerivWithinAt I A n y hy)
      (fun y ↦ (graphCartesianCoordinateAreaDensityNNReal f y : ENNReal))
  calc
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict V =
      ((riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict
          (chartAt H c).source).restrict V := by
            rw [Measure.restrict_restrict hVmeas]
            congr 1
            exact (Set.inter_eq_left.mpr hVsub).symm
    _ = (chartPullback I c η).restrict V := by
      rw [riemannianMeasure_restrict]
      rw [← chartPullback_eq]
      rw [RefIcc.chartPullback_restrict_self]
    _ = Measure.map (chartPull I c) (η.restrict W) := by
      unfold chartPullback
      rw [Measure.restrict_map (measurable_chartPull c) hVmeas]
      rw [Measure.restrict_restrict ((measurable_chartPull c) hVmeas), hpre]
    _ = Measure.map (chartPull I c)
        (Measure.map T ((graphCartesianCoordinateAreaMeasure f).restrict U)) := by
      rw [map_graphArea_restrict_transitionBasePatch I A n]
    _ = Measure.map (chartPull I c ∘ T)
        ((graphCartesianCoordinateAreaMeasure f).restrict U) := by
      exact (measurable_chartPull c).aemeasurable.map_map_of_aemeasurable hTae

theorem transitionBase_preimage_eq_end_preimage
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    positiveExteriorBaseValMap hR ⁻¹' transitionBasePatch I A n =
      (fun p : positiveExteriorCylinderDomain R ↦
        (G.toImmersed.chart I hf.continuous p : M)) ⁻¹' transitionEndPatch I A n := by
  ext p
  let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
  have hbase : positiveExteriorBaseValMap hR p = (x : GraphBase) := rfl
  have hchart : (G.toImmersed.chart I hf.continuous p : M) = G.cartesianParam I x := by
    exact (G.cartesianParam_baseMap I p).symm
  rw [mem_preimage, mem_preimage, hbase, hchart]
  constructor
  · rintro ⟨z, hz, hzval⟩
    have hzx : z = x := Subtype.ext hzval
    exact ⟨x, hzx ▸ hz, rfl⟩
  · rintro ⟨z, hz, hzP⟩
    have hzx : z = x :=
      SteklovLean.RegularEndGraphLocalAtlas.SmoothImmersedRegularGraphEndIdentification.cartesianParam_injective
        I G hzP
    exact ⟨x, hzx ▸ hz, rfl⟩

set_option linter.style.haveILetI false in
/-- The local intrinsic equality expressed in the canonical quotient-cylinder geometric area.
The factor `2π` is already contained in the conventional geometric area measure. -/
theorem riemannianMeasure_restrict_transitionEndPatch_eq_map
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) (n : ℕ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict (transitionEndPatch I A n) =
      (Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (G.toImmersed.chart I hf.continuous p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f)).restrict
          (transitionEndPatch I A n) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let ν := positiveLiteralGraphGeometricAreaMeasure hR f
  let baseMap := positiveExteriorBaseValMap hR
  let chartMap : positiveExteriorCylinderDomain R → M := fun p ↦
    (G.toImmersed.chart I hf.continuous p : M)
  let U := transitionBasePatch I A n
  let V := transitionEndPatch I A n
  let T := transitionAmbient I A n
  have hbaseEmb : MeasurableEmbedding baseMap :=
    measurableEmbedding_positiveExteriorBaseValMap hR
  have hbase : Measure.map baseMap ν =
      (graphCartesianCoordinateAreaMeasure f).restrict (positiveGraphBaseExterior R) := by
    exact map_positiveExteriorBaseMap_geometricGraphArea hR (hf.of_le (by norm_num))
  have hbasePres : MeasurePreserving baseMap ν
      ((graphCartesianCoordinateAreaMeasure f).restrict (positiveGraphBaseExterior R)) :=
    ⟨hbaseEmb.measurable, hbase⟩
  have hUmeas : MeasurableSet U := (transitionBasePatch_open I A n).measurableSet
  have hUsub : U ⊆ positiveGraphBaseExterior R := by
    rintro y ⟨x, -, rfl⟩
    exact x.2
  have hbaseLocal := hbasePres.restrict_preimage_emb hbaseEmb U
  have hbaseLocalMap : Measure.map baseMap (ν.restrict (baseMap ⁻¹' U)) =
      (graphCartesianCoordinateAreaMeasure f).restrict U := by
    rw [hbaseLocal.map_eq]
    rw [Measure.restrict_restrict hUmeas]
    congr 1
    exact Set.inter_eq_left.mpr hUsub
  have hchartEmb : MeasurableEmbedding chartMap := by
    exact (MeasurableEmbedding.subtype_coe G.toImmersed.endSet_open.measurableSet).comp
      (G.toImmersed.chart I hf.continuous).measurableEmbedding
  have hVmeas : MeasurableSet V := (transitionEndPatch_open I A n).measurableSet
  have hpre : baseMap ⁻¹' U = chartMap ⁻¹' V :=
    transitionBase_preimage_eq_end_preimage I A n
  have hfun : ∀ p ∈ baseMap ⁻¹' U,
      (chartPull I (A.center n) ∘ T) (baseMap p) = chartMap p := by
    intro p hp
    let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
    have hxbase : baseMap p = (x : GraphBase) := rfl
    have hx : x ∈ A.patch n := by
      rw [mem_preimage, hxbase] at hp
      rcases hp with ⟨z, hz, hzval⟩
      exact (Subtype.ext hzval) ▸ hz
    have ht := A.transition_mem_target I n x hx
    change chartPull I (A.center n) (T (baseMap p)) = chartMap p
    rw [hxbase]
    change chartPull I (A.center n) (transitionAmbient I A n (x : GraphBase)) = _
    rw [transitionAmbient_eq I A n x hx, chartPull_eqOn (A.center n) ht]
    rw [A.chartInverse_transition I n x hx]
    exact G.cartesianParam_baseMap I p
  have hmapLocal : Measure.map (chartPull I (A.center n) ∘ T)
      ((graphCartesianCoordinateAreaMeasure f).restrict U) =
      Measure.map chartMap (ν.restrict (chartMap ⁻¹' V)) := by
    have hTaeU : AEMeasurable T
        ((graphCartesianCoordinateAreaMeasure f).restrict U) := by
      unfold graphCartesianCoordinateAreaMeasure
      exact aemeasurable_restrict_withDensity hUmeas
        (fun y hy ↦ transitionAmbient_hasFDerivWithinAt I A n y hy)
        (fun y ↦ (graphCartesianCoordinateAreaDensityNNReal f y : ENNReal))
    have hOuterAe : AEMeasurable (chartPull I (A.center n) ∘ T)
        (Measure.map baseMap (ν.restrict (baseMap ⁻¹' U))) := by
      rw [hbaseLocalMap]
      exact (measurable_chartPull (A.center n)).aemeasurable.comp_aemeasurable hTaeU
    rw [← hbaseLocalMap]
    rw [hOuterAe.map_map_of_aemeasurable hbaseEmb.measurable.aemeasurable]
    rw [← hpre]
    exact Measure.map_congr (by
      filter_upwards [ae_restrict_mem (hbaseEmb.measurable hUmeas)] with p hp
      exact hfun p hp)
  have hchartPres : MeasurePreserving chartMap ν (Measure.map chartMap ν) :=
    ⟨hchartEmb.measurable, rfl⟩
  calc
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis).restrict V =
      Measure.map (chartPull I (A.center n) ∘ T)
        ((graphCartesianCoordinateAreaMeasure f).restrict U) :=
          riemannianMeasure_restrict_transitionEndPatch I A n
    _ = Measure.map chartMap (ν.restrict (chartMap ⁻¹' V)) := hmapLocal
    _ = (Measure.map chartMap ν).restrict V :=
      (hchartPres.restrict_preimage_emb hchartEmb V).map_eq

theorem transitionBasePatch_cover
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) :
    ⋃ n, transitionBasePatch I A n = positiveGraphBaseExterior R := by
  ext y
  constructor
  · simp only [mem_iUnion, transitionBasePatch, mem_image]
    rintro ⟨n, x, -, rfl⟩
    exact x.2
  · intro hy
    let x : positiveExteriorBase R := ⟨y, hy⟩
    have hx : x ∈ ⋃ n, A.patch n := by rw [A.patch_cover]; trivial
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn⟩
    exact ⟨n, x, hn, rfl⟩

theorem transitionEndPatch_cover
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) :
    ⋃ n, transitionEndPatch I A n = G.toImmersed.endSet := by
  ext p
  constructor
  · simp only [mem_iUnion, transitionEndPatch, mem_image]
    rintro ⟨n, x, -, rfl⟩
    unfold SmoothImmersedRegularGraphEndIdentification.cartesianParam
    exact (G.toImmersed.chart I hf.continuous
      ((positiveExteriorBaseHomeomorph hR).symm x)).2
  · intro hp
    let q : G.toImmersed.endSet := ⟨p, hp⟩
    let z : positiveExteriorCylinderDomain R :=
      (G.toImmersed.chart I hf.continuous).symm q
    let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR z
    have hx : x ∈ ⋃ n, A.patch n := by rw [A.patch_cover]; trivial
    simp only [mem_iUnion, transitionEndPatch, mem_image] at hx ⊢
    rcases hx with ⟨n, hn⟩
    refine ⟨n, x, hn, ?_⟩
    calc
      G.cartesianParam I x = (G.toImmersed.chart I hf.continuous z : M) :=
        G.cartesianParam_baseMap I z
      _ = q := congrArg Subtype.val
        ((G.toImmersed.chart I hf.continuous).apply_symm_apply q)
      _ = p := rfl

set_option linter.style.haveILetI false in
/-- The automatically selected transition atlas glues to the exact global intrinsic end-area
identity.  No adapted chart, metric, Jacobian, area, or measure equality is assumed. -/
theorem riemannianMeasure_restrict_eq_map_geometricArea
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (riemannianMeasure (M := M) I (volume : Measure GraphBase)
      polarCoordinateOrthonormalBasis.toBasis).restrict G.toImmersed.endSet =
      Measure.map
        (fun p : positiveExteriorCylinderDomain R ↦
          (G.toImmersed.chart I hf.continuous p : M))
        (positiveLiteralGraphGeometricAreaMeasure hR f) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let μM := riemannianMeasure (M := M) I (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis
  let ν := positiveLiteralGraphGeometricAreaMeasure hR f
  let chartMap : positiveExteriorCylinderDomain R → M := fun p ↦
    (G.toImmersed.chart I hf.continuous p : M)
  let νM := Measure.map chartMap ν
  have hlocal : ∀ n, μM.restrict (transitionEndPatch I A n) =
      νM.restrict (transitionEndPatch I A n) := by
    intro n
    exact riemannianMeasure_restrict_transitionEndPatch_eq_map I A n
  have hglue : μM.restrict G.toImmersed.endSet =
      νM.restrict G.toImmersed.endSet := by
    have h := (Measure.restrict_iUnion_congr (μ := μM) (ν := νM)).2 hlocal
    rw [transitionEndPatch_cover I A] at h
    exact h
  have hchartEmb : MeasurableEmbedding chartMap := by
    exact (MeasurableEmbedding.subtype_coe G.toImmersed.endSet_open.measurableSet).comp
      (G.toImmersed.chart I hf.continuous).measurableEmbedding
  have hsupport : ∀ᵐ p ∂νM, p ∈ G.toImmersed.endSet := by
    rw [hchartEmb.ae_map_iff]
    exact Filter.Eventually.of_forall fun p ↦
      (G.toImmersed.chart I hf.continuous p).2
  exact hglue.trans (Measure.restrict_eq_self_of_ae_mem hsupport)

set_option linter.style.haveILetI false in
/-- Paper-facing literal end transport for a genuine C² regular graph end.  The canonical
transition atlas supplies the exact area identity, while `RegularEndChartSecond` supplies the
invariant Hessian identity.  Thus no atlas, metric, Jacobian, area, measure, or Hessian
compatibility is accepted as an argument. -/
def C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    [T2Space M] [IsManifold I ∞ M]
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ GraphBase = 2) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralGraphEndTransport I (volume : Measure GraphBase)
        polarCoordinateOrthonormalBasis.toBasis hR f (immersionPlanarRadius F)
        (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
        (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
        (fun p ↦ ((SecondOrderPre.hessianHilbertSchmidtNorm I hE
          (inducedLeviConnection F)
          (F.immersionCoordinate i) p : ℝ) : ℂ))
        (exteriorCoordinateValue hR f i)
        (exteriorCoordinateGradientNorm hR f i)
        (exteriorCoordinateHessianNorm hR f hf i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let A := SteklovLean.RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.transitionAtlas
    I G.toSmooth
  exact G.toSmooth.toLiteralGraphEndTransport I (volume : Measure GraphBase)
    polarCoordinateOrthonormalBasis.toBasis (inducedLeviConnection F) hE i
    (riemannianMeasure_restrict_eq_map_geometricArea I A)
    (G.hessianHilbertSchmidtNorm_coordinate_eq_exterior hE i)

end SteklovLean.RegularEndGraphTransitionVolume

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphTransitionVolume.transitionDensity_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransitionVolume.transitionDensity_cocycle

/-- info: 'SteklovLean.RegularEndGraphTransitionVolume.map_graphArea_restrict_transitionBasePatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransitionVolume.map_graphArea_restrict_transitionBasePatch

/-- info: 'SteklovLean.RegularEndGraphTransitionVolume.riemannianMeasure_restrict_eq_map_geometricArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransitionVolume.riemannianMeasure_restrict_eq_map_geometricArea

/-- info: 'SteklovLean.RegularEndGraphTransitionVolume.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransitionVolume.C2SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport

end AxiomCheck
