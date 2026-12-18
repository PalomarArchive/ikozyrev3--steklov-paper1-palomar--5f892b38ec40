module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndFirstDerivativeCompatibility
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-!
# A genuine differentiable parametrization of a regular graph end

The logarithmic quotient cylinder remains the measure-theoretic carrier used by the paper
interface.  For differentiation we instead use the exact open Cartesian base
`R < ‖X‖` and `1 < ‖X‖`.  This avoids assigning an artificial manifold structure to
`AddCircle`: the Cartesian base already has the canonical open-subset smooth structure.
-/

open Bundle MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndSmoothParametrization

set_option linter.style.haveILetI false

open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.SecondOrderPre

/-- The Cartesian base corresponding exactly to the positive logarithmic cylinder tail. -/
abbrev positiveExteriorBase (R : ℝ) :=
  {x : WithLp 2 (ℝ × ℝ) // x ∈ {x | R < ‖x‖ ∧ 1 < ‖x‖}}

theorem isOpen_positiveExteriorBase_set (R : ℝ) :
    IsOpen {x : WithLp 2 (ℝ × ℝ) | R < ‖x‖ ∧ 1 < ‖x‖} := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_const continuous_norm)

instance positiveExteriorBase_nonempty (R : ℝ) : Nonempty (positiveExteriorBase R) := by
  let r : ℝ := max (max R 1) 0 + 1
  have hr : 0 < r := by
    dsimp [r]
    linarith [le_max_right (max R 1) 0]
  have hR : R < r := by
    dsimp [r]
    linarith [le_max_left R 1, le_max_left (max R 1) 0]
  have h1 : 1 < r := by
    dsimp [r]
    linarith [le_max_right R 1, le_max_left (max R 1) 0]
  refine ⟨⟨polarBase r 0, ?_, ?_⟩⟩
  · rw [norm_polarBase r 0 hr]
    exact hR
  · rw [norm_polarBase r 0 hr]
    exact h1

def positiveExteriorGraphModel :
    ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)) :=
  modelWithCornersSelf ℝ (WithLp 2 (ℝ × ℝ))

/-- Canonical conversion from the tangent space of the Cartesian model back to its underlying
normed vector space. -/
def tangentToPositiveExteriorGraphBase (x : WithLp 2 (ℝ × ℝ)) :
    TangentSpace positiveExteriorGraphModel x →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  (NormedSpace.fromTangentSpace x).toContinuousLinearMap

@[instance_reducible] noncomputable def positiveExteriorBaseChartedSpace (R : ℝ) :
    ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
  (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal.singletonChartedSpace

theorem positiveExteriorBase_isManifold (R : ℝ) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    IsManifold positiveExteriorGraphModel (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (positiveExteriorBase R) := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal.isManifold_singleton

/-- The inclusion of the open Cartesian base is a genuine smooth partial diffeomorphism. -/
def positiveExteriorBaseSubtypePartialDiffeomorph (R : ℝ) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    PartialDiffeomorph positiveExteriorGraphModel positiveExteriorGraphModel
      (positiveExteriorBase R) (WithLp 2 (ℝ × ℝ)) 1 := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let h := (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  let e := h.toOpenPartialHomeomorph (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ))
  exact
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        have hc := contMDiff_isOpenEmbedding
          (I := positiveExteriorGraphModel) (n := (1 : WithTop ℕ∞)) h
        exact hc.contMDiffOn
      contMDiffOn_invFun := by
        have hc := contMDiffOn_isOpenEmbedding_symm
          (I := positiveExteriorGraphModel) (n := (1 : WithTop ℕ∞)) h
        simpa [e] using hc }

/-- The open Cartesian exterior inclusion and its inverse are smooth through
order two. This supplies the inverse chart needed for the article's actual
second-order local diffeomorphism. -/
def positiveExteriorBaseSubtypePartialDiffeomorph_two (R : ℝ) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    PartialDiffeomorph positiveExteriorGraphModel positiveExteriorGraphModel
      (positiveExteriorBase R) (WithLp 2 (ℝ × ℝ)) 2 := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let h := (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  let e := h.toOpenPartialHomeomorph
    (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ))
  exact
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := by
        have hc := contMDiff_isOpenEmbedding
          (I := positiveExteriorGraphModel) (n := (2 : WithTop ℕ∞)) h
        exact hc.contMDiffOn
      contMDiffOn_invFun := by
        have hc := contMDiffOn_isOpenEmbedding_symm
          (I := positiveExteriorGraphModel) (n := (2 : WithTop ℕ∞)) h
        simpa [e] using hc }

theorem mfderiv_positiveExteriorBase_val_surjective (R : ℝ)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    Function.Surjective
      (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
        (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x) := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let Φ := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hx : x ∈ Φ.source := by
    change x ∈ Set.univ
    simp
  exact ((PartialDiffeomorph.isLocalDiffeomorphAt
      (I := positiveExteriorGraphModel) (J := positiveExteriorGraphModel)
      (n := (1 : WithTop ℕ∞)) (φ := Φ) hx)
    |>.mfderivToContinuousLinearEquiv
    (by norm_num)).surjective

/-- The actual ambient graph parametrization on the open Cartesian positive tail. -/
def positiveExteriorGraphAmbient3 {R : ℝ}
    (f : WithLp 2 (ℝ × ℝ) → ℝ) : positiveExteriorBase R → Ambient3 :=
  fun x => graphAmbientToAmbient3 (graphMap f x.1)

/-- Its manifold differential is the literal graph differential composed with the differential
of the open-subtype inclusion.  No tangent-range equality is assumed. -/
theorem mfderiv_positiveExteriorGraphAmbient3
    {R : ℝ} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    mfderiv positiveExteriorGraphModel 𝓘(ℝ, Ambient3)
        (positiveExteriorGraphAmbient3 f) x =
      (transportedGraphDifferential (fderiv ℝ f x.1)).comp
        (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
          (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x) := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let whole : WithLp 2 (ℝ × ℝ) → Ambient3 :=
    fun y => graphAmbientToAmbient3 (graphMap f y)
  have hf' : HasFDerivAt f (fderiv ℝ f x.1) x.1 :=
    (hf.differentiable (by norm_num) x.1).hasFDerivAt
  have hgraph : HasFDerivAt whole
      (transportedGraphDifferential (fderiv ℝ f x.1)) x.1 := by
    exact graphAmbientToAmbient3CLM.hasFDerivAt.comp x.1
      (hasFDerivAt_graphMap hf')
  have hval : MDifferentiableAt positiveExteriorGraphModel positiveExteriorGraphModel
      (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x := by
    have hx : x ∈ (positiveExteriorBaseSubtypePartialDiffeomorph R).source := by
      change x ∈ Set.univ
      exact Set.mem_univ x
    exact (positiveExteriorBaseSubtypePartialDiffeomorph R).mdifferentiableAt
      (by norm_num) hx
  change mfderiv positiveExteriorGraphModel 𝓘(ℝ, Ambient3)
      (whole ∘ (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ))) x = _
  rw [mfderiv_comp x hgraph.differentiableAt.mdifferentiableAt hval]
  rw [mfderiv_eq_fderiv, hgraph.fderiv]
  rfl

/-- Vector-valued form of the preceding differential formula, used directly by the immersion
chain rule. -/
theorem mvfderiv_positiveExteriorGraphAmbient3
    {R : ℝ} {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    mvfderiv positiveExteriorGraphModel (positiveExteriorGraphAmbient3 f) x =
      (transportedGraphDifferential (fderiv ℝ f x.1)).comp
        ((tangentToPositiveExteriorGraphBase x.1).comp
          (mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
            (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x)) := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  unfold mvfderiv tangentToPositiveExteriorGraphBase
  rw [mfderiv_positiveExteriorGraphAmbient3 hf x]
  rfl

/-- Forward map from the positive quotient cylinder to its exact open Cartesian base. -/
def positiveExteriorBaseMap {R : ℝ} (hR : 0 < R) :
    positiveExteriorCylinderDomain R → positiveExteriorBase R :=
  fun p => ⟨exteriorBaseCylinderMap hR p.1, by
    constructor
    · exact (exteriorBaseCylinderMap hR p.1).2
    · rw [norm_exteriorBaseCylinderMap hR]
      exact (Real.one_lt_exp_iff).2 p.2⟩

/-- Inverse map, obtained from the already proved global logarithmic-polar homeomorphism. -/
def positiveExteriorBaseMapInv {R : ℝ} (hR : 0 < R) :
    positiveExteriorBase R → positiveExteriorCylinderDomain R :=
  fun x => by
    let y : exteriorBase R := ⟨x.1, x.2.1⟩
    let p : exteriorCylinderDomain R := (exteriorBaseCylinderHomeomorph hR).symm y
    refine ⟨p, ?_⟩
    have hp : exteriorBaseCylinderMap hR p = y := by
      rw [← exteriorBaseCylinderHomeomorph_apply]
      exact (exteriorBaseCylinderHomeomorph hR).apply_symm_apply y
    have hnorm : Real.exp (p.1 : ℝ) = ‖(x : WithLp 2 (ℝ × ℝ))‖ := by
      rw [← norm_exteriorBaseCylinderMap hR p, hp]
    exact (Real.one_lt_exp_iff).1 (by rw [hnorm]; exact x.2.2)

theorem positiveExteriorBaseMapInv_map {R : ℝ} (hR : 0 < R)
    (p : positiveExteriorCylinderDomain R) :
    positiveExteriorBaseMapInv hR (positiveExteriorBaseMap hR p) = p := by
    apply Subtype.ext
    apply (exteriorBaseCylinderHomeomorph hR).injective
    change (exteriorBaseCylinderHomeomorph hR)
      ((exteriorBaseCylinderHomeomorph hR).symm
        (exteriorBaseCylinderMap hR p.1)) =
      (exteriorBaseCylinderHomeomorph hR) p.1
    rw [(exteriorBaseCylinderHomeomorph hR).apply_symm_apply,
      exteriorBaseCylinderHomeomorph_apply]

theorem positiveExteriorBaseMap_mapInv {R : ℝ} (hR : 0 < R)
    (x : positiveExteriorBase R) :
    positiveExteriorBaseMap hR (positiveExteriorBaseMapInv hR x) = x := by
    apply Subtype.ext
    change (exteriorBaseCylinderMap hR
      ((exteriorBaseCylinderHomeomorph hR).symm
        (⟨x.1, x.2.1⟩ : exteriorBase R)) : WithLp 2 (ℝ × ℝ)) = x.1
    rw [← exteriorBaseCylinderHomeomorph_apply]
    exact congrArg Subtype.val ((exteriorBaseCylinderHomeomorph hR).apply_symm_apply _)

/-- The positive quotient-cylinder carrier is exactly the open Cartesian base above. -/
def positiveExteriorBaseHomeomorph {R : ℝ} (hR : 0 < R) :
    positiveExteriorCylinderDomain R ≃ₜ positiveExteriorBase R where
  toFun := positiveExteriorBaseMap hR
  invFun := positiveExteriorBaseMapInv hR
  left_inv := positiveExteriorBaseMapInv_map hR
  right_inv := positiveExteriorBaseMap_mapInv hR
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((continuous_exteriorBaseCylinderMap hR).comp continuous_subtype_val)
  continuous_invFun := by
    unfold positiveExteriorBaseMapInv
    apply Continuous.subtype_mk
    exact (exteriorBaseCylinderHomeomorph hR).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)

section GeometricEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- A regular graph-end identification strengthened by exactly one differential-geometric fact:
the Cartesian end parameter is a genuine local `C¹` diffeomorphism.  The underlying topological
identification and its immersion equality remain the previously audited structure. -/
structure SmoothImmersedRegularGraphEndIdentification
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (F : C2Immersion (M := M) I) where
  toImmersed : ImmersedRegularGraphEndIdentification I hR f F
  cartesianParam_isLocalDiffeomorph :
    letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    IsLocalDiffeomorph positiveExteriorGraphModel I 1
      (fun x : positiveExteriorBase R =>
        (toImmersed.chart I hf.continuous
          ((positiveExteriorBaseHomeomorph hR).symm x) : M))

/-- The actual Cartesian parameter map encoded by the strengthened identification. -/
def SmoothImmersedRegularGraphEndIdentification.cartesianParam
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) :
    positiveExteriorBase R → M :=
  fun x => (G.toImmersed.chart I hf.continuous
    ((positiveExteriorBaseHomeomorph hR).symm x) : M)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
@[simp]
theorem SmoothImmersedRegularGraphEndIdentification.cartesianParam_baseMap
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (p : positiveExteriorCylinderDomain R) :
    G.cartesianParam I (positiveExteriorBaseHomeomorph hR p) =
      (G.toImmersed.chart I hf.continuous p : M) := by
  simp [SmoothImmersedRegularGraphEndIdentification.cartesianParam]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Along the Cartesian parameter, the ambient immersion is literally the Euclidean graph. -/
theorem SmoothImmersedRegularGraphEndIdentification.immersion_cartesianParam
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) :
    F.toFun (G.cartesianParam I x) = positiveExteriorGraphAmbient3 f x := by
  unfold SmoothImmersedRegularGraphEndIdentification.cartesianParam
  rw [G.toImmersed.immersion_chart I hf.continuous]
  unfold positiveExteriorGraphAmbient3 exteriorGraphCylinderAmbient3
  unfold exteriorGraphCylinderMap exteriorGraphMapToAmbient exteriorGraphMap
  have hx := positiveExteriorBaseMap_mapInv hR x
  change graphAmbientToAmbient3
      (graphMap f
        (exteriorBaseCylinderMap hR
          ((positiveExteriorBaseHomeomorph hR).symm x).1 : WithLp 2 (ℝ × ℝ))) =
    graphAmbientToAmbient3 (graphMap f x.1)
  congr 2
  exact congrArg Subtype.val hx

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Differentiating the actual Cartesian immersion identity and using the local-diffeomorphism
property gives the tangent range of the surface.  The final range equality is a theorem, not a
field of the strengthened identification. -/
theorem SmoothImmersedRegularGraphEndIdentification.tangentImage_chart_eq_graph_range
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (p : positiveExteriorCylinderDomain R) :
    tangentImage F (G.toImmersed.chart I hf.continuous p : M) =
      (transportedGraphDifferential
        (fderiv ℝ f
          (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))).range := by
  letI : ChartedSpace (WithLp 2 (ℝ × ℝ)) (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let x : positiveExteriorBase R := positiveExteriorBaseHomeomorph hR p
  let P : positiveExteriorBase R → M := G.cartesianParam I
  let L := mfderiv positiveExteriorGraphModel I P x
  let A := mfderiv positiveExteriorGraphModel positiveExteriorGraphModel
    (Subtype.val : positiveExteriorBase R → WithLp 2 (ℝ × ℝ)) x
  let B := tangentToPositiveExteriorGraphBase x.1
  let BA := B.comp A
  let D := (transportedGraphDifferential (fderiv ℝ f x.1)).comp BA
  have hP : MDifferentiableAt positiveExteriorGraphModel I P x :=
    (G.cartesianParam_isLocalDiffeomorph x).mdifferentiableAt (by norm_num)
  have hL : Function.Surjective L :=
    ((G.cartesianParam_isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by norm_num)).surjective
  have hA : Function.Surjective A :=
    mfderiv_positiveExteriorBase_val_surjective R x
  have hB : Function.Surjective B :=
    (NormedSpace.fromTangentSpace x.1).surjective
  have hBA : Function.Surjective BA := hB.comp hA
  have heq : F.toFun ∘ P = positiveExteriorGraphAmbient3 f := by
    funext y
    exact G.immersion_cartesianParam I y
  have hF : MDifferentiableAt I 𝓘(ℝ, Ambient3) F.toFun (P x) :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  have hmfcomp :
      mfderiv positiveExteriorGraphModel 𝓘(ℝ, Ambient3) (F.toFun ∘ P) x =
        (mfderiv I 𝓘(ℝ, Ambient3) F.toFun (P x)).comp L :=
    mfderiv_comp x hF hP
  have hmvcomp :
      mvfderiv positiveExteriorGraphModel (F.toFun ∘ P) x =
        (ambientDifferential F (P x)).comp L := by
    unfold ambientDifferential mvfderiv
    rw [hmfcomp]
    rfl
  have hchain : (ambientDifferential F (P x)).comp L = D := by
    calc
      (ambientDifferential F (P x)).comp L =
          mvfderiv positiveExteriorGraphModel (F.toFun ∘ P) x := by
            exact hmvcomp.symm
      _ = mvfderiv positiveExteriorGraphModel
          (positiveExteriorGraphAmbient3 f) x := by rw [heq]
      _ = D := mvfderiv_positiveExteriorGraphAmbient3
        (hf.of_le (by norm_num)) x
  let S : WithLp 2 (ℝ × ℝ) →L[ℝ] TangentSpace positiveExteriorGraphModel x :=
    (NormedSpace.fromTangentSpace x.1).symm.toContinuousLinearMap
  let L0 := L.comp S
  let D0 := D.comp S
  have hS : Function.Surjective S :=
    (NormedSpace.fromTangentSpace x.1).symm.surjective
  have hL0 : Function.Surjective L0 := hL.comp hS
  have hchain0 : (ambientDifferential F (P x)).comp L0 = D0 := by
    calc
      (ambientDifferential F (P x)).comp L0 =
          ((ambientDifferential F (P x)).comp L).comp S := by rfl
      _ = D.comp S := congrArg (fun T => T.comp S) hchain
      _ = D0 := rfl
  have htangent0 : tangentImage F (P x) = D0.range :=
    tangentImage_eq_range_of_surjective_parameterDifferential
      (I := I) (V := WithLp 2 (ℝ × ℝ))
      F (P x) L0 hL0 D0 hchain0
  have hD0range : D0.range = D.range := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨S v, rfl⟩
    · rintro ⟨w, rfl⟩
      rcases hS w with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      change D (S v) = D w
      rw [hv]
  have htangent : tangentImage F (P x) = D.range := htangent0.trans hD0range
  have hDrange : D.range =
      (transportedGraphDifferential (fderiv ℝ f x.1)).range := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨BA v, rfl⟩
    · rintro ⟨w, rfl⟩
      rcases hBA w with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      change transportedGraphDifferential (fderiv ℝ f x.1) (BA v) =
        transportedGraphDifferential (fderiv ℝ f x.1) w
      rw [hv]
  have hpoint : P x = (G.toImmersed.chart I hf.continuous p : M) := by
    exact G.cartesianParam_baseMap I p
  have hbase : (x : WithLp 2 (ℝ × ℝ)) =
      (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)) := rfl
  rw [← hpoint, ← hbase]
  exact htangent.trans hDrange

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

set_option linter.style.haveILetI false in
/-- Correctly normalized literal graph-end transport whose first-order compatibility is fully
derived from the genuine Cartesian local diffeomorphism and the differentiated immersion
identity.  The constructor has no tangent-range or projection-equality argument. -/
def SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
      (hE : Module.finrank ℝ E = 2) (i : Fin 3),
      (riemannianMeasure (M := M) I μ b).restrict G.toImmersed.endSet =
          Measure.map
            (fun p : positiveExteriorCylinderDomain R ↦
              (G.toImmersed.chart I hf.continuous p : M))
            (positiveLiteralGraphGeometricAreaMeasure hR f) →
      (∀ p : positiveExteriorCylinderDomain R,
        ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
            (G.toImmersed.chart I hf.continuous p : M) : ℝ) : ℂ) =
          exteriorCoordinateHessianNorm hR f hf i p) →
      LiteralGraphEndTransport I μ b hR f (immersionPlanarRadius F)
        (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
        (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
        (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))
        (exteriorCoordinateValue hR f i)
        (exteriorCoordinateGradientNorm hR f i)
        (exteriorCoordinateHessianNorm hR f hf i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro cov hE i harea hhessian
  exact
    SteklovLean.RegularEndFirstDerivativeCompatibility.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_tangentImage_eq
      μ b hf G.toImmersed cov hE i harea
      (G.tangentImage_chart_eq_graph_range I) hhessian

end GeometricEnd

end SteklovLean.RegularEndSmoothParametrization

section AxiomCheck

/-- info: 'SteklovLean.RegularEndSmoothParametrization.positiveExteriorBaseSubtypePartialDiffeomorph_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.positiveExteriorBaseSubtypePartialDiffeomorph_two

/-- info: 'SteklovLean.RegularEndSmoothParametrization.positiveExteriorBaseHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.positiveExteriorBaseHomeomorph

/-- info: 'SteklovLean.RegularEndSmoothParametrization.mfderiv_positiveExteriorBase_val_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.mfderiv_positiveExteriorBase_val_surjective

/-- info: 'SteklovLean.RegularEndSmoothParametrization.mfderiv_positiveExteriorGraphAmbient3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.mfderiv_positiveExteriorGraphAmbient3

/-- info: 'SteklovLean.RegularEndSmoothParametrization.mvfderiv_positiveExteriorGraphAmbient3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.mvfderiv_positiveExteriorGraphAmbient3

/-- info: 'SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.immersion_cartesianParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.immersion_cartesianParam

/-- info: 'SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.tangentImage_chart_eq_graph_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.tangentImage_chart_eq_graph_range

/-- info: 'SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSmoothParametrization.SmoothImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport

end AxiomCheck
