module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphLocalAtlas

@[expose] public section

/-!
# The canonical transition atlas of a smooth regular graph end

An `IsLocalDiffeomorph` into a manifold with a fixed charted structure does not make the target
chart coordinates equal to the source coordinates.  What it does provide canonically is a
countable cover by source patches landing in actual target chart sources, together with smooth
local transition maps.  This module constructs that cover without an adapted-atlas premise and
records the exact invariant pullback-metric identity.  Naturality of the project's custom
`riemannianMeasure` under this nontrivial local diffeomorphism remains a separate theorem.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace ENNReal

noncomputable section

namespace SteklovLean.RegularEndGraphAtlasConstructor

open SteklovLean
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionGaussTensoriality
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndGraphMetricCompatibility
open SteklovLean.RegularEndGraphLocalAtlas
open SteklovLean.RegularEndSmoothParametrization
open SteklovLean.RegularEndFirstDerivativeCompatibility

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ GraphBase H)
  [ChartedSpace H M] [IsManifold I 2 M]

/-- The canonical neighborhood of `x` on which the Cartesian end parameter lands in the actual
target chart centered at its image. -/
def cartesianChartSourceNeighborhood
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) : Set (positiveExteriorBase R) :=
  G.cartesianParam I ⁻¹' (chartAt H (G.cartesianParam I x)).source

theorem isOpen_cartesianChartSourceNeighborhood
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) :
    IsOpen (cartesianChartSourceNeighborhood I G x) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  exact (chartAt H (G.cartesianParam I x)).open_source.preimage
    G.cartesianParam_isLocalDiffeomorph.contMDiff.continuous

theorem mem_cartesianChartSourceNeighborhood
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) :
    x ∈ cartesianChartSourceNeighborhood I G x := by
  exact mem_chart_source H (G.cartesianParam I x)

/-- A countable cover by genuine source patches landing in fixed target-chart sources.  Unlike
`SmoothEndLocalAtlasCompatibility`, this structure does not ask that target coordinates be the
identity on the source patch. -/
structure SmoothEndTransitionAtlasCompatibility
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    (F : C2Immersion (M := M) I)
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) where
  patch : ℕ → Set (positiveExteriorBase R)
  patch_open : ∀ n, IsOpen (patch n)
  patch_cover : ⋃ n, patch n = Set.univ
  center : ℕ → M
  cartesianParam_mem_source : ∀ n x, x ∈ patch n →
    G.cartesianParam I x ∈ (chartAt H (center n)).source

/-- The countable transition atlas is chosen canonically from the ordinary target atlas by the
Lindelöf property of the second-countable Cartesian exterior. -/
noncomputable def SmoothImmersedRegularGraphEndIdentification.transitionAtlas
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F) :
    SmoothEndTransitionAtlasCompatibility I hR f hf F G := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  let U : positiveExteriorBase R → Set (positiveExteriorBase R) :=
    cartesianChartSourceNeighborhood I G
  have hUopen : ∀ x, IsOpen (U x) := fun x ↦
    isOpen_cartesianChartSourceNeighborhood I G x
  have hUcover : (Set.univ : Set (positiveExteriorBase R)) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.2 ⟨x, mem_cartesianChartSourceNeighborhood I G x⟩
  let hsel := isLindelof_univ.indexed_countable_subcover U hUopen hUcover
  let s : ℕ → positiveExteriorBase R := Classical.choose hsel
  have hs : Set.univ ⊆ ⋃ n, U (s n) := Classical.choose_spec hsel
  exact
    { patch := fun n ↦ U (s n)
      patch_open := fun n ↦ hUopen (s n)
      patch_cover := Set.eq_univ_of_univ_subset hs
      center := fun n ↦ G.cartesianParam I (s n)
      cartesianParam_mem_source := by
        intro n x hx
        exact hx }

/-- Actual target-chart coordinates of the Cartesian parameter.  These coordinates are generally
not `x`; they are the nontrivial transition map from the graph coordinates to the fixed atlas. -/
def SmoothEndTransitionAtlasCompatibility.transition
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) : positiveExteriorBase R → GraphBase :=
  fun x ↦ extChartAt I (A.center n) (G.cartesianParam I x)

theorem SmoothEndTransitionAtlasCompatibility.transition_mem_target
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    A.transition I n x ∈ (extChartAt I (A.center n)).target := by
  exact (extChartAt I (A.center n)).map_source
    (by simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)

/-- On every selected patch the nontrivial transition map is genuinely `C¹` at each point.  It
is not asserted to be the identity.  Bundling it as a local diffeomorphism into the ambient model
would additionally require an interior-target statement for the fixed manifold-with-corners
chart; no such premise is hidden here. -/
theorem SmoothEndTransitionAtlasCompatibility.transition_contMDiffAt
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ContMDiffAt positiveExteriorGraphModel positiveExteriorGraphModel 1
      (A.transition I n) x := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  have hs : G.cartesianParam I x ∈ (chartAt H (A.center n)).source :=
    A.cartesianParam_mem_source n x hx
  have hchart : ContMDiffAt I positiveExteriorGraphModel 1
      (extChartAt I (A.center n)) (G.cartesianParam I x) := by
    exact (contMDiffOn_extChartAt (I := I) (x := A.center n)).contMDiffAt
      ((chartAt H (A.center n)).open_source.mem_nhds hs)
  exact hchart.comp x (G.cartesianParam_isLocalDiffeomorph x).contMDiffAt

theorem SmoothEndTransitionAtlasCompatibility.chartInverse_transition
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    (extChartAt I (A.center n)).symm (A.transition I n x) =
      G.cartesianParam I x := by
  exact (extChartAt I (A.center n)).left_inv
    (by simpa only [extChartAt_source] using A.cartesianParam_mem_source n x hx)

/-- In the nontrivial transition coordinates, the actual chart representative of the immersion
still evaluates to the literal graph. -/
theorem SmoothEndTransitionAtlasCompatibility.immersionInChart_transition
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    {G : SmoothImmersedRegularGraphEndIdentification I hR f hf F}
    (A : SmoothEndTransitionAtlasCompatibility I hR f hf F G)
    (n : ℕ) (x : positiveExteriorBase R) (hx : x ∈ A.patch n) :
    SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart
        F (A.center n) (A.transition I n x) =
      SteklovLean.RegularEndGraphMetricCompatibility.graphMapAmbient3 f x := by
  unfold SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart
    SteklovLean.RegularEndGraphMetricCompatibility.graphMapAmbient3
  change F.toFun ((extChartAt I (A.center n)).symm (A.transition I n x)) = _
  rw [A.chartInverse_transition I n x hx]
  exact G.immersion_cartesianParam I x

/-- The invariant metric pulled back through the genuine Cartesian parameter is exactly the
metric induced by the literal ambient graph differential.  This theorem is independent of a
choice of target chart and is the correct replacement for a false `chartAt ∘ G = id` claim. -/
theorem SmoothImmersedRegularGraphEndIdentification.pullbackInner_cartesianParam
    {R : ℝ} {hR : 0 < R} {f : GraphBase → ℝ} {hf : ContDiff ℝ 2 f}
    {F : C2Immersion (M := M) I}
    (G : SmoothImmersedRegularGraphEndIdentification I hR f hf F)
    (x : positiveExteriorBase R) :
    letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
      positiveExteriorBaseChartedSpace R
    ∀ v w : TangentSpace positiveExteriorGraphModel x,
      pullbackInner F (G.cartesianParam I x)
          (mfderiv positiveExteriorGraphModel I (G.cartesianParam I) x v)
          (mfderiv positiveExteriorGraphModel I (G.cartesianParam I) x w) =
        inner ℝ (mvfderiv positiveExteriorGraphModel
          (positiveExteriorGraphAmbient3 f) x v)
          (mvfderiv positiveExteriorGraphModel
            (positiveExteriorGraphAmbient3 f) x w) := by
  letI : ChartedSpace GraphBase (positiveExteriorBase R) :=
    positiveExteriorBaseChartedSpace R
  intro v w
  let P : positiveExteriorBase R → M := G.cartesianParam I
  have hP : MDifferentiableAt positiveExteriorGraphModel I P x :=
    (G.cartesianParam_isLocalDiffeomorph x).mdifferentiableAt (by norm_num)
  have hF : MDifferentiableAt I 𝓘(ℝ, Ambient3) F.toFun (P x) :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  have heq : F.toFun ∘ P = positiveExteriorGraphAmbient3 f := by
    funext y
    exact G.immersion_cartesianParam I y
  have hchain :
      (ambientDifferential F (P x)).comp
          (mfderiv positiveExteriorGraphModel I P x) =
        mvfderiv positiveExteriorGraphModel (positiveExteriorGraphAmbient3 f) x := by
    calc
      (ambientDifferential F (P x)).comp
          (mfderiv positiveExteriorGraphModel I P x) =
        mvfderiv positiveExteriorGraphModel (F.toFun ∘ P) x := by
          unfold ambientDifferential mvfderiv
          rw [mfderiv_comp x hF hP]
          rfl
      _ = mvfderiv positiveExteriorGraphModel
          (positiveExteriorGraphAmbient3 f) x := by rw [heq]
  rw [pullbackInner_apply]
  change inner ℝ
      (((ambientDifferential F (P x)).comp
        (mfderiv positiveExteriorGraphModel I P x)) v)
      (((ambientDifferential F (P x)).comp
        (mfderiv positiveExteriorGraphModel I P x)) w) = _
  rw [hchain]

end SteklovLean.RegularEndGraphAtlasConstructor

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.transitionAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.transitionAtlas

/-- info: 'SteklovLean.RegularEndGraphAtlasConstructor.SmoothEndTransitionAtlasCompatibility.transition_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAtlasConstructor.SmoothEndTransitionAtlasCompatibility.transition_contMDiffAt

/-- info: 'SteklovLean.RegularEndGraphAtlasConstructor.SmoothEndTransitionAtlasCompatibility.immersionInChart_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAtlasConstructor.SmoothEndTransitionAtlasCompatibility.immersionInChart_transition

/-- info: 'SteklovLean.RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.pullbackInner_cartesianParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphAtlasConstructor.SmoothImmersedRegularGraphEndIdentification.pullbackInner_cartesianParam

end AxiomCheck
