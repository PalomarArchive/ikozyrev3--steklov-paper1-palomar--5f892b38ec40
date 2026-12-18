module

public import SteklovLean.RegularEndGraphChartRegularity
public import SteklovLean.CoordinateDerivativeTail
public import SteklovLean.RegularEndGraphTransportConstructor

@[expose] public section

/-! # Constructing the original R3 graph-end carrier from the article's hypotheses

The source records the actual graph identification after an affine Euclidean
isometry, exterior smoothness and bounded gradient of the height, and the
article's differentiated remainder estimate. Coordinate derivatives are
written as the genuine iterated Fréchet derivative applied to ordered words
in the standard Cartesian orthonormal basis. Each word has its own eventual
constant and radius. Neither a common remainder threshold nor differential
properties of the graph chart are supplied.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndArticleCarrier
open ImmersionCoordinates RegularEndGraph RegularEndSmoothParametrization
open RegularEndCompactCore RegularEndCartesianRestriction

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)

/-- The differentiated regular graph end in R3 from the article's definition.
The graph lies in the original surface; its smooth inverse is a conclusion. -/
structure ArticleRegularGraphEnd where
  R : ℝ
  hR : 0 < R
  f : GraphBase → ℝ
  hf : ContDiffOn ℝ ∞ f {x | R < ‖x‖}
  endSet : Set M
  endSet_open : IsOpen endSet
  chart : positiveExteriorBase R ≃ₜ endSet
  frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3
  immersion_chart : ∀ x, frame (F.toFun (chart x : M)) = positiveExteriorGraphAmbient3 f x
  a : ℝ
  b : ℝ
  C : ℝ × ℝ
  bounded_gradient : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : GraphBase, R < ‖x‖ → ‖fderiv ℝ f x‖ ≤ C
  differentiated_remainder : ∀ n : ℕ, ∀ α : Fin n → Fin 2,
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∃ T : ℝ, ∀ x : GraphBase, T < ‖x‖ →
      |iteratedFDeriv ℝ n (cartesianRegularResidual f a b C) x
        (fun i ↦ polarCoordinateOrthonormalBasis (α i))| ≤ Cn / ‖x‖ ^ (n + 2)

variable {F}

/-- The article graph chart is one-to-one on its actual source end: equality
of two immersed points gives equality of their graph parameters and then of
the chart points. -/
theorem injOn_endSet (G : ArticleRegularGraphEnd F) :
    Set.InjOn F.toFun G.endSet := by
  intro p hp q hq hpq
  let x : positiveExteriorBase G.R := G.chart.symm ⟨p, hp⟩
  let y : positiveExteriorBase G.R := G.chart.symm ⟨q, hq⟩
  have hx : (G.chart x : M) = p := by simp [x]
  have hy : (G.chart y : M) = q := by simp [y]
  have hgraph : positiveExteriorGraphAmbient3 G.f x =
      positiveExteriorGraphAmbient3 G.f y := by
    calc
      positiveExteriorGraphAmbient3 G.f x =
          G.frame (F.toFun (G.chart x : M)) := (G.immersion_chart x).symm
      _ = G.frame (F.toFun (G.chart y : M)) := by rw [hx, hy, hpq]
      _ = positiveExteriorGraphAmbient3 G.f y := G.immersion_chart y
  have hgraphMap : graphMap G.f (x : GraphBase) =
      graphMap G.f (y : GraphBase) := by
    have hambient :
        SteklovLean.RegularEndGraphTransportConstructor.graphAmbientAmbient3Homeomorph
          (graphMap G.f (x : GraphBase)) =
        SteklovLean.RegularEndGraphTransportConstructor.graphAmbientAmbient3Homeomorph
          (graphMap G.f (y : GraphBase)) := by
      simpa [positiveExteriorGraphAmbient3,
        SteklovLean.RegularEndGraphTransportConstructor.graphAmbientAmbient3Homeomorph] using hgraph
    exact SteklovLean.RegularEndGraphTransportConstructor.graphAmbientAmbient3Homeomorph.injective
      hambient
  have hxy : x = y := Subtype.ext (graphMap_injective G.f hgraphMap)
  calc
    p = (G.chart x : M) := hx.symm
    _ = (G.chart y : M) := by rw [hxy]
    _ = q := hy

/-- Construct one restricted geometric carrier from the original article data.
The same height, Euclidean frame, coefficients and actual surface points are retained. -/
theorem exists_exterior_carrier (G : ArticleRegularGraphEnd F) :
    ∃ S : ℝ, ∃ hRS : G.R ≤ S, ∃ D : ExteriorRegularGraphEnd F,
    ∃ hD : D.R = S, G.R < S ∧ 1 < S ∧ D.f = G.f ∧ D.frame = G.frame ∧
      D.a = G.a ∧ D.b = G.b ∧ D.C = G.C ∧
      D.endSet = restrictedEnd hRS G.chart ∧
      ∀ x : positiveExteriorBase S,
        (D.chart (hD.symm ▸ x) : M) =
          (G.chart (baseInclusion hRS x) : M) := by
  obtain ⟨S, A₀, A₂, hRS, h1S, hA₀, hA₂, hvalue, hsecond⟩ :=
    CoordinateDerivativeTail.exists_value_second_tail polarCoordinateOrthonormalBasis
      (cartesianRegularResidual G.f G.a G.b G.C) G.R G.differentiated_remainder
  obtain ⟨Cslope, hCslope, hslope⟩ := G.bounded_gradient
  have hf : ContDiffOn ℝ 2 G.f {x | G.R < ‖x‖} := G.hf.of_le (by norm_num)
  let D : ExteriorRegularGraphEnd F :=
    { R := S
      hR := G.hR.trans hRS
      f := G.f
      hf := hf.mono (fun x hx ↦ hRS.trans hx)
      endSet := restrictedEnd hRS.le G.chart
      endSet_open := isOpen_restrictedEnd hRS.le G.endSet_open G.chart
      chart := restrictedCartesianHomeomorph hRS.le G.chart
      frame := G.frame
      immersion_chart := fun x ↦ G.immersion_chart (baseInclusion hRS.le x)
      chart_contMDiff_two := contMDiff_restrictedCartesianHomeomorph hRS.le G.chart 2
        (RegularEndGraphChartRegularity.chart_contMDiff hf G.chart G.frame G.immersion_chart)
      chart_isLocalDiffeomorph := isLocalDiffeomorph_restrictedCartesianHomeomorph hRS.le G.chart
        (RegularEndGraphChartRegularity.chart_isLocalDiffeomorph hf G.endSet_open G.chart
          G.frame G.immersion_chart)
      a := G.a
      b := G.b
      C := G.C
      A₀ := A₀
      A₂ := A₂
      Cslope := Cslope
      hA₀ := hA₀
      hA₂ := hA₂
      hCslope := hCslope
      residual_value := fun x ↦ hvalue x.1 x.2
      residual_second := fun x ↦ hsecond x.1 x.2
      slope := fun x ↦ hslope x.1 (hRS.trans x.2) }
  refine ⟨S, hRS.le, D, rfl, hRS, h1S, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro x
  rfl

end SteklovLean.RegularEndArticleCarrier

/-- info: 'SteklovLean.RegularEndArticleCarrier.ArticleRegularGraphEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCarrier.ArticleRegularGraphEnd

/-- info: 'SteklovLean.RegularEndArticleCarrier.injOn_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCarrier.injOn_endSet

/-- info: 'SteklovLean.RegularEndArticleCarrier.exists_exterior_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndArticleCarrier.exists_exterior_carrier
