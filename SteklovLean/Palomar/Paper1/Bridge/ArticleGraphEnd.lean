module

public import SteklovLean.Palomar.Paper1.Bridge.GraphEstimates
public import SteklovLean.RegularEndArticleStandardSpectral

@[expose] public section

/-! B2.4: construct the article's regular end from the literal Challenge graph. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

def articleGraphEnd : RegularEndArticleCarrier.ArticleRegularGraphEnd
    ((fixedImmersion S).transContinuousLinearEquiv IndependentEndBoundaryCoordinates.modelEquiv) where
  R := graphTailRadius S.graphEnd
  hR := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  f := graphHeight S.graphEnd
  hf := graphHeight_smooth S.graphEnd
  endSet := graphTailSet S.graphEnd
  endSet_open := graphTailSet_open S.graphEnd
  chart := graphTailChart S.graphEnd
  frame := S.graphEnd.frame
  immersion_chart := by
    intro x
    have h := S.graphEnd.graph_eq (graphTailBaseMap S.graphEnd x)
    change S.graphEnd.frame (S.position (S.graphEnd.chart (graphTailBaseMap S.graphEnd x))) = _
    apply WithLp.ofLp_injective
    rw [h]
    funext i
    fin_cases i <;>
      simp [RegularEndSmoothParametrization.positiveExteriorGraphAmbient3,
        RegularEndCoordinateGrowth.graphAmbientToAmbient3, RegularEndGraph.graphMap,
        graphHeight, graphTailBaseMap, graphModelIsometry_symm_zero, graphModelIsometry_symm_one]
  a := S.graphEnd.A
  b := S.graphEnd.B
  C := (graphModelIsometry S.graphEnd.C).ofLp
  bounded_gradient := graphHeight_bounded_gradient S.graphEnd
  differentiated_remainder := graph_differentiated_remainder S.graphEnd

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.articleGraphEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.articleGraphEnd
