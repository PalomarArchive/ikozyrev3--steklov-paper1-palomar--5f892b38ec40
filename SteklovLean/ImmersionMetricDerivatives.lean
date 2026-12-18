module

public import SteklovLean.ImmersionChartFlux
public import SteklovLean.InducedLeviCoefficientBounds

@[expose] public section

/-! # Coordinate derivatives of the original induced metric
Metric compatibility and torsion freedom of the constructed Levi connection
give the coefficient identities. No differentiated-metric equation is an input.
-/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionMetricDerivatives
open ImmersionCoordinates ImmersionPullbackMetric ImmersionInducedMetric ImmersionChartConormal
open ImmersionLeviCivita InducedLeviChristoffelTransition InducedLeviCoefficientBounds
open ImmersionPointwiseSecondFundamentalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- Components of the existing induced Christoffel map: output, direction, vector. -/
def gamma (k i j : Fin 2) (p : M) : ℝ :=
  b.repr (inducedLeviChristoffel F c p (b i) (b j)) k

theorem gamma_symm (p : M) (hp : p ∈ (chartAt H c).source) (k i j : Fin 2) :
    gamma F b c k i j p = gamma F b c k j i p := by
  unfold gamma
  rw [InducedCorrectedHessianBundle.inducedLeviChristoffel_symm F c p hp]

/-- The actual connection of chart-constant fields has these very coefficients. -/
theorem connection_axis (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    inducedLeviConnection F (chartConstantField (I := I) c (b j)) p (axis b c i p) =
      ∑ k, gamma F b c k i j p • axis b c k p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have hx (w : E) : chartFrameFib I c p w =
      (trivializationAt E (TangentSpace I) c).symmL ℝ p w :=
    DFunLike.congr_fun (chartFrame_eq_symmL I hp) w
  have hc := chartFrame_christoffel_eq_cov I (inducedLeviConnection F) c p (b i) (b j) hp
  rw [hx (b i)] at hc
  refine hc.symm.trans ?_
  change chartFrameFib I c p (inducedLeviChristoffel F c p (b i) (b j)) = _
  rw [hx]
  conv_lhs => rw [← b.sum_repr (inducedLeviChristoffel F c p (b i) (b j))]
  simp only [map_sum, map_smul]
  rfl

/-- Metric compatibility gives the actual differential of each Gram coefficient. -/
theorem mvfderiv_metricCoeff (p : M) (hp : p ∈ (chartAt H c).source) (i j k : Fin 2) :
    mvfderiv I (metricCoeff F b c j k) p (axis b c i p) =
      (∑ l, gamma F b c l i j p * metricCoeff F b c l k p) +
      ∑ l, gamma F b c l i k p * metricCoeff F b c j l p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hm := inducedLeviConnection_metric F
  unfold TangentContorsion.TangentMetricCompatible at hm
  rw [CovariantDerivative.isMetricCompatible_iff] at hm
  have hrule := hm (tangentExtension_mdifferentiableAt p (axis b c i p))
    (chartConstantField_mdifferentiableAt c p (b j) hp)
    (chartConstantField_mdifferentiableAt c p (b k) hp)
  have he : (fun q ↦ inner ℝ (chartConstantField (I := I) c (b j) q)
      (chartConstantField (I := I) c (b k) q)) =ᶠ[𝓝 p] metricCoeff F b c j k := by
    filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
    simp only [chartConstantField, chartFrameFib, chartFrame_eq_symmL I hq]
    rfl
  have hd : mvfderiv I (fun q ↦ inner ℝ (chartConstantField (I := I) c (b j) q)
      (chartConstantField (I := I) c (b k) q)) p = mvfderiv I (metricCoeff F b c j k) p := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  rw [hd] at hrule
  dsimp only at hrule
  simp only [tangentExtension_apply_self] at hrule
  rw [connection_axis F b c p hp i j, connection_axis F b c p hp i k] at hrule
  simp only [chartConstantField, chartFrameFib, chartFrame_eq_symmL I hp] at hrule
  change mvfderiv I (metricCoeff F b c j k) p (axis b c i p) =
    firstFundamentalForm F p (∑ l, gamma F b c l i j p • axis b c l p) (axis b c k p) +
    firstFundamentalForm F p (axis b c j p) (∑ l, gamma F b c l i k p • axis b c l p) at hrule
  simp only [firstFundamentalForm, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right] at hrule
  exact hrule

end SteklovLean.ImmersionMetricDerivatives

/-- info: 'SteklovLean.ImmersionMetricDerivatives.gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionMetricDerivatives.gamma

/-- info: 'SteklovLean.ImmersionMetricDerivatives.gamma_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionMetricDerivatives.gamma_symm

/-- info: 'SteklovLean.ImmersionMetricDerivatives.connection_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionMetricDerivatives.connection_axis

/-- info: 'SteklovLean.ImmersionMetricDerivatives.mvfderiv_metricCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionMetricDerivatives.mvfderiv_metricCoeff
