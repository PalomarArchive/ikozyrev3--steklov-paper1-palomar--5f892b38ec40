module

public import SteklovLean.ImmersionFrameMinimality
public import SteklovLean.RegularEndChartSecond
public import SteklovLean.CoordinateWeakHessianTrace
public import SteklovLean.RegularEndFramedConstruction

@[expose] public section

/-! # The minimal graph height equation from the original end geometry

The genuine scalar Gauss formula and the actual graph orthonormal tangent
frame identify the coordinate trace. The positive vertical component of the
graph normal then gives the metric trace equation for the height's ordinary
second derivative. An independently framed original exterior end supplies
this equation through its proved restriction/extension construction, without
assuming minimality of a replacement graph or prescribing the graph PDE.
-/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace BigOperators Topology
namespace SteklovLean.RegularEndMinimalHeightTrace
open ImmersionCoordinates ImmersionPullbackMetric ImmersionNormalProjection
open ImmersionPointwiseSecondFundamentalForm ImmersionMinimalCoordinates
open RegularEndCoordinateHessianCompatibility RegularEndCoordinateHessianNorm
open RegularEndCoordinateGradientNorm RegularEndGraph RegularEndSmoothParametrization
open RegularEndCoordinateGrowth HuberOssermanGraphCarrier CoordinateWeakD2
open CoordinateWeakHessianTrace IntrinsicHessianTrace

section IdentifiedGraph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsManifold I ∞ M] in
private theorem tangent_range {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (x : positiveExteriorBase R) :
    tangentImage F (G.toSmooth.cartesianParam I x) =
      (RegularEndFirstDerivativeCompatibility.transportedGraphDifferential (fderiv ℝ f x.1)).range := by
  let p := (positiveExteriorBaseHomeomorph hR).symm x
  have hp := G.toSmooth.tangentImage_chart_eq_graph_range I p
  have hpoint : G.toSmooth.cartesianParam I x =
      (G.toSmooth.toImmersed.chart I hf.continuous p : M) := by
    have hx := (positiveExteriorBaseHomeomorph hR).apply_symm_apply x
    rw [← hx]
    exact G.toSmooth.cartesianParam_baseMap I p
  have hbase : (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)) = x.1 :=
    congrArg Subtype.val ((positiveExteriorBaseHomeomorph hR).apply_symm_apply x)
  rw [← hpoint, hbase] at hp
  exact hp

/-- Minimality of the original immersion makes the actual coordinate
Hessian trace in the graph orthonormal tangent frame vanish. The tangent
image and tensor identities are derived, not supplied. -/
theorem coordinate_trace_eq_zero {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ E = 2) (hminimal : IsMinimalImmersion F hE)
    (x : positiveExteriorBase R) (i : Fin 3) :
    (∑ j : Fin 2, graphCoordinateHessianCoefficient i f x.1 hf.contDiffAt j j) = 0 := by
  let p := G.toSmooth.cartesianParam I x
  have hrange := tangent_range G x
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  let b := graphIntrinsicFrameOrthonormalBasis F hE p (fderiv ℝ f x.1) hrange
  have hz := pullbackIntrinsicHessianTrace_coordinate_eq_zero_of_minimal I F hE hminimal i p
  change intrinsicTrace (coordinateIntrinsicHessian F i p) = 0 at hz
  rw [intrinsicTrace_eq_sum_diagonal _ b] at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j _
  have hbj : b j = graphIntrinsicFrameLift F p (fderiv ℝ f x.1) j := by
    simp [b, graphIntrinsicFrameOrthonormalBasis]
  rw [hbj]
  change graphCoordinateHessianCoefficient i f x.1 hf.contDiffAt j j =
    coordinateIntrinsicHessian F i p
      (graphIntrinsicFrameLift F p (fderiv ℝ f x.1) j)
      (graphIntrinsicFrameLift F p (fderiv ℝ f x.1) j)
  rw [coordinateIntrinsicHessian_eq_gauss]
  exact (G.coordinatePointwiseSecondFundamentalForm_graphIntrinsicFrameLift x hrange i j j).symm

private theorem vertical_coefficient {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 2) :
    graphCoordinateHessianCoefficient 2 f x hf j k =
      (‖graphNormalCandidate (fderiv ℝ f x)‖⁻¹) ^ 2 *
        iteratedFDeriv ℝ 2 f x
          ![graphIntrinsicFrame (fderiv ℝ f x) j, graphIntrinsicFrame (fderiv ℝ f x) k] := by
  rw [graphCoordinateHessianCoefficient, graphParametricSecondFundamentalForm_apply,
    inner_graphUnitNormal_iteratedFDeriv_two_graphMap hf]
  have hn : inner ℝ (graphAmbientStandardVector 2) (graphUnitNormal (fderiv ℝ f x)) =
      ‖graphNormalCandidate (fderiv ℝ f x)‖⁻¹ := by
    rw [graphUnitNormal, real_inner_smul_right]
    simp [graphAmbientStandardVector, graphNormalCandidate, WithLp.prod_inner_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply]
  rw [hn]
  ring

/-- The height's genuine second derivative has zero trace in its induced
graph frame, derived from geometric minimality through the scalar Gauss formula. -/
theorem height_trace_eq_zero {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {hf : ContDiff ℝ 2 f} {F : C2Immersion (M := M) I}
    (G : C2SmoothImmersedRegularGraphEndIdentification hR f hf F)
    (hE : Module.finrank ℝ E = 2) (hminimal : IsMinimalImmersion F hE)
    (x : positiveExteriorBase R) :
    (∑ j : Fin 2, iteratedFDeriv ℝ 2 f x.1
      ![graphIntrinsicFrame (fderiv ℝ f x.1) j, graphIntrinsicFrame (fderiv ℝ f x.1) j]) = 0 := by
  have h := coordinate_trace_eq_zero G hE hminimal x 2
  simp_rw [vertical_coefficient hf.contDiffAt] at h
  rw [← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero 2 (inv_ne_zero (ne_of_gt (norm_pos_graphNormalCandidate _))))

end IdentifiedGraph


private theorem cofactor_zero_of_graph_trace
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    (A : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = A w v)
    (htrace : (∑ j : Fin 2, A (graphIntrinsicFrame f' j) (graphIntrinsicFrame f' j)) = 0) :
    graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) -
      2 * graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) +
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) *
        A (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) = 0 := by
  let u := graphIntrinsicFrame f'
  let N₀ := ‖graphFirstTangent f'‖
  let N₁ := ‖graphSecondRaw f'‖
  let c := inner ℝ (graphFirstUnit f') (graphDifferential f' (polarCoordinateOrthonormalBasis 1))
  have h0 : polarCoordinateOrthonormalBasis 0 = N₀ • u 0 := by
    apply graphDifferential_injective f'
    rw [map_smul, ambient_graphIntrinsicFrame_zero, graphFirstUnit, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (graphFirstTangent_ne_zero f')), one_smul]
    rfl
  have h1 : polarCoordinateOrthonormalBasis 1 = c • u 0 + N₁ • u 1 := by
    apply graphDifferential_injective f'
    rw [map_add, map_smul, map_smul, ambient_graphIntrinsicFrame_zero,
      ambient_graphIntrinsicFrame_one, graphSecondUnit, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (graphSecondRaw_ne_zero f')), one_smul,
      graphSecondRaw]
    dsimp only [c]
    abel
  let g := RegularEndGraph.graphPullbackInnerCLM f'
  have hg (j k : Fin 2) : g (u j) (u k) = if j = k then 1 else 0 :=
    graphPullbackMetric_graphIntrinsicFrame f' j k
  change g (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) -
      2 * g (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) +
      g (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) *
        A (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) = 0
  have hg00 : g (u 0) (u 0) = 1 := (hg 0 0).trans (ite_eq_left rfl)
  have hg11 : g (u 1) (u 1) = 1 := (hg 1 1).trans (ite_eq_left rfl)
  have hg01 : g (u 0) (u 1) = 0 := (hg 0 1).trans (ite_eq_right (by decide))
  have hg10 : g (u 1) (u 0) = 0 := (hg 1 0).trans (ite_eq_right (by decide))
  rw [h0, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg00, hg11, hg01, hg10,
    mul_one, mul_zero, add_zero, zero_add]
  rw [hA (u 1) (u 0)]
  simp only [Fin.sum_univ_two] at htrace
  linear_combination (N₀ ^ 2 * N₁ ^ 2) * htrace

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The exact nonlinear minimal graph equation on the whole exterior end.
This is the analytic datum needed by the conformal-coordinate construction;
it can be derived from geometric minimality in any equivalent source model. -/
def MinimalGraphEquation (D : RegularEndCompactCore.ExteriorRegularGraphEnd F) : Prop :=
  ∀ x : positiveExteriorBase D.R,
    let p := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 0)
    let q := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 1)
    let B := fderiv ℝ (fderiv ℝ D.f) x.1
    (1 + q ^ 2) * B (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 0) -
      2 * p * q * B (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 1) +
      (1 + p ^ 2) * B (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) = 0

/-- Every point of the original exterior-only height satisfies the induced
metric trace equation. The end's own ambient frame and the auxiliary global
height extension are both constructed and eliminated from the conclusion. -/
theorem original_height_trace_eq_zero
    (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) (x : positiveExteriorBase D.R) :
    (∑ j : Fin 2, iteratedFDeriv ℝ 2 D.f x.1
      ![graphIntrinsicFrame (fderiv ℝ D.f x.1) j, graphIntrinsicFrame (fderiv ℝ D.f x.1) j]) = 0 := by
  let S := (D.R + ‖(x : WithLp 2 (ℝ × ℝ))‖) / 2
  have hRS : D.R < S := by dsimp [S]; linarith [x.2.1]
  have hSx : S < ‖(x : WithLp 2 (ℝ × ℝ))‖ := by dsimp [S]; linarith [x.2.1]
  let Q := RegularEndFramedConstruction.framedDatum D hRS
  have hQR : Q.R = S := RegularEndFramedConstruction.framedDatum_radius D hRS
  let y : positiveExteriorBase Q.R := ⟨x.1, by
    change Q.R < ‖x.1‖ ∧ 1 < ‖x.1‖
    rw [hQR]
    exact ⟨hSx, x.2.2⟩⟩
  have hm := ImmersionFrameMinimality.isMinimalImmersion_postcompose F D.frame hE hminimal
  have htrace := height_trace_eq_zero Q.identification hE hm y
  have heq : Q.f =ᶠ[𝓝 (x : WithLp 2 (ℝ × ℝ))] D.f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hSx] with z hz
    exact RegularEndFramedConstruction.framedDatum_height D hRS z hz.le
  change (∑ j : Fin 2, iteratedFDeriv ℝ 2 Q.f x.1
    ![graphIntrinsicFrame (fderiv ℝ Q.f x.1) j, graphIntrinsicFrame (fderiv ℝ Q.f x.1) j]) = 0 at htrace
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds, heq.fderiv_eq] at htrace
  exact htrace

/-- The explicit Cartesian minimal graph equation for the original
exterior-only height. All first and second derivatives are those of D.f;
no coordinate PDE or framed minimality is an input. -/
theorem original_height_equation
    (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) (x : positiveExteriorBase D.R) :
    let p := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 0)
    let q := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 1)
    let B := fderiv ℝ (fderiv ℝ D.f) x.1
    (1 + q ^ 2) * B (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 0) -
      2 * p * q * B (polarCoordinateOrthonormalBasis 0) (polarCoordinateOrthonormalBasis 1) +
      (1 + p ^ 2) * B (polarCoordinateOrthonormalBasis 1) (polarCoordinateOrthonormalBasis 1) = 0 := by
  have hf : ContDiffAt ℝ 2 D.f x.1 :=
    D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  have ht := original_height_trace_eq_zero D hE hminimal x
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
  have h := cofactor_zero_of_graph_trace (fderiv ℝ D.f x.1) (fderiv ℝ (fderiv ℝ D.f) x.1)
    (hf.isSymmSndFDerivAt (by norm_num)) ht
  simp only [graphPullbackMetric_apply] at h
  rw [polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)] at h
  dsimp only
  convert h using 1
  ring

/-- Geometric minimality supplies the exact graph equation as one reusable
whole-end datum. -/
theorem minimalGraphEquation_of_minimal
    (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) : MinimalGraphEquation D :=
  fun x ↦ original_height_equation D hE hminimal x

end SteklovLean.RegularEndMinimalHeightTrace

/-- info: 'SteklovLean.RegularEndMinimalHeightTrace.coordinate_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndMinimalHeightTrace.coordinate_trace_eq_zero

/-- info: 'SteklovLean.RegularEndMinimalHeightTrace.height_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndMinimalHeightTrace.height_trace_eq_zero

/-- info: 'SteklovLean.RegularEndMinimalHeightTrace.original_height_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndMinimalHeightTrace.original_height_trace_eq_zero

/-- info: 'SteklovLean.RegularEndMinimalHeightTrace.original_height_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndMinimalHeightTrace.original_height_equation

/-- info: 'SteklovLean.RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal
