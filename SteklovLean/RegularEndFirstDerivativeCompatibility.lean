module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndGraphTransportConstructor

@[expose] public section

/-!
# First-derivative compatibility on an actual regular graph end

For the pullback metric of a genuine `C2Immersion`, the pointwise dual norm of an ambient
coordinate differential is exactly the pullback-metric norm of the already constructed
coordinate gradient.  This removes the first clause of
`CoordinateFirstDerivativeCompatibility` without an added norm premise.

For the second clause, the module proves that equality of the actual tangent image with the
transported range of the literal graph differential implies equality of the two orthogonal
projections.  It also derives that range equality from a surjective parameter differential and
the genuine chain-rule equality.  The current `ImmersedRegularGraphEndIdentification.chart` is
only a homeomorphism, so its differentiability and that chain-rule equality are intentionally
left as the single explicit residual seam; they are not replaced by the desired projection
identity.
-/

open Bundle MeasureTheory Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndFirstDerivativeCompatibility

open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionCoordinateGradient
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.RegularEndGraphTransportConstructor
open SteklovLean.SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

set_option linter.style.haveILetI false in
/-- For the installed pullback metric, the dual norm of the actual coordinate differential is
the pullback-metric norm of its actual coordinate gradient. -/
theorem dfNorm_immersionCoordinate_eq_pullbackMetricNorm
    (F : C2Immersion (M := M) I) (p : M) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    Pointwise.dfNorm I (F.immersionCoordinate i) p =
      pullbackMetricNorm F p (coordinateGradient F p i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  unfold Pointwise.dfNorm
  have hdual : mvfderiv I (F.immersionCoordinate i) p =
      innerSL ℝ (coordinateGradient F p i) := by
    ext X
    change (mfderiv I 𝓘(ℝ, ℝ) (F.immersionCoordinate i) p X : ℝ) = _
    rw [← pullbackInner_coordinateGradient_eq_mfderiv]
    rfl
  rw [hdual, innerSL_apply_norm, pullbackMetricNorm]
  change Real.sqrt (pullbackInner F p (coordinateGradient F p i)
    (coordinateGradient F p i)) = _
  rw [pullbackInner_apply, norm_eq_sqrt_real_inner]

/-- The existing coordinate reading is a real-linear equivalence. -/
def graphAmbientAmbient3LinearEquiv : GraphAmbient ≃ₗ[ℝ] Ambient3 where
  toFun := graphAmbientToAmbient3
  invFun := ambient3ToGraphAmbient
  left_inv := graphAmbientToAmbient3_leftInverse
  right_inv := graphAmbientToAmbient3_rightInverse
  map_add' x y := by
    ext i
    fin_cases i <;> simp [graphAmbientToAmbient3]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [graphAmbientToAmbient3]

/-- The graph-ambient coordinate reading is an exact real-linear isometry. -/
def graphAmbientAmbient3LinearIsometryEquiv : GraphAmbient ≃ₗᵢ[ℝ] Ambient3 where
  toLinearEquiv := graphAmbientAmbient3LinearEquiv
  norm_map' := norm_graphAmbientToAmbient3

/-- Continuous-linear form of the graph-ambient coordinate isometry. -/
def graphAmbientToAmbient3CLM : GraphAmbient →L[ℝ] Ambient3 :=
  graphAmbientAmbient3LinearIsometryEquiv.toLinearIsometry.toContinuousLinearMap

/-- The literal graph differential transported into the actual `Ambient3`. -/
def transportedGraphDifferential (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] Ambient3 :=
  graphAmbientToAmbient3CLM.comp (graphDifferential f')

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- A surjective local parameter differential and the actual chain-rule identity imply equality
of the two tangent ranges.  This is the reusable endpoint needed once differentiability of the
regular-end chart is available. -/
theorem tangentImage_eq_range_of_surjective_parameterDifferential
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : C2Immersion (M := M) I) (p : M)
    (L : V →L[ℝ] TangentSpace I p) (hL : Function.Surjective L)
    (D : V →L[ℝ] Ambient3) (hchain : (ambientDifferential F p).comp L = D) :
    tangentImage F p = D.range := by
  ext z
  constructor
  · rintro ⟨X, rfl⟩
    rcases hL X with ⟨v, rfl⟩
    exact ⟨v, by simpa using congrArg (fun A : V →L[ℝ] Ambient3 ↦ A v) hchain.symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨L v, by simpa using congrArg (fun A : V →L[ℝ] Ambient3 ↦ A v) hchain⟩

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Equality of actual and transported literal tangent ranges forces equality of their
orthogonal projections.  The final projection equality is a conclusion, not a premise. -/
theorem tangentComponent_eq_graphTangentialComponent_of_tangentImage_eq
    (F : C2Immersion (M := M) I) (p : M) (i : Fin 3)
    (f' : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ)
    (hrange : tangentImage F p = (transportedGraphDifferential f').range) :
    tangentComponent F p (ambientStandardVector i) =
      graphAmbientToAmbient3 (graphTangentialComponent f' (graphAmbientStandardVector i)) := by
  let e := graphAmbientAmbient3LinearIsometryEquiv
  let z := graphAmbientStandardVector i
  let v := graphTangentialComponent f' z
  have hez : e z = ambientStandardVector i :=
    graphAmbientToAmbient3_graphAmbientStandardVector i
  have hv : e v ∈ tangentImage F p := by
    rw [hrange]
    rcases graphTangentialComponent_mem_range f' z with ⟨x, hx⟩
    exact ⟨x, congrArg e hx⟩
  have hortho : ∀ w ∈ tangentImage F p,
      inner ℝ (ambientStandardVector i - e v) w = 0 := by
    intro w hw
    rw [hrange] at hw
    rcases hw with ⟨x, rfl⟩
    change inner ℝ (ambientStandardVector i - e v) (e (graphDifferential f' x)) = 0
    rw [← hez, ← map_sub, e.inner_map_map]
    change inner ℝ (z - graphTangentialComponent f' z) (graphDifferential f' x) = 0
    have hn := graphNormalComponent_mem_range_orthogonal f' z
    rw [show z - graphTangentialComponent f' z = graphNormalComponent f' z by
      simp [graphTangentialComponent], real_inner_comm]
    exact hn (graphDifferential f' x) ⟨x, rfl⟩
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv hortho

section GeometricEnd

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- Along the derived end chart, tangent-range equality gives the exact literal projection
identity required by the transport constructor. -/
theorem tangentComponent_chart_eq_exteriorCoordinateTangentialVector
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (hTangentRange : ∀ p : positiveExteriorCylinderDomain R,
      tangentImage F (G.chart I hf p : M) =
        (transportedGraphDifferential
          (fderiv ℝ f (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))).range)
    (i : Fin 3) (p : positiveExteriorCylinderDomain R) :
    tangentComponent F (G.chart I hf p : M) (ambientStandardVector i) =
      graphAmbientToAmbient3 (exteriorCoordinateTangentialVector hR f i p) := by
  exact tangentComponent_eq_graphTangentialComponent_of_tangentImage_eq F
    (G.chart I hf p : M) i _ (hTangentRange p)

set_option linter.style.haveILetI false in
/-- Under the actual induced metric, the sole remaining first-order input is equality of tangent
ranges.  Both clauses of the older compatibility package are then proved. -/
theorem coordinateFirstDerivativeCompatibility_of_tangentImage_eq
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (hTangentRange : ∀ p : positiveExteriorCylinderDomain R,
      tangentImage F (G.chart I hf p : M) =
        (transportedGraphDifferential
          (fderiv ℝ f (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))).range)
    (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    CoordinateFirstDerivativeCompatibility I G hf i := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro p
    exact dfNorm_immersionCoordinate_eq_pullbackMetricNorm F _ i
  · intro p
    exact tangentComponent_chart_eq_exteriorCoordinateTangentialVector G hf hTangentRange i p

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

set_option linter.style.haveILetI false in
/-- Constructor for the correctly normalized geometric transport with no
`CoordinateFirstDerivativeCompatibility` argument.  Its only first-order residual is the
transparent tangent-range identity, to be obtained by differentiating the end chart. -/
def ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_tangentImage_eq
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I} (hf : ContDiff ℝ 2 f)
    (G : ImmersedRegularGraphEndIdentification I hR f F) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
      (hE : Module.finrank ℝ E = 2) (i : Fin 3),
      (riemannianMeasure (M := M) I μ b).restrict G.endSet =
          Measure.map
            (fun p : positiveExteriorCylinderDomain R ↦ (G.chart I hf.continuous p : M))
            (positiveLiteralGraphGeometricAreaMeasure hR f) →
      (∀ p : positiveExteriorCylinderDomain R,
        tangentImage F (G.chart I hf.continuous p : M) =
          (transportedGraphDifferential
            (fderiv ℝ f (exteriorBaseCylinderMap hR p.1 : WithLp 2 (ℝ × ℝ)))).range) →
      (∀ p : positiveExteriorCylinderDomain R,
        ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
            (G.chart I hf.continuous p : M) : ℝ) : ℂ) =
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
  intro cov hE i harea hTangentRange hhessian
  exact G.toLiteralGraphEndTransport I μ b hf cov hE i harea
    (coordinateFirstDerivativeCompatibility_of_tangentImage_eq G hf.continuous
      hTangentRange i) hhessian

end GeometricEnd

end SteklovLean.RegularEndFirstDerivativeCompatibility

section AxiomCheck

/-- info: 'SteklovLean.RegularEndFirstDerivativeCompatibility.dfNorm_immersionCoordinate_eq_pullbackMetricNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFirstDerivativeCompatibility.dfNorm_immersionCoordinate_eq_pullbackMetricNorm

/-- info: 'SteklovLean.RegularEndFirstDerivativeCompatibility.tangentImage_eq_range_of_surjective_parameterDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFirstDerivativeCompatibility.tangentImage_eq_range_of_surjective_parameterDifferential

/-- info: 'SteklovLean.RegularEndFirstDerivativeCompatibility.tangentComponent_eq_graphTangentialComponent_of_tangentImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFirstDerivativeCompatibility.tangentComponent_eq_graphTangentialComponent_of_tangentImage_eq

/-- info: 'SteklovLean.RegularEndFirstDerivativeCompatibility.coordinateFirstDerivativeCompatibility_of_tangentImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFirstDerivativeCompatibility.coordinateFirstDerivativeCompatibility_of_tangentImage_eq

/-- info: 'SteklovLean.RegularEndFirstDerivativeCompatibility.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_tangentImage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFirstDerivativeCompatibility.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport_of_tangentImage_eq

end AxiomCheck
