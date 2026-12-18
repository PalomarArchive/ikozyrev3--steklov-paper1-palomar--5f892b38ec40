module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RegularEndCoordinateStrongW22
public import SteklovLean.RegularEndGraphManifold
public import SteklovLean.ImmersionLeviCivita

@[expose] public section

/-!
# Constructing the regular-graph end transport from one immersed-end identification

This module removes the topological, radial, and coordinate-value fields from
`LiteralGraphEndTransport`.  The literal positive graph cylinder is first proved homeomorphic to
its actual range in `Ambient3`.  A geometric end is then supplied by one homeomorphism to that
range which preserves the ambient immersion.  The end chart, measurability, radial identity, and
coordinate-value pullback are consequences.

The induced-area identity and the two derivative-norm identifications remain separate residual
geometric theorems.  In particular, the invariant Hessian identification is not hidden: it still
requires agreement of the supplied connection with the induced Levi--Civita connection and the
scalar Hessian Gauss formula, neither of which follows from a topological homeomorphism.
-/

open Bundle MeasureTheory Set
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

noncomputable section

namespace SteklovLean.RegularEndGraphTransportConstructor

open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionCoordinateGradient
open SteklovLean.ImmersionNormalProjection
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.SecondOrderPre

/-- The inverse coordinate reading from the actual paper ambient space to the nested graph
ambient space. -/
def ambient3ToGraphAmbient (z : Ambient3) : GraphAmbient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).symm
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (ambientCoordinate 0 z, ambientCoordinate 1 z), ambientCoordinate 2 z)

theorem graphAmbientToAmbient3_leftInverse :
    Function.LeftInverse ambient3ToGraphAmbient graphAmbientToAmbient3 := by
  intro z
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ).injective
  apply Prod.ext
  · apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
    apply Prod.ext
    · change ambientCoordinate 0 (graphAmbientToAmbient3 z) =
        (WithLp.ofLp (WithLp.prodContinuousLinearEquiv 2 ℝ
          (WithLp 2 (ℝ × ℝ)) ℝ z).1).1
      exact ambientCoordinate_graphAmbientToAmbient3_zero z
    · change ambientCoordinate 1 (graphAmbientToAmbient3 z) =
        (WithLp.ofLp (WithLp.prodContinuousLinearEquiv 2 ℝ
          (WithLp 2 (ℝ × ℝ)) ℝ z).1).2
      exact ambientCoordinate_graphAmbientToAmbient3_one z
  · change ambientCoordinate 2 (graphAmbientToAmbient3 z) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ z).2
    exact ambientCoordinate_graphAmbientToAmbient3_two z

theorem graphAmbientToAmbient3_rightInverse :
    Function.RightInverse ambient3ToGraphAmbient graphAmbientToAmbient3 := by
  intro z
  ext i
  fin_cases i <;> simp [ambient3ToGraphAmbient, graphAmbientToAmbient3, ambientCoordinate]

/-- The coordinate reading used throughout the regular-graph modules is an actual homeomorphism,
not merely a continuous map. -/
def graphAmbientAmbient3Homeomorph : GraphAmbient ≃ₜ Ambient3 where
  toFun := graphAmbientToAmbient3
  invFun := ambient3ToGraphAmbient
  left_inv := graphAmbientToAmbient3_leftInverse
  right_inv := graphAmbientToAmbient3_rightInverse
  continuous_toFun := continuous_graphAmbientToAmbient3
  continuous_invFun := by
    unfold ambient3ToGraphAmbient
    fun_prop

/-- The coordinate homeomorphism is an isometry for the two nested `L²` product norms. -/
theorem norm_graphAmbientToAmbient3 (z : GraphAmbient) :
    ‖graphAmbientToAmbient3 z‖ = ‖z‖ := by
  have hamb := EuclideanSpace.real_norm_sq_eq (graphAmbientToAmbient3 z)
  have hout := WithLp.prod_norm_sq_eq_of_L2 z
  have hin := WithLp.prod_norm_sq_eq_of_L2 z.fst
  have hsq : ‖graphAmbientToAmbient3 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hamb, hout, hin]
    simp [graphAmbientToAmbient3, Fin.sum_univ_succ]
    ring
  nlinarith [norm_nonneg (graphAmbientToAmbient3 z), norm_nonneg z]

/-- The literal positive graph-cylinder map is a topological embedding in the actual ambient
three-space. -/
theorem isEmbedding_exteriorGraphCylinderAmbient3_positive
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) :
    Topology.IsEmbedding (fun p : positiveExteriorCylinderDomain R ↦
      exteriorGraphCylinderAmbient3 hR f p.1) := by
  let fext : exteriorBase R → ℝ := fun x ↦ f x.1
  have hcarrier : Topology.IsEmbedding (fun p : exteriorCylinderDomain R ↦
      ((exteriorGraphCylinderMap hR fext p : exteriorAmbientBase R) : GraphAmbient)) := by
    have hhomeo := (exteriorGraphCylinderHomeomorph hR
      (hf.comp continuous_subtype_val)).isEmbedding
    have heq : (fun p : exteriorCylinderDomain R ↦
        (exteriorGraphCylinderMap hR fext p : exteriorAmbientBase R)) =
        (Subtype.val ∘ exteriorGraphCylinderHomeomorph hR
          (hf.comp continuous_subtype_val)) := by
      funext p
      exact congrArg Subtype.val
        (exteriorGraphCylinderHomeomorph_apply hR
          (hf.comp continuous_subtype_val) p).symm
    have hrelative : Topology.IsEmbedding (fun p : exteriorCylinderDomain R ↦
        (exteriorGraphCylinderMap hR fext p : exteriorAmbientBase R)) := by
      rw [heq]
      exact Topology.IsEmbedding.subtypeVal.comp hhomeo
    have hraw := Topology.IsEmbedding.subtypeVal.comp hrelative
    change Topology.IsEmbedding (fun p : exteriorCylinderDomain R ↦
      ((exteriorGraphCylinderMap hR fext p : exteriorAmbientBase R) : GraphAmbient)) at hraw
    exact hraw
  have hpositive : Topology.IsEmbedding (fun p : positiveExteriorCylinderDomain R ↦
      ((exteriorGraphCylinderMap hR fext p.1 : exteriorAmbientBase R) : GraphAmbient)) :=
    hcarrier.comp Topology.IsEmbedding.subtypeVal
  have hambient := graphAmbientAmbient3Homeomorph.isEmbedding.comp hpositive
  simpa [graphAmbientAmbient3Homeomorph, exteriorGraphCylinderAmbient3,
    Function.comp_def, fext] using hambient

/-- The literal positive graph cylinder is homeomorphic to its actual `Ambient3` range. -/
def positiveExteriorGraphAmbient3Homeomorph
    {R : ℝ} (hR : 0 < R) {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) :
    positiveExteriorCylinderDomain R ≃ₜ
      Set.range (fun p : positiveExteriorCylinderDomain R ↦
        exteriorGraphCylinderAmbient3 hR f p.1) :=
  (isEmbedding_exteriorGraphCylinderAmbient3_positive hR hf).toHomeomorph

/-- Intrinsic radial function read directly from the two planar ambient coordinates of an
immersion.  For the literal graph chart this is exactly `exp t`. -/
def immersionPlanarRadius {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    (F : C2Immersion (M := M) I) : M → ℝ :=
  fun p ↦ Real.sqrt ((F.immersionCoordinate 0 p) ^ 2 + (F.immersionCoordinate 1 p) ^ 2)

section GeometricEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- One source-shaped identification of a surface end with the actual literal graph range.  The
single ambient equality says that the equivalence preserves the immersion. -/
structure ImmersedRegularGraphEndIdentification
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (F : C2Immersion (M := M) I) where
  endSet : Set M
  endSet_open : IsOpen endSet
  endToGraph : endSet ≃ₜ
    Set.range (fun p : positiveExteriorCylinderDomain R ↦
      exteriorGraphCylinderAmbient3 hR f p.1)
  immersion_preserving : ∀ q : endSet, F.toFun q.1 = (endToGraph q).1

/-- The end chart derived by composing the existing literal graph-range homeomorphism with the
single supplied immersed-end identification. -/
def ImmersedRegularGraphEndIdentification.chart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f) :
    positiveExteriorCylinderDomain R ≃ₜ G.endSet :=
  (positiveExteriorGraphAmbient3Homeomorph hR hf).trans
    G.endToGraph.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold I 2 M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The derived chart lands in the supplied open end. -/
@[simp]
theorem ImmersedRegularGraphEndIdentification.endToGraph_chart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (p : positiveExteriorCylinderDomain R) :
    G.endToGraph (G.chart I hf p) = positiveExteriorGraphAmbient3Homeomorph hR hf p := by
  simp [ImmersedRegularGraphEndIdentification.chart]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold I 2 M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Ambient immersion along the derived chart is exactly the literal graph parametrization. -/
theorem ImmersedRegularGraphEndIdentification.immersion_chart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (p : positiveExteriorCylinderDomain R) :
    F.toFun (G.chart I hf p : M) = exteriorGraphCylinderAmbient3 hR f p.1 := by
  rw [G.immersion_preserving, G.endToGraph_chart I hf]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold I 2 M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The planar radius of the immersed surface is exactly the literal graph radius on the derived
chart. -/
theorem ImmersedRegularGraphEndIdentification.immersionPlanarRadius_chart
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (p : positiveExteriorCylinderDomain R) :
    immersionPlanarRadius F (G.chart I hf p : M) = positiveExteriorRadius p := by
  unfold immersionPlanarRadius positiveExteriorRadius C2Immersion.immersionCoordinate
  change Real.sqrt
      ((ambientCoordinate 0 (F.toFun (G.chart I hf p : M))) ^ 2 +
        (ambientCoordinate 1 (F.toFun (G.chart I hf p : M))) ^ 2) =
    Real.exp (p.1.1 : ℝ)
  rw [G.immersion_chart I hf]
  rw [exteriorGraphCylinderAmbient3_coordinate_zero,
    exteriorGraphCylinderAmbient3_coordinate_one]
  let x : WithLp 2 (ℝ × ℝ) := exteriorBaseCylinderMap hR p.1
  calc
    Real.sqrt ((WithLp.ofLp x).1 ^ 2 + (WithLp.ofLp x).2 ^ 2) = ‖x‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, Real.norm_eq_abs, sq_abs]
    _ = Real.exp (p.1.1 : ℝ) := norm_exteriorBaseCylinderMap hR p.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold I 2 M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Every actual ambient coordinate pulls back to the literal coordinate-value field. -/
theorem ImmersedRegularGraphEndIdentification.coordinateValue_pullback
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F) (hf : Continuous f)
    (i : Fin 3) (p : positiveExteriorCylinderDomain R) :
    ((F.immersionCoordinate i (G.chart I hf p : M) : ℝ) : ℂ) =
      exteriorCoordinateValue hR f i p := by
  change ((ambientCoordinate i (F.toFun (G.chart I hf p : M)) : ℝ) : ℂ) = _
  rw [G.immersion_chart I hf]
  rfl

/-- The two genuine first-order identifications needed to compare the repository's intrinsic
coordinate differential norm with the explicit graph tangential projection.  They are stated at
the geometric level rather than as the final complex-valued pullback equality.  The first clause
is the norm dictionary between the installed tangent norm and the pullback metric; the second is
the equality of the actual and explicit orthogonal tangent projections. -/
structure CoordinateFirstDerivativeCompatibility
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    (G : ImmersedRegularGraphEndIdentification I hR f F)
    (hf : Continuous f) (i : Fin 3) : Prop where
  dual_norm_eq : ∀ p : positiveExteriorCylinderDomain R,
    Pointwise.dfNorm I (F.immersionCoordinate i) (G.chart I hf p : M) =
      pullbackMetricNorm F (G.chart I hf p : M)
        (coordinateGradient F (G.chart I hf p : M) i)
  tangent_projection_eq : ∀ p : positiveExteriorCylinderDomain R,
    tangentComponent F (G.chart I hf p : M) (ambientStandardVector i) =
      graphAmbientToAmbient3 (exteriorCoordinateTangentialVector hR f i p)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsManifold I 2 M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The two first-order geometric identifications imply the exact gradient field required by
`LiteralGraphEndTransport`; the isometry of the explicit ambient reading is proved above. -/
theorem CoordinateFirstDerivativeCompatibility.gradient_pullback
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I}
    {G : ImmersedRegularGraphEndIdentification I hR f F}
    {hf : Continuous f} {i : Fin 3}
    (D : CoordinateFirstDerivativeCompatibility I G hf i)
    (p : positiveExteriorCylinderDomain R) :
    ((Pointwise.dfNorm I (F.immersionCoordinate i) (G.chart I hf p : M) : ℝ) : ℂ) =
      exteriorCoordinateGradientNorm hR f i p := by
  rw [D.dual_norm_eq]
  unfold pullbackMetricNorm exteriorCoordinateGradientNorm
  rw [ambientDifferential_coordinateGradient, D.tangent_projection_eq,
    norm_graphAmbientToAmbient3]

/-- Constructor for the exact transport used by the StrongW22 assembly.  The topological end,
measurability, chart, radius, and coordinate value are all derived from the single immersed-end
identification.  Only the intrinsic area theorem and the two genuine derivative-geometry bridges
remain arguments. -/
def ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport
    {R : ℝ} {hR : 0 < R} {f : WithLp 2 (ℝ × ℝ) → ℝ}
    {F : C2Immersion (M := M) I} (hf : ContDiff ℝ 2 f)
    (G : ImmersedRegularGraphEndIdentification I hR f F)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (i : Fin 3)
    (harea :
      (riemannianMeasure (M := M) I μ b).restrict G.endSet =
        Measure.map (fun p : positiveExteriorCylinderDomain R ↦ (G.chart I hf.continuous p : M))
          (positiveLiteralGraphGeometricAreaMeasure hR f))
    (hfirst : CoordinateFirstDerivativeCompatibility I G hf.continuous i)
    (hhessian : ∀ p : positiveExteriorCylinderDomain R,
      ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i)
          (G.chart I hf.continuous p : M) : ℝ) : ℂ) =
        exteriorCoordinateHessianNorm hR f hf i p) :
    LiteralGraphEndTransport I μ b hR f (immersionPlanarRadius F)
      (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i) where
  endSet := G.endSet
  endSet_measurable := G.endSet_open.measurableSet
  chart := G.chart I hf.continuous
  rho_chart := G.immersionPlanarRadius_chart I hf.continuous
  riemannianMeasure_restrict := harea
  value_pullback := G.coordinateValue_pullback I hf.continuous i
  gradient_pullback := hfirst.gradient_pullback I
  hessian_pullback := hhessian

end GeometricEnd

end SteklovLean.RegularEndGraphTransportConstructor

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.norm_graphAmbientToAmbient3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.norm_graphAmbientToAmbient3

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.isEmbedding_exteriorGraphCylinderAmbient3_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.isEmbedding_exteriorGraphCylinderAmbient3_positive

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.immersion_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.immersion_chart

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.immersionPlanarRadius_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.immersionPlanarRadius_chart

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.coordinateValue_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.coordinateValue_pullback

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.CoordinateFirstDerivativeCompatibility.gradient_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.CoordinateFirstDerivativeCompatibility.gradient_pullback

/-- info: 'SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphTransportConstructor.ImmersedRegularGraphEndIdentification.toLiteralGraphEndTransport

end AxiomCheck
