module

public import SteklovLean.CompatibleWeakLaplacian
public import SteklovLean.InvariantWeakNormComparison
public import SteklovLean.Paper1InvariantLaplacianCarrier
public import SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# The geometric Laplacian fragment on the complete compatible weak carrier

The metric is explicitly induced by the same immersion that supplies the
Levi–Civita correction. The boundary-compatible full atlas is retained.
The scalar projection is faithful and the operator is the actual Hessian trace.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.Paper1CompatibleLaplacianCarrier

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian IntrinsicHessianTrace
open LeviCompatibleWeakW22 ImmersionCoordinates ImmersionPullbackMetric
open BoundaryInteriorAtlas CompatibleWeakLaplacian InvariantWeakNormComparison
open Paper1InvariantLaplacianCarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)

/-- The exact Paper1 lap projection type, on actual compatible weak functions
with the Riemannian metric and connection both induced by F. -/
def inducedLaplacianFields :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Paper1LaplacianFields
      (UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
      (W02 I μ b rho (δ + 2)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact ⟨completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I)⟩

/-- The scalar realization of the same geometric completed weak carrier. -/
def inducedScalarProjection :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      W02 I μ b rho δ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact completedValueToW02 I μ b C F rho δ hE

/-- Scalar L² classes faithfully realize the entire geometric completed carrier. -/
theorem inducedScalarProjection_injective
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Function.Injective (inducedScalarProjection I μ b F C rho δ hE) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact completedValueToW02_injective I μ b C F rho δ hE hrho hpos

/-- The geometric Laplacian agrees exactly with the compatible raw trace. -/
theorem inducedLaplacianFields_coe :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      (inducedLaplacianFields I μ b F C rho δ hE).lap
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) =
      compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE u := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  exact completedLaplacianToW02_coe I μ b F rho δ hE (C.fullAtlas I) u

/-- Its representative is the covariant Hessian trace in the actual induced
metric, with the correct weighted target shift δ ↦ δ + 2. -/
theorem inducedLaplacianFields_coe_ae :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
        (inducedLaplacianFields I μ b F C rho δ hE).lap
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))) : M → ℝ)
        =ᵐ[MS.mu0 I μ b rho (δ + 2)]
          weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  exact completedLaplacianToW02_coe_ae I μ b F rho δ hE (C.fullAtlas I) u

/-- The completed geometric operator has the surface trace bound in the
auxiliary graph norm. -/
theorem inducedLaplacianFields_norm_le
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      ‖(inducedLaplacianFields I μ b F C rho δ hE).lap x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro x
  exact norm_completedLaplacianToW02_le I μ b F rho δ hE hrho hpos (C.fullAtlas I) x

/-- The same operator is bounded by the paper's quadratic weighted norm,
not merely by the auxiliary sum norm used to construct the carrier. -/
theorem inducedLaplacianFields_coe_bound_quadratic :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      ‖(inducedLaplacianFields I μ b F C rho δ hE).lap
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))‖ ≤
          Real.sqrt 6 * quadraticWeakNorm I μ b u.1 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u
  rw [inducedLaplacianFields_coe]
  calc
    ‖compatibleTraceToW02 I b F (C.fullAtlas I) μ rho δ hE u‖ ≤ Real.sqrt 2 * ‖u.1‖ :=
      norm_compatibleTraceToW02_le I b F (C.fullAtlas I) μ rho δ hE u
    _ ≤ Real.sqrt 2 * (Real.sqrt 3 * quadraticWeakNorm I μ b u.1) :=
      mul_le_mul_of_nonneg_left (norm_le_sqrt_three_mul_quadraticWeakNorm I μ b u.1)
        (Real.sqrt_nonneg _)
    _ = Real.sqrt 6 * quadraticWeakNorm I μ b u.1 := by
      rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- The Laplacian is single-valued on scalar weighted L² classes throughout
the geometric completed space. -/
theorem inducedLaplacianFields_eq_of_scalar_eq
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x y : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      inducedScalarProjection I μ b F C rho δ hE x = inducedScalarProjection I μ b F C rho δ hE y →
      (inducedLaplacianFields I μ b F C rho δ hE).lap x =
        (inducedLaplacianFields I μ b F C rho δ hE).lap y := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro x y hxy
  exact completedLaplacianToW02_eq_of_value_eq I μ b C F rho δ hE hrho hpos x y hxy

/-- The trace has the positive geometer sign in every induced orthonormal
basis. The same F determines the connection and this orthonormality. -/
theorem inducedLaplacian_geometer_sign :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (p : M)
      (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)),
      weakIntrinsicHessianTrace I (C.fullAtlas I) (InvariantWeakW22T.raw I μ b u.1) p =
        ∑ i, (InvariantWeakW22T.raw I μ b u.1).hessian p (e i) (e i) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro u p e
  exact weakIntrinsicHessianTrace_eq_sum_diagonal I (C.fullAtlas I)
    (InvariantWeakW22T.raw I μ b u.1) p e

end SteklovLean.Paper1CompatibleLaplacianCarrier

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedScalarProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedScalarProjection

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedScalarProjection_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedScalarProjection_injective

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe_ae

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_norm_le

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe_bound_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_coe_bound_quadratic

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_eq_of_scalar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacianFields_eq_of_scalar_eq

/-- info: 'SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacian_geometer_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CompatibleLaplacianCarrier.inducedLaplacian_geometer_sign
