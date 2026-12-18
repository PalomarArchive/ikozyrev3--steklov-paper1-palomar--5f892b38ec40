module

public import SteklovLean.ImmersionEuclideanFrame
public import SteklovLean.ImmersionCoordinateHessian
public import SteklovLean.InducedLeviChristoffelTransition
public import SteklovLean.SobolevObstruction

@[expose] public section

/-!
# Intrinsic geometry is independent of the ambient Euclidean frame

The bundled induced metrics are equal. Consequently the chosen Riemannian
volume and metric gradient agree exactly. Levi--Civita uniqueness gives
equality on differentiable tangent sections, hence equality of the actual
chart Christoffel coefficients and the C² scalar covariant Hessians.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionFrameGeometry

open ImmersionCoordinates ImmersionPullbackMetric ImmersionEuclideanFrame
open ImmersionLeviCivita InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

public def metricVolume
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) : Measure M :=
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  riemannianMeasure I μ b

/-- The existing Riemannian volume with the actual induced metric installed. -/
def inducedVolume (F : C2Immersion (M := M) I)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) : Measure M :=
  metricVolume (pullbackContMDiffRiemannianMetric F) μ b

omit [T2Space M] in
theorem inducedVolume_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    inducedVolume (postcompose F e) μ b = inducedVolume F μ b := by
  exact congrArg (fun g ↦ metricVolume g μ b) (pullbackMetric_postcompose F e)

/-- The metric gradient with the actual induced metric installed. -/
def inducedGradient (F : C2Immersion (M := M) I) (f : M → ℝ) (p : M) :
    TangentSpace I p :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  ContGrad.grad I f p

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
theorem inducedGradient_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (f : M → ℝ) (p : M) :
    inducedGradient (postcompose F e) f p = inducedGradient F f p := by
  unfold inducedGradient
  rw [pullbackMetric_postcompose]

/-- Uniqueness compares the two genuinely constructed connections on every
differentiable tangent section; no equality on arbitrary junk sections is asserted. -/
theorem inducedLeviConnection_postcompose_apply (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) {p : M} {σ : ∀ q : M, TangentSpace I q}
    (hσ : MDiffAt (T% σ) p) :
    inducedLeviConnection (postcompose F e) σ p = inducedLeviConnection F σ p := by
  apply inducedLeviConnection_agree_at (postcompose F e) (inducedLeviConnection F)
    _ (inducedLeviConnection_torsion_eq_zero F) hσ
  rw [pullbackMetric_postcompose]
  exact inducedLeviConnection_metric F

/-- The actual chart Christoffel coefficients agree in every source chart. -/
theorem inducedLeviChristoffel_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (x p : M) (hp : p ∈ (chartAt H x).source) :
    inducedLeviChristoffel (postcompose F e) x p = inducedLeviChristoffel F x p := by
  unfold inducedLeviChristoffel
  rw [pullbackMetric_postcompose]
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change chartChristoffel (inducedLeviConnection (postcompose F e)) x p =
    chartChristoffel (inducedLeviConnection F) x p
  ext v w
  rw [chartChristoffel_apply_eq_connection _ x p v w hp,
    chartChristoffel_apply_eq_connection _ x p v w hp,
    inducedLeviConnection_postcompose_apply F e
      (chartConstantField_mdifferentiableAt x p w hp)]

/-- Scalar evaluation of the genuine Levi--Civita covariant Hessian. -/
def inducedHessianValue (F : C2Immersion (M := M) I) (f : M → ℝ) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  inner ℝ (CovariantHessian.hessian I (inducedLeviConnection F) f p v) w

/-- For every C² scalar function, the actual covariant Hessian is unchanged
by changing the ambient frame used to construct the induced geometry. -/
theorem inducedHessianValue_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) (v w : TangentSpace I p) :
    inducedHessianValue (postcompose F e) f p v w = inducedHessianValue F f p v w := by
  unfold inducedHessianValue
  rw [pullbackMetric_postcompose]
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hgrad : MDiffAt (T% (ContGrad.grad I f)) p :=
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero
  dsimp only [CovariantHessian.hessian]
  rw [inducedLeviConnection_postcompose_apply F e hgrad]

theorem inducedHessianValue_const (F : C2Immersion (M := M) I) (c : ℝ)
    (p : M) (v w : TangentSpace I p) :
    inducedHessianValue F (fun _ ↦ c) p v w = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hgrad : ContGrad.grad I (fun _ : M ↦ c) = 0 := by
    funext q
    exact ContGrad.grad_const I c q
  change inner ℝ (inducedLeviConnection F (ContGrad.grad I (fun _ ↦ c)) p v) w = 0
  rw [hgrad]
  simp

theorem inducedHessianValue_add (F : C2Immersion (M := M) I) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h)
    (p : M) (v w : TangentSpace I p) :
    inducedHessianValue F (f + h) p v w =
      inducedHessianValue F f p v w + inducedHessianValue F h p v w := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  unfold inducedHessianValue
  dsimp only
  rw [CovariantHessian.hessian_add I _ (hf.mdifferentiable (by norm_num))
    (hh.mdifferentiable (by norm_num))
    (fun q ↦ (ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero)
    (fun q ↦ (ContGrad.contMDiff_grad_of_contMDiff_two I hh).mdifferentiableAt one_ne_zero)]
  simp only [add_apply]
  exact inner_add_left _ _ _

theorem inducedHessianValue_smul (F : C2Immersion (M := M) I) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) (v w : TangentSpace I p) :
    inducedHessianValue F (c • f) p v w = c * inducedHessianValue F f p v w := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  unfold inducedHessianValue
  dsimp only
  rw [CovariantHessian.hessian_smul I _ c (hf.mdifferentiable (by norm_num))
    (fun q ↦ (ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero)]
  simp only [smul_apply]
  exact real_inner_smul_left _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsManifold I ∞ M] in
private theorem finite_sum_contMDiff {κ : Type*} (s : Finset κ) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) 2 (f j)) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (fun _ : M ↦ (0 : ℝ))
    exact contMDiff_const
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j).add ih

theorem inducedHessianValue_sum (F : C2Immersion (M := M) I)
    {κ : Type*} (s : Finset κ) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) 2 (f j)) (p : M) (v w : TangentSpace I p) :
    inducedHessianValue F (∑ j ∈ s, f j) p v w =
      ∑ j ∈ s, inducedHessianValue F (f j) p v w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change inducedHessianValue F (fun _ : M ↦ (0 : ℝ)) p v w = 0
    exact inducedHessianValue_const F 0 p v w
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      inducedHessianValue_add F (hf j) (finite_sum_contMDiff s f hf), ih]

/-- Original coordinate Hessians are the same explicit linear combinations
of the framed-coordinate Hessians, now evaluated in the framed geometry.
The affine translation has zero Hessian by proof. -/
theorem coordinateHessian_from_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (i : Fin 3) (p : M) (v w : TangentSpace I p) :
    inducedHessianValue F (F.immersionCoordinate i) p v w =
      ∑ j : Fin 3, frameCoefficient e.symm i j *
        inducedHessianValue (postcompose F e) ((postcompose F e).immersionCoordinate j) p v w := by
  let f : Fin 3 → M → ℝ := fun j ↦
    frameCoefficient e.symm i j • (postcompose F e).immersionCoordinate j
  have hf (j : Fin 3) : ContMDiff I 𝓘(ℝ, ℝ) 2 (f j) := by
    change ContMDiff I 𝓘(ℝ, ℝ) 2
      (fun q ↦ frameCoefficient e.symm i j * (postcompose F e).immersionCoordinate j q)
    exact (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) 2
      (fun _ : M ↦ frameCoefficient e.symm i j)).mul
      ((postcompose F e).immersionCoordinate_contMDiff_two j)
  have heq : F.immersionCoordinate i = (∑ j : Fin 3, f j) +
      (fun _ ↦ ambientCoordinate i (e.symm (0 : Ambient3))) := by
    funext q
    simpa [f, Finset.sum_apply] using immersionCoordinate_from_postcompose F e i q
  rw [heq, inducedHessianValue_add F (finite_sum_contMDiff Finset.univ f hf) contMDiff_const,
    inducedHessianValue_const, add_zero, inducedHessianValue_sum F Finset.univ f hf]
  apply Finset.sum_congr rfl
  intro j _
  rw [show f j = frameCoefficient e.symm i j • (postcompose F e).immersionCoordinate j from rfl,
    inducedHessianValue_smul F _ ((postcompose F e).immersionCoordinate_contMDiff_two j),
    inducedHessianValue_postcompose F e ((postcompose F e).immersionCoordinate_contMDiff_two j)]

end SteklovLean.ImmersionFrameGeometry

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedVolume

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedVolume_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedVolume_postcompose

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedGradient

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedGradient_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedGradient_postcompose

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedLeviConnection_postcompose_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedLeviConnection_postcompose_apply

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedLeviChristoffel_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedLeviChristoffel_postcompose

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue_postcompose

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue_const

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue_add

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue_smul

/-- info: 'SteklovLean.ImmersionFrameGeometry.inducedHessianValue_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.inducedHessianValue_sum

/-- info: 'SteklovLean.ImmersionFrameGeometry.coordinateHessian_from_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameGeometry.coordinateHessian_from_postcompose
