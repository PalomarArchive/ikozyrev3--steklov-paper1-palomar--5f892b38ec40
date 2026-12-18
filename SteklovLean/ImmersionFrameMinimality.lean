module

public import SteklovLean.ImmersionFrameGeometry
public import SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-! # Minimality in the independently chosen Euclidean frame of an end

The scalar Laplacian is the existing trace of the actual induced Levi-Civita
Hessian. Its equality after an affine Euclidean isometry follows from the
proved metric equality and uniqueness of the induced connection. The framed
coordinate Laplacians transform by the actual linear part of the isometry;
translation contributes zero. Original geometric minimality therefore implies
geometric minimality of the framed immersion, without a second assumption.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace BigOperators
namespace SteklovLean.ImmersionFrameMinimality
open ImmersionCoordinates ImmersionPullbackMetric ImmersionEuclideanFrame
open ImmersionFrameGeometry ImmersionLeviCivita ImmersionMinimalCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The existing scalar trace-Hessian with the original induced metric
installed explicitly; no alternative Laplacian is supplied. -/
def inducedLaplacian (F : C2Immersion (M := M) I) (f : M → ℝ) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  CovariantHessian.laplacian I (inducedLeviConnection F) f p

/-- Equality of the genuine scalar induced Laplacians after any affine
Euclidean change of ambient frame. -/
theorem inducedLaplacian_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) :
    inducedLaplacian (postcompose F e) f p = inducedLaplacian F f p := by
  unfold inducedLaplacian
  rw [pullbackMetric_postcompose]
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hgrad : MDiffAt (T% (ContGrad.grad I f)) p :=
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero
  dsimp only [CovariantHessian.laplacian, CovariantHessian.hessian]
  rw [inducedLeviConnection_postcompose_apply F e hgrad]

private theorem laplacian_const (F : C2Immersion (M := M) I) (c : ℝ) (p : M) :
    inducedLaplacian F (fun _ ↦ c) p = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hg : ContGrad.grad I (fun _ : M ↦ c) = 0 := by
    funext q
    exact ContGrad.grad_const I c q
  unfold inducedLaplacian CovariantHessian.laplacian CovariantHessian.hessian
  dsimp only
  rw [hg]
  simp

private theorem laplacian_add (F : C2Immersion (M := M) I) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (p : M) :
    inducedLaplacian F (f + h) p = inducedLaplacian F f p + inducedLaplacian F h p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_add I (inducedLeviConnection F)
    (ContGrad.hasDiffGrad_of_contMDiff_two I hf) (ContGrad.hasDiffGrad_of_contMDiff_two I hh) p

private theorem laplacian_smul (F : C2Immersion (M := M) I) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (p : M) :
    inducedLaplacian F (c • f) p = c * inducedLaplacian F f p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact CovariantHessian.laplacian_smul I (inducedLeviConnection F) c
    (ContGrad.hasDiffGrad_of_contMDiff_two I hf) p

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

private theorem laplacian_sum (F : C2Immersion (M := M) I)
    {κ : Type*} (s : Finset κ) (f : κ → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) 2 (f j)) (p : M) :
    inducedLaplacian F (∑ j ∈ s, f j) p = ∑ j ∈ s, inducedLaplacian F (f j) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact laplacian_const F 0 p
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      laplacian_add F (hf j) (finite_sum_contMDiff s f hf), ih]

/-- Framed coordinate Laplacians are the actual linear combinations of the
original ones. The affine translation has zero Laplacian by proof. -/
theorem coordinateLaplacian_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (i : Fin 3) (p : M) :
    inducedLaplacian (postcompose F e) ((postcompose F e).immersionCoordinate i) p =
      ∑ j : Fin 3, frameCoefficient e i j * inducedLaplacian F (F.immersionCoordinate j) p := by
  rw [inducedLaplacian_postcompose F e ((postcompose F e).immersionCoordinate_contMDiff_two i)]
  let f : Fin 3 → M → ℝ := fun j ↦ frameCoefficient e i j • F.immersionCoordinate j
  have hf (j : Fin 3) : ContMDiff I 𝓘(ℝ, ℝ) 2 (f j) :=
    contMDiff_const.mul (F.immersionCoordinate_contMDiff_two j)
  have heq : (postcompose F e).immersionCoordinate i =
      (∑ j : Fin 3, f j) + (fun _ ↦ ambientCoordinate i (e (0 : Ambient3))) := by
    funext q
    change ambientCoordinate i ((postcompose F e).toFun q) = _
    rw [postcompose_position, map_add, linear_frame_coordinate]
    rfl
  rw [heq, laplacian_add F (finite_sum_contMDiff Finset.univ f hf) contMDiff_const,
    laplacian_const, add_zero, laplacian_sum F Finset.univ f hf]
  apply Finset.sum_congr rfl
  intro j _
  exact laplacian_smul F _ (F.immersionCoordinate_contMDiff_two j) p

/-- Original geometric minimality is preserved in every independently
chosen affine Euclidean frame. Minimality of the framed immersion is an
output, with its own induced metric and actual mean-curvature definition. -/
theorem isMinimalImmersion_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) : IsMinimalImmersion (postcompose F e) hE := by
  intro p
  change pointwiseMeanCurvature (postcompose F e) hE p = 0
  have hzero (j : Fin 3) : inducedLaplacian F (F.immersionCoordinate j) p = 0 :=
    all_coordinateLaplacians_eq_zero_of_minimal F hE hminimal j p
  have hframed (i : Fin 3) :
      inducedLaplacian (postcompose F e) ((postcompose F e).immersionCoordinate i) p = 0 := by
    rw [coordinateLaplacian_postcompose]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  ext i
  have hmean : inducedLaplacian (postcompose F e) ((postcompose F e).immersionCoordinate i) p =
      2 * inner ℝ (MinimalCoordinateTrace.ambientStandardVector i)
        (pointwiseMeanCurvature (postcompose F e) hE p) :=
    coordinateLaplacian_eq_two_inner_pointwiseMeanCurvature (postcompose F e) hE i p
  rw [hframed i, ← MinimalCoordinateTrace.ambientCoordinate_eq_inner_standardVector] at hmean
  change (pointwiseMeanCurvature (postcompose F e) hE p) i = 0
  change 0 = 2 * (pointwiseMeanCurvature (postcompose F e) hE p) i at hmean
  linarith

end SteklovLean.ImmersionFrameMinimality

/-- info: 'SteklovLean.ImmersionFrameMinimality.inducedLaplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameMinimality.inducedLaplacian

/-- info: 'SteklovLean.ImmersionFrameMinimality.inducedLaplacian_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameMinimality.inducedLaplacian_postcompose

/-- info: 'SteklovLean.ImmersionFrameMinimality.coordinateLaplacian_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameMinimality.coordinateLaplacian_postcompose

/-- info: 'SteklovLean.ImmersionFrameMinimality.isMinimalImmersion_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameMinimality.isMinimalImmersion_postcompose
