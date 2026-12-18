module

public import SteklovLean.ImmersionFrameGeometry
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
# The same weighted measures and derivative norms in every ambient frame

These wrappers install the actual induced metric. Equality of the bundled
metrics and Levi--Civita uniqueness identify the measures and scalar densities
used by weighted coordinate integrability, including on restricted end sets.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionFrameWeightedGeometry

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionEuclideanFrame ImmersionFrameGeometry SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual induced volume with the paper's scalar weight density. -/
def inducedWeightedMeasure (F : C2Immersion (M := M) I)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (s : ℝ) : Measure M :=
  (inducedVolume F μ b).withDensity (Pointwise.wt rho s)

omit [T2Space M] in
theorem inducedWeightedMeasure_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (s : ℝ) :
    inducedWeightedMeasure (postcompose F e) μ b rho s =
      inducedWeightedMeasure F μ b rho s := by
  unfold inducedWeightedMeasure
  rw [inducedVolume_postcompose]

/-- The scalar differential norm in the induced metric. -/
def inducedDifferentialNorm (F : C2Immersion (M := M) I) (f : M → ℝ) : M → ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  Pointwise.dfNorm I f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
theorem inducedDifferentialNorm_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (f : M → ℝ) :
    inducedDifferentialNorm (postcompose F e) f = inducedDifferentialNorm F f := by
  unfold inducedDifferentialNorm
  rw [pullbackMetric_postcompose]

/-- The actual covariant Hilbert--Schmidt density in surface dimension. -/
def inducedHessianNorm (F : C2Immersion (M := M) I)
    (hE : Module.finrank ℝ E = 2) (f : M → ℝ) : M → ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  hessianHilbertSchmidtNorm I hE (inducedLeviConnection F) f

/-- Equality is proved for C² functions, where the constructed connections
agree on the genuine differentiable gradient. -/
theorem inducedHessianNorm_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (hE : Module.finrank ℝ E = 2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    inducedHessianNorm (postcompose F e) hE f = inducedHessianNorm F hE f := by
  unfold inducedHessianNorm
  rw [pullbackMetric_postcompose]
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  funext p
  have hgrad : MDiffAt (T% (ContGrad.grad I f)) p :=
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero
  simp only [hessianHilbertSchmidtNorm, CovariantHessian.hessianFrameNorm,
    CovariantHessian.hessianFrameSq, CovariantHessian.hessian]
  rw [inducedLeviConnection_postcompose_apply F e hgrad]

end SteklovLean.ImmersionFrameWeightedGeometry

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedWeightedMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedWeightedMeasure

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedWeightedMeasure_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedWeightedMeasure_postcompose

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedDifferentialNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedDifferentialNorm

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedDifferentialNorm_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedDifferentialNorm_postcompose

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedHessianNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedHessianNorm

/-- info: 'SteklovLean.ImmersionFrameWeightedGeometry.inducedHessianNorm_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFrameWeightedGeometry.inducedHessianNorm_postcompose
