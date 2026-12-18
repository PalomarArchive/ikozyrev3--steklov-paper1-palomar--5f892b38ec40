module

public import SteklovLean.ImmersionFrameWeightedGeometry

@[expose] public section

/-!
# Linear closure of C² derivative slots for arbitrary restricted measures

The induced differential and Hilbert--Schmidt Hessian norms are subadditive
and absolutely homogeneous. Their continuity on C² functions gives the
measurability needed to transport local L² membership through finite affine
combinations. No Sobolev completion or derivative witness is introduced.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold

namespace SteklovLean.InducedDerivativeSlotsLinear

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionFrameWeightedGeometry SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)

/-- C² regularity and the two actual derivative L² slots. The measures may
be the different weighted measures restricted to a single geometric end. -/
structure C2DerivativeSlots (ν₁ ν₂ : Measure M) (f : M → ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, ℝ) 2 f
  d1 : MemLp (inducedDifferentialNorm F f) 2 ν₁
  d2 : MemLp (inducedHessianNorm F hE f) 2 ν₂

/-- Constants have zero derivatives, with no finiteness requirement on
either of the derivative measures. -/
theorem C2DerivativeSlots.const (ν₁ ν₂ : Measure M) (c : ℝ) :
    C2DerivativeSlots F hE ν₁ ν₂ (fun _ ↦ c) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  refine ⟨contMDiff_const, ?_, ?_⟩
  · change MemLp (Pointwise.dfNorm I (fun _ : M ↦ c)) 2 ν₁
    rw [Pointwise.dfNorm_const]
    exact MemLp.zero'
  · have hgrad : ContGrad.grad I (fun _ : M ↦ c) = 0 := by
      funext p
      exact ContGrad.grad_const I c p
    have heq : inducedHessianNorm F hE (fun _ : M ↦ c) = 0 := by
      funext p
      change Real.sqrt (∑ j : Fin 2, ‖inducedLeviConnection F
        (ContGrad.grad I (fun _ : M ↦ c)) p (pointwiseOrthonormalBasisFin2 I hE p j)‖ ^ 2) = 0
      rw [hgrad, (inducedLeviConnection F).zero]
      simp
    rw [heq]
    exact MemLp.zero'

/-- Addition preserves the two slots by pointwise norm domination. -/
theorem C2DerivativeSlots.add {ν₁ ν₂ : Measure M} {f k : M → ℝ}
    (hf : C2DerivativeSlots F hE ν₁ ν₂ f) (hk : C2DerivativeSlots F hE ν₁ ν₂ k) :
    C2DerivativeSlots F hE ν₁ ν₂ (f + k) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have hs := hf.smooth.add hk.smooth
  refine ⟨hs, ?_, ?_⟩
  · have hc := ContGrad.continuous_dfNorm_of_contMDiff I
      (show ContMDiff I 𝓘(ℝ, ℝ) 1 (f + k) from hs.of_le (by norm_num))
    apply (hf.d1.add hk.d1).mono' hc.aestronglyMeasurable
    filter_upwards [] with p
    change ‖Pointwise.dfNorm I (f + k) p‖ ≤ Pointwise.dfNorm I f p + Pointwise.dfNorm I k p
    rw [Real.norm_of_nonneg (Pointwise.dfNorm_nonneg I _ p)]
    exact Pointwise.dfNorm_add_le I (hf.smooth.mdifferentiableAt (by norm_num))
      (hk.smooth.mdifferentiableAt (by norm_num))
  · have hc := hessianHilbertSchmidtNorm_continuous I hE (inducedLeviConnection F)
      (inducedLeviConnection_contMDiff_zero F) (ContGrad.contMDiff_grad_of_contMDiff_two I hs)
    apply (hf.d2.add hk.d2).mono' hc.aestronglyMeasurable
    filter_upwards [] with p
    change ‖hessianHilbertSchmidtNorm I hE (inducedLeviConnection F) (f + k) p‖ ≤
      hessianHilbertSchmidtNorm I hE (inducedLeviConnection F) f p +
        hessianHilbertSchmidtNorm I hE (inducedLeviConnection F) k p
    rw [Real.norm_of_nonneg (show 0 ≤ hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (f + k) p from Real.sqrt_nonneg _)]
    exact hessianHilbertSchmidtNorm_add_le I hE (inducedLeviConnection F)
      (ContGrad.hasDiffGrad_of_contMDiff_two I hf.smooth)
      (ContGrad.hasDiffGrad_of_contMDiff_two I hk.smooth) p

/-- Scalar multiplication preserves the two slots by absolute homogeneity. -/
theorem C2DerivativeSlots.smul {ν₁ ν₂ : Measure M} {f : M → ℝ}
    (hf : C2DerivativeSlots F hE ν₁ ν₂ f) (c : ℝ) :
    C2DerivativeSlots F hE ν₁ ν₂ (c • f) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  refine ⟨contMDiff_const.mul hf.smooth, ?_, ?_⟩
  · have heq : inducedDifferentialNorm F (c • f) = |c| • inducedDifferentialNorm F f := by
      funext p
      exact MS.dfNorm_smul I c (hf.smooth.mdifferentiableAt (by norm_num))
    rw [heq]
    exact hf.d1.const_smul |c|
  · have heq : inducedHessianNorm F hE (c • f) = |c| • inducedHessianNorm F hE f := by
      funext p
      exact hessianHilbertSchmidtNorm_smul I hE (inducedLeviConnection F) c
        (ContGrad.hasDiffGrad_of_contMDiff_two I hf.smooth) p
    rw [heq]
    exact hf.d2.const_smul |c|

/-- Finite sums use the same two measures throughout. -/
theorem C2DerivativeSlots.sum {ν₁ ν₂ : Measure M} {κ : Type*}
    (s : Finset κ) (f : κ → M → ℝ) (hf : ∀ j, C2DerivativeSlots F hE ν₁ ν₂ (f j)) :
    C2DerivativeSlots F hE ν₁ ν₂ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change C2DerivativeSlots F hE ν₁ ν₂ (fun _ ↦ 0)
    exact C2DerivativeSlots.const F hE ν₁ ν₂ 0
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j).add F hE ih

end SteklovLean.InducedDerivativeSlotsLinear

/-- info: 'SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots

/-- info: 'SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.const

/-- info: 'SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.add

/-- info: 'SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.smul

/-- info: 'SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedDerivativeSlotsLinear.C2DerivativeSlots.sum
