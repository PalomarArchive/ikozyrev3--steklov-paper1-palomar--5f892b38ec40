module

public import SteklovLean.ImmersionChartConormal
public import SteklovLean.ChartDerivComp

@[expose] public section

/-! # Scalar differentiation in the original chart axes
These operations use the actual manifold differential, also at boundary
points. Their product rules retain the usual differentiability hypotheses.
-/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ChartDirectionalDerivative
open ImmersionChartConormal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The actual manifold scalar differential evaluated on a fixed chart axis. -/
def D (i : Fin 2) (f : M → ℝ) (p : M) : ℝ := mvfderiv I f p (axis b c i p)

/-- These manifold derivatives are the genuine partial derivatives in the fixed chart,
including at its boundary, where the derivative is taken within the model range. -/
theorem eq_fderivWithin {f : M → ℝ} {p : M} (hp : p ∈ (chartAt H c).source)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (i : Fin 2) :
    D I b c i f p =
      fderivWithin ℝ (f ∘ (extChartAt I c).symm) (range I) (extChartAt I c p) (b i) := by
  rw [ChartDerivComp.fderivWithin_comp_chart_apply I hp hf,
    chartFrame_eq_symmL I hp]
  rfl

theorem congr {f g : M → ℝ} {p : M} (h : f =ᶠ[𝓝 p] g) (i : Fin 2) :
    D I b c i f p = D I b c i g p := by
  unfold D mvfderiv
  rw [h.mfderiv_eq, h.self_of_nhds]
  rfl

theorem mul {f g : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g p) (i : Fin 2) :
    D I b c i (fun q ↦ f q * g q) p = f p * D I b c i g p + g p * D I b c i f p := by
  change (mvfderiv I (f * g) p) (axis b c i p) = _
  rw [mvfderiv_mul hf hg]
  rfl

theorem sub {f g : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g p) (i : Fin 2) :
    D I b c i (fun q ↦ f q - g q) p = D I b c i f p - D I b c i g p := by
  change (mvfderiv I (f - g) p) (axis b c i p) = _
  rw [mvfderiv_sub hf hg]
  rfl

theorem neg (f : M → ℝ) (p : M) (i : Fin 2) :
    D I b c i (fun q ↦ -f q) p = -D I b c i f p := by
  change (mvfderiv I (-f) p) (axis b c i p) = _
  rw [mvfderiv_neg]
  rfl

theorem const (a : ℝ) (p : M) (i : Fin 2) : D I b c i (fun _ ↦ a) p = 0 := by
  simp [D, mvfderiv, mfderiv_const]

end SteklovLean.ChartDirectionalDerivative

/-- info: 'SteklovLean.ChartDirectionalDerivative.D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.D

/-- info: 'SteklovLean.ChartDirectionalDerivative.eq_fderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.eq_fderivWithin

/-- info: 'SteklovLean.ChartDirectionalDerivative.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.congr

/-- info: 'SteklovLean.ChartDirectionalDerivative.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.mul

/-- info: 'SteklovLean.ChartDirectionalDerivative.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.sub

/-- info: 'SteklovLean.ChartDirectionalDerivative.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.neg

/-- info: 'SteklovLean.ChartDirectionalDerivative.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartDirectionalDerivative.const
