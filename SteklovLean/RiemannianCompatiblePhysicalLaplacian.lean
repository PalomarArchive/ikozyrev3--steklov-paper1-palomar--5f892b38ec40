module

public import SteklovLean.RiemannianCompatibleWeakW22

@[expose] public section

/-! # The unweighted physical Laplacian of intrinsic W22 fields

At unit weight and exponent zero, the completed trace-Hessian map takes
values in the genuine physical `L²` space of the Riemannian area measure.
This file records that identification as a continuous linear map.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCompatiblePhysicalLaplacian

open GenuineWeakW22 InvariantWeakW22

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)
  (hE : Module.finrank ℝ E = 2)
  (A : WeakW22Atlas (M := M) I)

/-- Every weighted zeroth-order measure with unit weight is the physical
Riemannian area measure, independently of the exponent. -/
theorem unit_measure (s : ℝ) :
    MS.mu0 I mu b (fun _ : M ↦ 1) s =
      Pointwise.riemannianMeasure (M := M) I mu b := by
  change (Pointwise.riemannianMeasure (M := M) I mu b).withDensity
      (Pointwise.wt (fun _ : M ↦ 1) (2 * s)) = _
  rw [Pointwise.wt_one]
  exact withDensity_one

/-- The completed intrinsic Laplacian, with its codomain rewritten as the
actual unweighted Riemannian `L²` space. -/
def physicalLaplacian :
    UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          I mu b (fun _ : M ↦ 1) 0 hE A) →L[ℝ]
      Lp ℝ 2 (Pointwise.riemannianMeasure (M := M) I mu b) := by
  let L := RiemannianCompatibleWeakW22.laplacian
    I mu b (fun _ : M ↦ 1) 0 hE A
  change UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        I mu b (fun _ : M ↦ 1) 0 hE A) →L[ℝ]
    Lp ℝ 2 (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) at L
  rw [unit_measure I mu b (0 + 2)] at L
  exact L

end SteklovLean.RiemannianCompatiblePhysicalLaplacian

/-- info: 'SteklovLean.RiemannianCompatiblePhysicalLaplacian.unit_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatiblePhysicalLaplacian.unit_measure

/-- info: 'SteklovLean.RiemannianCompatiblePhysicalLaplacian.physicalLaplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatiblePhysicalLaplacian.physicalLaplacian
