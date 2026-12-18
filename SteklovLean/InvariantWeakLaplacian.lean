module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InvariantWeakW22
public import SteklovLean.ChoiceFreeWeakHessianTrace

@[expose] public section

/-!
# Choice-free weak trace-Hessian Laplacian

The invariant weak `W^{2,2}` carrier already contains a measurable intrinsic Hessian and its
weighted Hilbert--Schmidt `L²` slot.  This file contracts that tensor without choosing a
measurable orthonormal frame, places the trace in the exactly shifted `W^{0,2}_{δ+2}` target,
and extends the resulting bounded map to the separated completion.

No smooth-core density, identification with a different manuscript carrier, coordinate
kernel statement, or Paper 1 `xco` premise is used here.
-/

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace SteklovLean.InvariantWeakLaplacian

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open SteklovLean.ChoiceFreeWeakHessianTrace
open SteklovLean.GenuineWeakW22
open SteklovLean.InvariantWeakW22
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Intrinsic trace is additive pointwise. -/
theorem weakIntrinsicHessianTrace_add (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) :
    weakIntrinsicHessianTrace I A (u + v) =
      weakIntrinsicHessianTrace I A u + weakIntrinsicHessianTrace I A v := by
  funext p
  change weakIntrinsicHessianTrace I A (u + v) p =
    weakIntrinsicHessianTrace I A u p + weakIntrinsicHessianTrace I A v p
  let q := pointwiseOrthonormalBasisFin2 I hE p
  rw [weakIntrinsicHessianTrace_eq_sum_diagonal I A (u + v) p q,
    weakIntrinsicHessianTrace_eq_sum_diagonal I A u p q,
    weakIntrinsicHessianTrace_eq_sum_diagonal I A v p q]
  simp only [WeakW22Raw.hessian_add, Pi.add_apply, add_apply, Finset.sum_add_distrib]

/-- Intrinsic trace commutes with real scalar multiplication pointwise. -/
theorem weakIntrinsicHessianTrace_smul (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (c : ℝ) (u : WeakW22Raw I A) :
    weakIntrinsicHessianTrace I A (c • u) =
      c • weakIntrinsicHessianTrace I A u := by
  funext p
  change weakIntrinsicHessianTrace I A (c • u) p =
    c * weakIntrinsicHessianTrace I A u p
  let q := pointwiseOrthonormalBasisFin2 I hE p
  rw [weakIntrinsicHessianTrace_eq_sum_diagonal I A (c • u) p q,
    weakIntrinsicHessianTrace_eq_sum_diagonal I A u p q]
  simp only [WeakW22Raw.hessian_smul, Pi.smul_apply, smul_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]

/-- The choice-free intrinsic trace is in the weighted second-order measure of every invariant
weak representative. -/
theorem invariantWeakTrace_memLp_two
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    MemLp (weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I μ b u)) 2
      (MS.mu2 I μ b rho δ) := by
  exact weakIntrinsicHessianTrace_memLp_two I b (MS.mu2 I μ b rho δ) hE A
    (InvariantWeakW22T.raw I μ b u)
    (InvariantWeakW22T.data I μ b u).hessian_coeff_measurable
    (InvariantWeakW22T.data I μ b u).hessian_chart_reading
    (InvariantWeakW22T.data I μ b u).hessian_mem

/-- Algebraic choice-free trace-Hessian map into the exact shifted weighted target. -/
noncomputable def invariantWeakTraceToW02
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ] W02 I μ b rho (δ + 2) where
  toFun u := by
    have ht := invariantWeakTrace_memLp_two I μ b rho δ hE A u
    rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht
    exact ht.toLp _
  map_add' := by
    intro u v
    let hu := invariantWeakTrace_memLp_two I μ b rho δ hE A u
    let hv := invariantWeakTrace_memLp_two I μ b rho δ hE A v
    let huv := invariantWeakTrace_memLp_two I μ b rho δ hE A (u + v)
    rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at hu hv huv
    change huv.toLp _ = hu.toLp _ + hv.toLp _
    calc
      huv.toLp _ = (hu.add hv).toLp _ := MemLp.toLp_congr huv (hu.add hv)
        (Filter.Eventually.of_forall fun p ↦ by
          exact congrFun (weakIntrinsicHessianTrace_add I hE A
            (InvariantWeakW22T.raw I μ b u) (InvariantWeakW22T.raw I μ b v)) p)
      _ = hu.toLp _ + hv.toLp _ := MemLp.toLp_add hu hv
  map_smul' := by
    intro c u
    let hu := invariantWeakTrace_memLp_two I μ b rho δ hE A u
    let hcu := invariantWeakTrace_memLp_two I μ b rho δ hE A (c • u)
    rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at hu hcu
    change hcu.toLp _ = c • hu.toLp _
    calc
      hcu.toLp _ = (hu.const_smul c).toLp _ := MemLp.toLp_congr hcu (hu.const_smul c)
        (Filter.Eventually.of_forall fun p ↦ by
          exact congrFun (weakIntrinsicHessianTrace_smul I hE A c
            (InvariantWeakW22T.raw I μ b u)) p)
      _ = c • hu.toLp _ := MemLp.toLp_const_smul c hu

/-- The raw trace map has operator bound `sqrt 2` for the invariant three-slot graph
seminorm.  Only the Hessian slot is used in the estimate. -/
theorem norm_invariantWeakTraceToW02_le_sqrt_two_mul
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖invariantWeakTraceToW02 I μ b rho δ hE A u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  let r := InvariantWeakW22T.raw I μ b u
  let tr := weakIntrinsicHessianTrace I A r
  let hn := invariantHessianNorm I hE r
  let ht := invariantWeakTrace_memLp_two I μ b rho δ hE A u
  let hh := (InvariantWeakW22T.data I μ b u).hessian_mem
  have hpoint : ∀ p, ‖tr p‖ ≤ ‖Real.sqrt 2 • hn p‖ := by
    intro p
    have h := abs_weakIntrinsicHessianTrace_le_sqrt_two_mul_intrinsicNorm I hE A r p
    have hn0 : 0 ≤ hn p := invariantHessianNorm_nonneg I hE r p
    change |tr p| ≤ Real.sqrt 2 * hn p at h
    calc
      ‖tr p‖ = |tr p| := Real.norm_eq_abs _
      _ ≤ Real.sqrt 2 * hn p := h
      _ = ‖Real.sqrt 2 • hn p‖ := by
        rw [norm_smul, Real.norm_of_nonneg hn0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hLp : eLpNorm tr 2 (MS.mu2 I μ b rho δ) ≤
      ‖Real.sqrt 2‖ₑ * eLpNorm hn 2 (MS.mu2 I μ b rho δ) := by
    calc
      eLpNorm tr 2 (MS.mu2 I μ b rho δ) ≤
          eLpNorm (Real.sqrt 2 • hn) 2 (MS.mu2 I μ b rho δ) :=
        eLpNorm_mono_ae ht.aestronglyMeasurable (Filter.Eventually.of_forall hpoint)
      _ = ‖Real.sqrt 2‖ₑ * eLpNorm hn 2 (MS.mu2 I μ b rho δ) :=
        eLpNorm_const_smul (Real.sqrt 2) hn 2 (MS.mu2 I μ b rho δ)
  have hprod_ne : ‖Real.sqrt 2‖ₑ *
      eLpNorm hn 2 (MS.mu2 I μ b rho δ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hh.eLpNorm_ne_top
  have htrace : ‖invariantWeakTraceToW02 I μ b rho δ hE A u‖ ≤
      Real.sqrt 2 * weakLpTerm hn (MS.mu2 I μ b rho δ) := by
    calc
      ‖invariantWeakTraceToW02 I μ b rho δ hE A u‖ =
          (eLpNorm tr 2 (MS.mu0 I μ b rho (δ + 2))).toReal := by
        change ‖(by
          have ht' := ht
          rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht'
          exact ht'.toLp tr)‖ = _
        exact Lp.norm_toLp tr (by
          have ht' := ht
          rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht'
          exact ht')
      _ = (eLpNorm tr 2 (MS.mu2 I μ b rho δ)).toReal := by
        rw [MS.mu2_eq_mu0_shift_two I μ b rho δ]
      _ ≤ (‖Real.sqrt 2‖ₑ *
          eLpNorm hn 2 (MS.mu2 I μ b rho δ)).toReal :=
        ENNReal.toReal_mono hprod_ne hLp
      _ = Real.sqrt 2 * weakLpTerm hn (MS.mu2 I μ b rho δ) := by
        rw [ENNReal.toReal_mul]
        have hsqrt : ‖Real.sqrt 2‖ₑ.toReal = Real.sqrt 2 := by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hsqrt]
        rfl
  rw [InvariantWeakW22.norm_invariantWeakW22T I μ b rho δ hE A]
  have hslot : weakLpTerm hn (MS.mu2 I μ b rho δ) ≤
      invariantWeakW22GraphNorm I μ b rho δ hE A u := by
    unfold invariantWeakW22GraphNorm
    dsimp only [r, hn]
    nlinarith [weakLpTerm_nonneg r.fn (MS.mu0 I μ b rho δ),
      weakLpTerm_nonneg (invariantGradientNorm I r) (MS.mu1 I μ b rho δ)]
  exact htrace.trans (mul_le_mul_of_nonneg_left hslot (Real.sqrt_nonneg _))

/-- The trace-Hessian map annihilates the exact seminorm kernel, so its continuous extension
really factors through the separated completion. -/
theorem invariantWeakTraceToW02_eq_zero_of_norm_eq_zero
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) (hu : ‖u‖ = 0) :
    invariantWeakTraceToW02 I μ b rho δ hE A u = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa only [hu, mul_zero] using
      norm_invariantWeakTraceToW02_le_sqrt_two_mul I μ b rho δ hE A u
  · exact norm_nonneg _

/-- Continuous choice-free trace-Hessian map on the invariant weak carrier. -/
noncomputable def invariantWeakTraceToW02CLM
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] W02 I μ b rho (δ + 2) :=
  (invariantWeakTraceToW02 I μ b rho δ hE A).mkContinuous (Real.sqrt 2)
    (norm_invariantWeakTraceToW02_le_sqrt_two_mul I μ b rho δ hE A)

/-- Canonical extension of the choice-free weak trace-Hessian to the separated completion. -/
noncomputable def invariantWeakLaplacianToW02
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ] W02 I μ b rho (δ + 2) :=
  (invariantWeakTraceToW02CLM I μ b rho δ hE A).fromCompletion

/-- On canonical representatives, the completed map is exactly the raw intrinsic trace map. -/
theorem invariantWeakLaplacianToW02_coe
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantWeakLaplacianToW02 I μ b rho δ hE A
        (u : InvariantWeakW22Completion I μ b rho δ hE A) =
      invariantWeakTraceToW02 I μ b rho δ hE A u :=
  ContinuousLinearMap.fromCompletion_apply_coe
    (invariantWeakTraceToW02CLM I μ b rho δ hE A) u

/-- The completed choice-free trace-Hessian retains the sharp surface-dimensional bound. -/
theorem norm_invariantWeakLaplacianToW02_le_sqrt_two_mul
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22Completion I μ b rho δ hE A) :
    ‖invariantWeakLaplacianToW02 I μ b rho δ hE A u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (invariantWeakLaplacianToW02 I μ b rho δ hE A).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih u =>
    simpa only [invariantWeakLaplacianToW02_coe, UniformSpace.Completion.norm_coe] using
      norm_invariantWeakTraceToW02_le_sqrt_two_mul I μ b rho δ hE A u

/-- Operator-norm form of the choice-free `sqrt 2` trace estimate. -/
theorem opNorm_invariantWeakLaplacianToW02_le_sqrt_two
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    ‖invariantWeakLaplacianToW02 I μ b rho δ hE A‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun u ↦ ?_)
  exact norm_invariantWeakLaplacianToW02_le_sqrt_two_mul I μ b rho δ hE A u

end SteklovLean.InvariantWeakLaplacian

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakLaplacian.invariantWeakTrace_memLp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLaplacian.invariantWeakTrace_memLp_two

/-- info: 'SteklovLean.InvariantWeakLaplacian.invariantWeakTraceToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLaplacian.invariantWeakTraceToW02

/-- info: 'SteklovLean.InvariantWeakLaplacian.invariantWeakTraceToW02_eq_zero_of_norm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLaplacian.invariantWeakTraceToW02_eq_zero_of_norm_eq_zero

/-- info: 'SteklovLean.InvariantWeakLaplacian.invariantWeakLaplacianToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLaplacian.invariantWeakLaplacianToW02

/-- info: 'SteklovLean.InvariantWeakLaplacian.opNorm_invariantWeakLaplacianToW02_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakLaplacian.opNorm_invariantWeakLaplacianToW02_le_sqrt_two

end AxiomCheck
