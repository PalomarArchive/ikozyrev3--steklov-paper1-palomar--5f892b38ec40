module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.IntrinsicChartNorm

@[expose] public section

/-!
# Choice-free measurable trace of a weak Hessian

The intrinsic trace of a covariant Hessian is read on a genuine chart by contracting its
measurable coefficient matrix with the inverse Gram matrix.  This gives a scalar measurable
representative without choosing a measurable orthonormal frame.  The chart readings agree
almost everywhere with the basis-independent intrinsic trace, and the surface-dimensional
estimate `|tr H| ≤ sqrt 2 |H|_HS` transports weighted `L²` control of the invariant
Hilbert--Schmidt density to the trace.

This file does not construct a Laplacian or a Sobolev completion.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology RealInnerProductSpace BigOperators

noncomputable section

namespace SteklovLean.ChoiceFreeWeakHessianTrace

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open SteklovLean.GenuineWeakW22
open SteklovLean.IntrinsicChartNorm
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.SecondOrderPre
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.WeakCorrectedHessianGluing
open SteklovLean.RiemannianGradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (nu : Measure M)

/-- The chart formula `g⁻¹ⁱʲ Hᵢⱼ` for the trace of a weak Hessian. -/
def atlasHessianTrace (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) : ℝ :=
  let tau := trivializationAt E (TangentSpace I (M := M)) (A.centres n)
  ∑ i, (Ring.inverse (gramOp tau b p) (fun k ↦ u.hessianCoeff n i k p)) i

/-- The chart trace is a finite scalar expression in the inverse metric and the modified weak
Hessian coefficients, hence is a.e.-strongly measurable on its patch. -/
theorem atlasHessianTrace_aestronglyMeasurable
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n))) (n : ℕ) :
    AEStronglyMeasurable (atlasHessianTrace I b A u n)
      (nu.restrict (A.patch n)) := by
  let tau := trivializationAt E (TangentSpace I (M := M)) (A.centres n)
  have hG : AEStronglyMeasurable
      (fun p ↦ Ring.inverse (gramOp tau b p)) (nu.restrict (A.patch n)) :=
    inverseGram_aestronglyMeasurable_on tau b nu (A.patch_measurable n) (by
      simpa only [tau, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        A.patch_subset_source n)
  have hentry : ∀ i j, AEStronglyMeasurable
      (fun p ↦ inverseGramEntry tau b p i j) (nu.restrict (A.patch n)) := by
    intro i j
    exact ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
      (hG.apply_continuousLinearMap (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
  have hm : AEStronglyMeasurable
      (fun p ↦ ∑ i, ∑ j, inverseGramEntry tau b p i j * u.hessianCoeff n i j p)
      (nu.restrict (A.patch n)) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        (hentry i j).mul (hcoeff n i j)
  convert hm using 1
  funext p
  unfold atlasHessianTrace
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  exact inverseGram_apply_eq_sum_entries tau b p (fun k ↦ u.hessianCoeff n i k p) i

/-- On its atlas patch, the choice-free coordinate contraction is exactly the intrinsic trace
of the reconstructed local covariant tensor. -/
theorem atlasHessianTrace_eq_local {A : WeakW22Atlas (M := M) I}
    (u : WeakW22Raw I A) {n : ℕ} {p : M} (hp : p ∈ A.patch n) :
    atlasHessianTrace I b A u n p =
      letI : FiniteDimensional ℝ (TangentSpace I p) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
      letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
      intrinsicTrace
        (localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) := by
  let tau := trivializationAt E (TangentSpace I (M := M)) (A.centres n)
  have hpSource := A.patch_subset_source n hp
  have hpBase : p ∈ tau.baseSet := by
    simpa only [tau, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hpSource
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  let Q := localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p
  have htrace := inverseGram_trace_eq_intrinsicTrace tau b hpBase Q
  unfold atlasHessianTrace
  dsimp only
  calc
    (∑ i, (Ring.inverse (gramOp tau b p)
        (fun k ↦ u.hessianCoeff n i k p)) i) =
        ∑ i, (Ring.inverse (gramOp tau b p)
          (fun k ↦ Q (frame tau b i p) (frame tau b k p))) i := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun z : Fin 2 → ℝ ↦ (Ring.inverse (gramOp tau b p) z) i)
      funext k
      exact (localCovariant2Field_frame_reading I b hpSource
        (u.hessianCoeff n) i k).symm
    _ = intrinsicTrace Q := htrace

/-- The intrinsic weak trace and the measurable chart contraction agree a.e. on every patch. -/
theorem weakIntrinsicHessianTrace_ae_eq_atlasTrace
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (n : ℕ)
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) :
    weakIntrinsicHessianTrace I A u =ᵐ[nu.restrict (A.patch n)]
      atlasHessianTrace I b A u n := by
  filter_upwards [hread n, ae_restrict_mem (μ := nu) (A.patch_measurable n)] with p hp hpPatch
  unfold weakIntrinsicHessianTrace
  rw [hp]
  exact (atlasHessianTrace_eq_local I b u hpPatch).symm

/-- Countable-atlas measurability of the intrinsic trace, obtained entirely from scalar chart
coefficients and the inverse Gram contraction. -/
theorem weakIntrinsicHessianTrace_aestronglyMeasurable_of_countableAtlas
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) :
    AEStronglyMeasurable (weakIntrinsicHessianTrace I A u) nu := by
  have hlocal : ∀ n, AEStronglyMeasurable (weakIntrinsicHessianTrace I A u)
      (nu.restrict (A.patch n)) := by
    intro n
    exact (atlasHessianTrace_aestronglyMeasurable I b nu A u hcoeff n).congr
      (weakIntrinsicHessianTrace_ae_eq_atlasTrace I b nu A u n hread).symm
  have hglobal : AEStronglyMeasurable (weakIntrinsicHessianTrace I A u)
      (nu.restrict (⋃ n, A.patch n)) := AEStronglyMeasurable.iUnion hlocal
  have hcover : (⋃ n, A.patch n) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact A.cover p
  simpa only [hcover, Measure.restrict_univ] using hglobal

/-- Basis-free surface-dimensional trace estimate by the invariant Hilbert--Schmidt density. -/
theorem abs_weakIntrinsicHessianTrace_le_sqrt_two_mul_intrinsicNorm
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) :
    |weakIntrinsicHessianTrace I A u p| ≤ Real.sqrt 2 *
      intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p := by
  let q := pointwiseOrthonormalBasisFin2 I hE p
  have h := abs_weakIntrinsicHessianTrace_le_sqrt_two I A u p q
  rw [sum_row_norm_sq_eq_double_sum I (u.hessian p) q] at h
  exact h

/-- Weighted `L²` control of the invariant Hessian density implies weighted `L²` control of its
choice-free trace.  The measure is arbitrary, so this applies directly to the weighted
Riemannian measure used by the weak carrier. -/
theorem weakIntrinsicHessianTrace_memLp_two
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p)
    (hHS : MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian) 2 nu) :
    MemLp (weakIntrinsicHessianTrace I A u) 2 nu := by
  have hmeas := weakIntrinsicHessianTrace_aestronglyMeasurable_of_countableAtlas
    I b nu A u hcoeff hread
  apply (memLp_two_iff_integrable_sq hmeas).2
  have hdom : ∀ p,
      ‖weakIntrinsicHessianTrace I A u p ^ 2‖ ≤
        2 * intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p ^ 2 := by
    intro p
    have h := abs_weakIntrinsicHessianTrace_le_sqrt_two_mul_intrinsicNorm I hE A u p
    have hN : 0 ≤ intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p :=
      Real.sqrt_nonneg _
    have hsquare : |weakIntrinsicHessianTrace I A u p| ^ 2 ≤
        (Real.sqrt 2 * intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hN)).2 h
    rw [Real.norm_eq_abs, abs_sq]
    calc
      weakIntrinsicHessianTrace I A u p ^ 2 =
          |weakIntrinsicHessianTrace I A u p| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt 2 *
          intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p) ^ 2 := hsquare
      _ = 2 * intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Integrable.mono' (hHS.integrable_sq.const_mul 2)
    (hmeas.pow 2) (Filter.Eventually.of_forall hdom)

end SteklovLean.ChoiceFreeWeakHessianTrace

section AxiomCheck

/-- info: 'SteklovLean.ChoiceFreeWeakHessianTrace.atlasHessianTrace_eq_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChoiceFreeWeakHessianTrace.atlasHessianTrace_eq_local

/-- info: 'SteklovLean.ChoiceFreeWeakHessianTrace.weakIntrinsicHessianTrace_aestronglyMeasurable_of_countableAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChoiceFreeWeakHessianTrace.weakIntrinsicHessianTrace_aestronglyMeasurable_of_countableAtlas

/-- info: 'SteklovLean.ChoiceFreeWeakHessianTrace.abs_weakIntrinsicHessianTrace_le_sqrt_two_mul_intrinsicNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChoiceFreeWeakHessianTrace.abs_weakIntrinsicHessianTrace_le_sqrt_two_mul_intrinsicNorm

/-- info: 'SteklovLean.ChoiceFreeWeakHessianTrace.weakIntrinsicHessianTrace_memLp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChoiceFreeWeakHessianTrace.weakIntrinsicHessianTrace_memLp_two

end AxiomCheck
