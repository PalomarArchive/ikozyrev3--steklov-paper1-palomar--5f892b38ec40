module

public import SteklovLean.RiemannianPoissonFiniteFamilyEstimate
public import SteklovLean.RiemannianPoissonW12Estimate
public import SteklovLean.RiemannianCompatibleWeakToW12

@[expose] public section

/-! # First-order reading of the intrinsic Poisson W22 family

The finite intrinsic Poisson carriers used in the second-order construction
are built from the same smooth compactly supported scalar fields as the
existing weak W12 family.  This file records that equality at the level of
the actual scalar/covector representatives and compares the two graph norms.

This is deliberately a statement about the concrete Poisson family.  A
continuous forgetful operator on the whole completed W22 space additionally
requires the first-order chart-transport theorem for arbitrary weak
representatives.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW22W12Bridge

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartH32PoissonPlateauPush FullChartPoissonFiniteTrace
open FullChartAffineWeakJet FiniteCircleSobolevSynthesis
open GenuineWeakW22 InvariantWeakW22
open SmoothCompactRiemannianHessianFields
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open RiemannianPoissonFiniteFamilyEstimate
open WeakW12Carrier WeakW12Quadratic

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- Forget the Hessian slot of a raw invariant W22 representative, without
yet asserting that the resulting pair satisfies every-chart weak semantics. -/
def firstOrderRaw
    (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e))) :
    WeakW12Carrier.Raw (M := M) (I e) :=
  ((InvariantWeakW22T.raw (I e) mu (b e) u.1).fn,
    (InvariantWeakW22T.raw (I e) mu (b e) u.1).gradient)

@[simp] theorem firstOrderRaw_zero :
    firstOrderRaw e mu C rho delta hE
      (0 : RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))) = 0 := rfl

@[simp] theorem firstOrderRaw_add
    (u v : RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e))) :
    firstOrderRaw e mu C rho delta hE (u + v) =
      firstOrderRaw e mu C rho delta hE u +
        firstOrderRaw e mu C rho delta hE v := rfl

@[simp] theorem firstOrderRaw_sub
    (u v : RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e))) :
    firstOrderRaw e mu C rho delta hE (u - v) =
      firstOrderRaw e mu C rho delta hE u -
        firstOrderRaw e mu C rho delta hE v := rfl

/-- One local second-order Poisson carrier and its established weak W12
carrier have literally the same scalar and intrinsic differential. -/
theorem firstOrderRaw_localCarrier {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (k : Fin r) :
    firstOrderRaw e mu C rho delta hE
      (localCarrier e mu C rho delta hE hrho hpos P Q R ha scale g N k) =
    WeakW12Carrier.raw (I e) mu (b e)
      (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N k) := by
  rw [raw_localWeak]
  rfl

/-- The entire finite W22 Poisson family has the exact first-order raw
representative already used by the W12 construction. -/
theorem firstOrderRaw_familyCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    firstOrderRaw e mu C rho delta hE
      (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N) =
    WeakW12Carrier.raw (I e) mu (b e)
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N) := by
  unfold familyCarrier familySumWeak
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk,
        firstOrderRaw_add, WeakW12Carrier.raw_add,
        firstOrderRaw_localCarrier, ih]

/-- Whenever a W12 carrier has the same scalar and covector as an invariant
W22 carrier, its quadratic norm is bounded by the W22 graph norm. -/
theorem norm_weak_le_of_raw_eq
    (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))
    (v : WeakW12Carrier.Carrier (I e) mu (b e) rho delta)
    (hraw : firstOrderRaw e mu C rho delta hE u =
      WeakW12Carrier.raw (I e) mu (b e) v) :
    ‖v‖ ≤ ‖u‖ := by
  rw [WeakW12Quadratic.norm_eq_energyNorm]
  rw [WeakW12Quadratic.energyNorm, ← hraw]
  change Real.sqrt
    (weakLpTerm (InvariantWeakW22T.raw (I e) mu (b e) u.1).fn
        (MS.mu0 (I e) mu (b e) rho delta) ^ 2 +
      weakLpTerm (invariantGradientNorm (I e)
        (InvariantWeakW22T.raw (I e) mu (b e) u.1))
        (MS.mu1 (I e) mu (b e) rho delta) ^ 2) ≤ ‖u.1‖
  rw [norm_invariantWeakW22T]
  dsimp only [invariantWeakW22GraphNorm]
  have ha := weakLpTerm_nonneg
    (InvariantWeakW22T.raw (I e) mu (b e) u.1).fn
    (MS.mu0 (I e) mu (b e) rho delta)
  have hb := weakLpTerm_nonneg
    (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) mu (b e) u.1))
    (MS.mu1 (I e) mu (b e) rho delta)
  have hc := weakLpTerm_nonneg
    (invariantHessianNorm (I e) hE (InvariantWeakW22T.raw (I e) mu (b e) u.1))
    (MS.mu2 (I e) mu (b e) rho delta)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

/-- The concrete finite W12 Poisson norm is controlled with constant one by
the corresponding intrinsic W22 norm. -/
theorem norm_familySumWeak_le_familyCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    ‖familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N‖ ≤
      ‖familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g N‖ :=
  norm_weak_le_of_raw_eq e mu C rho delta hE
    (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N)
    (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g N)
    (firstOrderRaw_familyCarrier e mu C rho delta hE hrho hpos P Q R
      a ha scale g N)

/-- Distance decreases when two concrete first-order representatives are the
first-order readings of two intrinsic second-order carriers. -/
theorem dist_weak_le_of_raw_eq
    (u v : RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))
    (x y : WeakW12Carrier.Carrier (I e) mu (b e) rho delta)
    (hx : firstOrderRaw e mu C rho delta hE u =
      WeakW12Carrier.raw (I e) mu (b e) x)
    (hy : firstOrderRaw e mu C rho delta hE v =
      WeakW12Carrier.raw (I e) mu (b e) y) :
    dist x y ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_weak_le_of_raw_eq e mu C rho delta hE (u - v) (x - y)
  rw [firstOrderRaw_sub, WeakW12Carrier.raw_sub, hx, hy]

/-- At every two Fourier levels, the W12 family is no farther apart than
the corresponding intrinsic W22 family. -/
theorem dist_familySumWeak_le_familyCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (m n : ℕ) :
    dist
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g m)
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g n) ≤
    dist
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g m)
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g n) :=
  dist_weak_le_of_raw_eq e mu C rho delta hE
    (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g m)
    (familyCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g n)
    (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g m)
    (familySumWeak e mu C P Q R (delta := delta) hrho hpos a ha scale g n)
    (firstOrderRaw_familyCarrier e mu C rho delta hE hrho hpos P Q R
      a ha scale g m)
    (firstOrderRaw_familyCarrier e mu C rho delta hE hrho hpos P Q R
      a ha scale g n)

/-- The separated W12 approximants inherit the same distance bound. -/
theorem dist_familySum_le_familyCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (m n : ℕ) :
    dist
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g m)
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g n) ≤
    dist
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g m)
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g n) := by
  rw [dist_eq_norm]
  change ‖(SeparationQuotient.mk
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g m) : WeakW12.Space (I e) mu (b e) rho delta) -
      SeparationQuotient.mk
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g n)‖ ≤ _
  rw [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk]
  rw [← dist_eq_norm]
  exact dist_familySumWeak_le_familyCarrier e mu C rho delta hE hrho hpos
    P Q R a ha scale g m n

/-- Any Cauchy second-order Poisson family gives a Cauchy first-order family
with the very same collar widths. -/
theorem cauchy_familySum_of_cauchy_familyCarrier
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (h : CauchySeq
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g)) :
    CauchySeq
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g) := by
  rw [Metric.cauchySeq_iff] at h ⊢
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  exact ⟨N, fun m hm n hn ↦
    (dist_familySum_le_familyCarrier e mu C rho delta hE hrho hpos
      P Q R a ha scale g m n).trans_lt (hN m hm n hn)⟩

/-- The W22 completion limit and the established W12 limit can be chosen
simultaneously from exactly the same finite Poisson approximants. -/
theorem exists_joint_limits {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) mu (b e) rho delta hE (C.fullAtlas (I e))),
        ∃ v : WeakW12.Space (I e) mu (b e) rho delta,
          Tendsto
            (familyCompletion e mu C rho delta hE hrho hpos P Q R
              a ha scale g) atTop (nhds u) ∧
          Tendsto
            (familySum e mu C P Q R (delta := delta) hrho hpos
              a ha scale g) atTop (nhds v) := by
  letI : CompleteSpace (WeakW12.Space (I e) mu (b e) rho delta) :=
    WeakW12.completeSpace (I e) mu (b e) hrho hpos
  obtain ⟨a, ha, B, hB, hcauchy⟩ :=
    exists_cauchy_familyCarrier e mu C rho delta hE hrho hpos P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  have h2 : CauchySeq
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) :=
    (UniformSpace.Completion.uniformContinuous_coe
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e)))).comp_cauchySeq
      (hcauchy g)
  have h1 := cauchy_familySum_of_cauchy_familyCarrier
    e mu C rho delta hE hrho hpos P Q R a ha scale g (hcauchy g)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h2
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h1
  exact ⟨u, v, hu, hv⟩

/-- Thus the W12 member of the joint limit package is definition-independently
the same limit as any previously constructed limit of this finite family. -/
theorem familySum_limit_unique
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u v : WeakW12.Space (I e) mu (b e) rho delta)
    (hu : Tendsto
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g) atTop (nhds u))
    (hv : Tendsto
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g) atTop (nhds v)) :
    u = v :=
  tendsto_nhds_unique hu hv

/-- The global continuous forgetful operator sends every embedded finite
W22 Poisson carrier to the already established separated W12 approximant. -/
theorem toWeak_familyCompletion
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g N) =
    familySum e mu C P Q R (delta := delta) hrho hpos
      a ha scale g N := by
  unfold familyCompletion familySum
  rw [RiemannianCompatibleWeakToW12.toWeak_coe]
  congr 1
  apply Subtype.ext
  exact firstOrderRaw_familyCarrier e mu C rho delta hE hrho hpos
    P Q R a ha scale g N

/-- Any W22 completion limit of the finite Poisson family maps to its unique
W12 limit.  This is the canonical functional reading of the abstract
second-order completion limit. -/
theorem toWeak_limit_eq
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))))
    (v : WeakW12.Space (I e) mu (b e) rho delta)
    (hu : Tendsto
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) atTop (nhds u))
    (hv : Tendsto
      (familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g) atTop (nhds v)) :
    RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos u = v := by
  have hmap :=
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos).continuous.continuousAt.tendsto.comp hu
  have heq :
      (fun N ↦ RiemannianCompatibleWeakToW12.toWeak
        (I e) mu (b e) C rho delta hE hrho hpos
        (familyCompletion e mu C rho delta hE hrho hpos P Q R
          a ha scale g N)) =
      familySum e mu C P Q R (delta := delta) hrho hpos
        a ha scale g := by
    funext N
    exact toWeak_familyCompletion e mu C rho delta hE hrho hpos
      P Q R a ha scale g N
  change Tendsto
    (fun N ↦ RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g N)) atTop
    (nhds (RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos u)) at hmap
  rw [heq] at hmap
  exact tendsto_nhds_unique hmap hv

/-- The simultaneous limit package can be chosen with the W12 component
definitionally identified as the continuous first-order image of the W22
completion limit. -/
theorem exists_identified_limits {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ k, 0 < a k,
      ∀ g : Data r (3 / 2),
        ∃ u : UniformSpace.Completion
            (RiemannianCompatibleWeakW22.CompatibleWeakW22
              (I e) mu (b e) rho delta hE (C.fullAtlas (I e))),
          Tendsto
            (familyCompletion e mu C rho delta hE hrho hpos P Q R
              a ha scale g) atTop (nhds u) ∧
          Tendsto
            (familySum e mu C P Q R (delta := delta) hrho hpos
              a ha scale g) atTop
            (nhds (RiemannianCompatibleWeakToW12.toWeak
              (I e) mu (b e) C rho delta hE hrho hpos u)) := by
  obtain ⟨a, ha, hlimits⟩ := exists_joint_limits
    e mu C rho delta hE hrho hpos P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  obtain ⟨u, v, hu, hv⟩ := hlimits g
  have huv := toWeak_limit_eq e mu C rho delta hE hrho hpos
    P Q R a ha scale g u v hu hv
  exact ⟨u, hu, huv ▸ hv⟩

/-- On every finite Poisson member, the completed intrinsic Laplacian is
literally the trace-Hessian of its compatible W22 carrier. -/
theorem laplacian_familyCompletion
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    RiemannianCompatibleWeakW22.laplacian
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e))
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g N) =
    RiemannianCompatibleWeakW22.traceToW02
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e))
      (familyCarrier e mu C rho delta hE hrho hpos P Q R
        a ha scale g N) := by
  exact RiemannianCompatibleWeakW22.laplacian_coe
    (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) _

/-- W22 convergence therefore carries the finite intrinsic Laplacians to
the L2 Laplacian of the completion limit. -/
theorem tendsto_laplacian_familyCompletion
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) atTop (nhds u)) :
    Tendsto (fun N ↦
      RiemannianCompatibleWeakW22.traceToW02
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))
        (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N)) atTop
      (nhds (RiemannianCompatibleWeakW22.laplacian
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) u)) := by
  have h := (RiemannianCompatibleWeakW22.laplacian
    (I e) mu (b e) rho delta hE
      (C.fullAtlas (I e))).continuous.continuousAt.tendsto.comp hu
  exact h.congr' (Eventually.of_forall fun N ↦
    laplacian_familyCompletion e mu C rho delta hE hrho hpos
      P Q R a ha scale g N)

#print axioms firstOrderRaw_familyCarrier
#print axioms norm_familySumWeak_le_familyCarrier
#print axioms exists_joint_limits
#print axioms familySum_limit_unique
#print axioms toWeak_familyCompletion
#print axioms toWeak_limit_eq
#print axioms exists_identified_limits
#print axioms laplacian_familyCompletion
#print axioms tendsto_laplacian_familyCompletion

end SteklovLean.RiemannianPoissonW22W12Bridge
