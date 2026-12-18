module

public import SteklovLean.RiemannianPoissonW22W12Bridge
public import SteklovLean.RiemannianPoissonW12BoundaryReturn
public import SteklovLean.WeakCompactEnergy

@[expose] public section

/-! # Physical Dirichlet-energy convergence for the intrinsic Poisson family

The second-order Poisson completion already converges in the compatible
`W²,²` completion, and its continuous first-order reading converges in the
separated weak `W¹,²` space.  This file turns that quotient convergence back
into convergence of the actual physical Dirichlet pairing on every compact
set.  It is the left-hand limit needed to pass the finite Green identities to
the completed Poisson element.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonWeakEnergyLimit

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartPoissonFiniteTrace
open FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet
open RiemannianPoissonW12Carrier RiemannianPoissonW12Estimate
open RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW12BoundaryReturn
open RiemannianPoissonW22W12Bridge
open WeakW12Carrier WeakCovectorPairing

set_option autoImplicit false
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

/-- The concrete first-order representative of the finite family is exactly
the finite Poisson scalar together with its classical manifold differential. -/
theorem raw_familySumWeak
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    raw (I e) mu (b e)
      (familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N) =
      (finitePoissonScalar e C P Q R a ha scale g N,
        mvfderiv (I e) (finitePoissonScalar e C P Q R a ha scale g N)) := by
  rw [familySumWeak_eq_toWeakRaw_familyClassical e mu C P Q R
    hrho hpos a ha scale g N, WeakW12Classical.raw_toWeakRaw]
  have hfn : MS.C1dT.fn (I e) mu (b e) rho delta
      (familyClassical e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N) =
      finitePoissonScalar e C P Q R a ha scale g N := by
    have hcarrier := congrArg
      (fun z : Carrier (I e) mu (b e) rho delta ↦
        (raw (I e) mu (b e) z).1)
      (familySumWeak_eq_toWeakRaw_familyClassical e mu C P Q R
        hrho hpos a ha scale g N)
    rw [WeakW12Classical.raw_toWeakRaw] at hcarrier
    exact hcarrier.symm.trans (raw_familySumWeak_fn e mu C P Q R hrho hpos
      a ha scale g N)
  rw [hfn]

/-- A convergent intrinsic `W²,²` Poisson family converges in its physical
Dirichlet pairing against every fixed weak `W¹,²` field on every compact set.

The representative `v` is arbitrary subject only to representing the
continuous first-order image of the completed limit.  Thus the statement does
not choose a hidden pointwise representative of a quotient class. -/
theorem tendsto_familySumWeak_energy_on
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))))
    (v w : Carrier (I e) mu (b e) rho delta)
    (hu : Tendsto
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space (I e) mu (b e) rho delta) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) mu (b e) C rho delta hE hrho hpos u)
    {K : Set M} (hK : IsCompact K) :
    Tendsto (fun N ↦ ∫ p in K,
      pair (I e) p ((raw (I e) mu (b e) w).2 p)
        ((raw (I e) mu (b e)
          (familySumWeak e mu C P Q R (delta := delta) hrho hpos
            a ha scale g N)).2 p)
      ∂(Pointwise.riemannianMeasure (I e) mu (b e))) atTop
      (nhds (∫ p in K,
        pair (I e) p ((raw (I e) mu (b e) w).2 p)
          ((raw (I e) mu (b e) v).2 p)
        ∂(Pointwise.riemannianMeasure (I e) mu (b e)))) := by
  have hmap :=
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) mu (b e) C rho delta hE hrho hpos).continuous.continuousAt.tendsto.comp hu
  have hsum : Tendsto
      (fun N ↦ SeparationQuotient.mk
        (familySumWeak e mu C P Q R (delta := delta) hrho hpos
          a ha scale g N)) atTop
      (nhds (SeparationQuotient.mk v : WeakW12.Space (I e) mu (b e) rho delta)) := by
    rw [hv]
    exact hmap.congr' (Eventually.of_forall fun N ↦
      toWeak_familyCompletion e mu C rho delta hE hrho hpos
        P Q R a ha scale g N)
  have hnorm : Tendsto (fun N ↦ ‖
      familySumWeak e mu C P Q R (delta := delta) hrho hpos
        a ha scale g N - v‖) atTop (nhds 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hsum)
    exact h.congr' (Eventually.of_forall fun N ↦ by
      rw [← SeparationQuotient.mk_sub, WeakW12.norm_mk]
      exact (WeakW12Quadratic.norm_eq_energyNorm (I e) mu (b e)
        (familySumWeak e mu C P Q R (delta := delta) hrho hpos
          a ha scale g N - v)).symm)
  exact WeakCompactEnergy.tendsto_energy
    (I e) mu (b e) hrho hpos hK w v
    (fun N ↦ familySumWeak e mu C P Q R (delta := delta) hrho hpos
      a ha scale g N) hnorm

/-- The preceding convergence, with the finite member read as the literal
classical differential of the finite Poisson scalar. -/
theorem tendsto_finitePoisson_energy_on
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))))
    (v w : Carrier (I e) mu (b e) rho delta)
    (hu : Tendsto
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) atTop (nhds u))
    (hv : (SeparationQuotient.mk v : WeakW12.Space (I e) mu (b e) rho delta) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) mu (b e) C rho delta hE hrho hpos u)
    {K : Set M} (hK : IsCompact K) :
    Tendsto (fun N ↦ ∫ p in K,
      pair (I e) p ((raw (I e) mu (b e) w).2 p)
        (mvfderiv (I e)
          (finitePoissonScalar e C P Q R a ha scale g N) p)
      ∂(Pointwise.riemannianMeasure (I e) mu (b e))) atTop
      (nhds (∫ p in K,
        pair (I e) p ((raw (I e) mu (b e) w).2 p)
          ((raw (I e) mu (b e) v).2 p)
        ∂(Pointwise.riemannianMeasure (I e) mu (b e)))) := by
  simpa only [raw_familySumWeak e mu C rho delta hrho hpos P Q R,
    Prod.snd] using
    tendsto_familySumWeak_energy_on e mu C rho delta hE hrho hpos
      P Q R a ha scale g u v w hu hv hK

/-- The completed Laplacians of the finite family converge after pairing
with any fixed element of their native weighted `L²` space.  This is the
right-hand limit in Green's identity, before rewriting unit weight as the
physical area measure. -/
theorem tendsto_laplacian_pairing
    (a : Fin r → ℝ) (ha : ∀ k, 0 < a k) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e mu C rho delta hE hrho hpos P Q R
        a ha scale g) atTop (nhds u))
    (z : Lp ℝ 2 (MS.mu0 (I e) mu (b e) rho (delta + 2))) :
    Tendsto (fun N ↦ inner ℝ z
      (RiemannianCompatibleWeakW22.traceToW02
        (I e) mu (b e) rho delta hE (C.fullAtlas (I e))
        (familyCarrier e mu C rho delta hE hrho hpos P Q R
          a ha scale g N))) atTop
      (nhds (inner ℝ z
        (RiemannianCompatibleWeakW22.laplacian
          (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) u))) := by
  exact (innerSL ℝ z).continuous.continuousAt.tendsto.comp
    (tendsto_laplacian_familyCompletion e mu C rho delta hE hrho hpos
      P Q R a ha scale g u hu)

end SteklovLean.RiemannianPoissonWeakEnergyLimit

#print axioms SteklovLean.RiemannianPoissonWeakEnergyLimit.raw_familySumWeak
#print axioms SteklovLean.RiemannianPoissonWeakEnergyLimit.tendsto_familySumWeak_energy_on
#print axioms SteklovLean.RiemannianPoissonWeakEnergyLimit.tendsto_finitePoisson_energy_on
#print axioms SteklovLean.RiemannianPoissonWeakEnergyLimit.tendsto_laplacian_pairing
