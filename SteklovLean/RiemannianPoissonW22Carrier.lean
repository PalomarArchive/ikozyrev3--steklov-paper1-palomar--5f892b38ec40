module

public import SteklovLean.SmoothCompactRiemannianHessianFields
public import SteklovLean.FullChartPoissonPhysicalFirstLimit

@[expose] public section

/-!
# Finite intrinsic Poisson carriers in W²,²

The finite plateau Poisson scalar is globally `C²` and compactly supported.
This file packages it in the intrinsic metric-compatible carrier and records
the exact value, differential, Hessian and graph-norm readings needed for the
uniform estimate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW22Carrier

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonPlateauPush
open FullChartPoissonFiniteTrace FullChartPoissonPhysicalFirstLimit
open FullChartAffineWeakJet FiniteCircleSobolevSynthesis
open GenuineWeakW22 InvariantWeakW22 SecondOrderPre

set_option autoImplicit false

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

/-- The literal finite plateau Poisson scalar as an intrinsic compatible
weak `W²,²` representative. -/
def finiteCarrier (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
      (I e) mu (b e) rho delta hE (C.fullAtlas (I e)) :=
  SmoothCompactRiemannianHessianFields.ofSmoothCompact
    (I e) mu (b e) rho delta hE hrho hpos (C.fullAtlas (I e))
    (finitePoissonScalar e C P Q R a ha scale g N)
    (finitePoissonScalar_contMDiff e C P Q R a ha scale g N)
    (finitePoissonScalar_compactSupport e C P Q R a ha scale g N)

@[simp] theorem finiteCarrier_fn (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    (InvariantWeakW22T.raw (I e) mu (b e)
      (finiteCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N).1).fn =
      finitePoissonScalar e C P Q R a ha scale g N := rfl

@[simp] theorem finiteCarrier_gradient (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    (InvariantWeakW22T.raw (I e) mu (b e)
      (finiteCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N).1).gradient =
      fun p ↦ mvfderiv (I e) (finitePoissonScalar e C P Q R a ha scale g N) p := rfl

@[simp] theorem finiteCarrier_hessian (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    (InvariantWeakW22T.raw (I e) mu (b e)
      (finiteCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N).1).hessian =
      SmoothCompactRiemannianHessianFields.intrinsicHessianField (I e)
        (finitePoissonScalar e C P Q R a ha scale g N) := rfl

/-- Exact graph norm of the finite intrinsic carrier in terms of the scalar,
its intrinsic differential and its Levi--Civita Hessian. -/
theorem norm_finiteCarrier (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    ‖finiteCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N‖ =
      weakLpTerm (finitePoissonScalar e C P Q R a ha scale g N)
          (MS.mu0 (I e) mu (b e) rho delta) +
        weakLpTerm
          (Pointwise.dfNorm (I e) (finitePoissonScalar e C P Q R a ha scale g N))
          (MS.mu1 (I e) mu (b e) rho delta) +
        weakLpTerm
          (hessianHilbertSchmidtNorm (I e) hE
            (RiemannianLeviCivita.connection (M := M) (I e))
            (finitePoissonScalar e C P Q R a ha scale g N))
          (MS.mu2 (I e) mu (b e) rho delta) := by
  change ‖(finiteCarrier e mu C rho delta hE hrho hpos P Q R a ha scale g N).1‖ = _
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  change weakLpTerm (finitePoissonScalar e C P Q R a ha scale g N)
        (MS.mu0 (I e) mu (b e) rho delta) +
      weakLpTerm
        (fun p ↦ ‖mvfderiv (I e) (finitePoissonScalar e C P Q R a ha scale g N) p‖)
        (MS.mu1 (I e) mu (b e) rho delta) +
      weakLpTerm
        (invariantHessianNorm (I e) hE
          (SmoothCompactConnectionCompatibleWeakW22.raw (I e) (b e)
            (RiemannianChartHessian.coefficients (I e)) (C.fullAtlas (I e))
            (finitePoissonScalar e C P Q R a ha scale g N)
            (SmoothCompactRiemannianHessianFields.intrinsicHessianField (I e)
              (finitePoissonScalar e C P Q R a ha scale g N))))
        (MS.mu2 (I e) mu (b e) rho delta) = _
  rw [show (fun p ↦ ‖mvfderiv (I e)
      (finitePoissonScalar e C P Q R a ha scale g N) p‖) =
      Pointwise.dfNorm (I e) (finitePoissonScalar e C P Q R a ha scale g N) by rfl,
    SmoothCompactRiemannianHessianFields.invariantHessianNorm_raw_eq_hessianHilbertSchmidtNorm
      (I e) (b e) hE (C.fullAtlas (I e))
      (finitePoissonScalar e C P Q R a ha scale g N)]

end SteklovLean.RiemannianPoissonW22Carrier

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPoissonW22Carrier.finiteCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW22Carrier.finiteCarrier

/-- info: 'SteklovLean.RiemannianPoissonW22Carrier.norm_finiteCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW22Carrier.norm_finiteCarrier

end AxiomCheck
