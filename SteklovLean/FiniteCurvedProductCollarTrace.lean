module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.ProductCollarH32Trace

@[expose] public section

/-!
# Finite curved-collar reduction for the product Fourier trace

This module performs the finite-atlas assembly left open by `ProductCollarH32Trace`.  Each actual
collar chart supplies its pulled-back Fourier coefficients, a chart `H²` energy, the Fourier/
derivative comparison with that energy, and the curved metric--Jacobian comparison with the
source norm.  The final coefficient-family estimate is derived by summing over the finite atlas;
it is not a field of the input.  Consequently the product trace CLM and its completion extension
are constructed, not assumed.

The structure deliberately leaves the genuinely geometric/local analytic statements visible.
In particular, on the repository's weak carrier, smooth mode representatives require a weak
trace theorem or a proved dense smooth-core extension; arbitrary weak representatives are not
silently declared smooth.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.BoundaryCircle

variable {κ X : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finite curved product-collar input before the global Fourier-energy estimate is assembled.
`chartEnergy` is the pulled-back intrinsic `H²` energy in chart `k`.  The first comparison is the
Fourier/derivative (Parseval) step; the second is precisely the metric, Jacobian, and derivative
coordinate comparison. -/
structure FiniteCurvedProductCollarTraceData (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] (a : ℝ) where
  width_pos : 0 < a
  pullbackCoeff : X →ₗ[ℝ] κ → ℤ → ℝ → ℂ
  pullbackCoeff_contDiff : ∀ u k n, ContDiff ℝ 1 (pullbackCoeff u k n)
  pullbackCoeff_reality : ∀ u k n t,
    pullbackCoeff u k (-n) t = conj (pullbackCoeff u k n t)
  modeEnergy_summable : ∀ u, Summable fun p : κ × ℤ ↦
    productCollarH2ModeEnergy a (pullbackCoeff u p.1) p.2
  chartEnergy : X → κ → ℝ
  metricJacobianDerivativeConstant : κ → ℝ
  metricJacobianDerivativeConstant_nonneg :
    ∀ k, 0 ≤ metricJacobianDerivativeConstant k
  fourierParseval_subenergy_le : ∀ u k,
    (∑' n : ℤ, productCollarH2ModeEnergy a (pullbackCoeff u k) n) ≤
      chartEnergy u k
  curvedToProduct_energy_le : ∀ u k,
    chartEnergy u k ≤ metricJacobianDerivativeConstant k ^ 2 * ‖u‖ ^ 2

namespace FiniteCurvedProductCollarTraceData

variable {a : ℝ} (G : FiniteCurvedProductCollarTraceData X κ a)

/-- The single global comparison constant obtained from the finite chart constants. -/
def globalEnergyConstant : ℝ :=
  Real.sqrt (∑' k : κ, G.metricJacobianDerivativeConstant k ^ 2)

theorem globalEnergyConstant_nonneg : 0 ≤ G.globalEnergyConstant :=
  Real.sqrt_nonneg _

private theorem summable_finite_real (f : κ → ℝ) : Summable f :=
  summable_of_hasFiniteSupport (Set.toFinite _)

private theorem sum_chartConstants_nonneg :
    0 ≤ ∑' k : κ, G.metricJacobianDerivativeConstant k ^ 2 := by
  exact tsum_nonneg (fun _ ↦ sq_nonneg _)

/-- Finite-atlas assembly derives the global product Fourier subenergy estimate. -/
theorem productCollarH2Energy_le (u : X) :
    productCollarH2Energy a (G.pullbackCoeff u) ≤
      G.globalEnergyConstant ^ 2 * ‖u‖ ^ 2 := by
  rw [productCollarH2Energy, (G.modeEnergy_summable u).tsum_prod]
  calc
    (∑' k : κ, ∑' n : ℤ,
        productCollarH2ModeEnergy a (G.pullbackCoeff u k) n) ≤
        ∑' k : κ, G.chartEnergy u k :=
      Summable.tsum_le_tsum (G.fourierParseval_subenergy_le u)
        (summable_finite_real _) (summable_finite_real _)
    _ ≤ ∑' k : κ,
        G.metricJacobianDerivativeConstant k ^ 2 * ‖u‖ ^ 2 :=
      Summable.tsum_le_tsum (G.curvedToProduct_energy_le u)
        (summable_finite_real _) (summable_finite_real _)
    _ = (∑' k : κ, G.metricJacobianDerivativeConstant k ^ 2) * ‖u‖ ^ 2 :=
      tsum_mul_right
    _ = G.globalEnergyConstant ^ 2 * ‖u‖ ^ 2 := by
      rw [globalEnergyConstant, Real.sq_sqrt G.sum_chartConstants_nonneg]

/-- The final product-collar input is constructed from the separate chart comparisons. -/
noncomputable def toProductCollarFourierTraceData :
    ProductCollarFourierTraceData X κ a where
  width_pos := G.width_pos
  coeff := G.pullbackCoeff
  coeff_contDiff := G.pullbackCoeff_contDiff
  coeff_reality := G.pullbackCoeff_reality
  energy_summable := G.modeEnergy_summable
  energyConstant := G.globalEnergyConstant
  energyConstant_nonneg := G.globalEnergyConstant_nonneg
  energy_bound := G.productCollarH2Energy_le

/-- The local `B32` trace constructed from finite curved-collar comparison data. -/
noncomputable def boundaryTrace : X →L[ℝ] ActualBoundarySobolevScale.B32 κ :=
  G.toProductCollarFourierTraceData.boundaryTrace

theorem norm_boundaryTrace_le (u : X) :
    ‖G.boundaryTrace u‖ ≤
      (Real.sqrt (1 + a⁻¹) * G.globalEnergyConstant) * ‖u‖ :=
  G.toProductCollarFourierTraceData.norm_boundaryTrace_le u

end FiniteCurvedProductCollarTraceData

/-! ## Actual invariant-collar consumer -/

section InvariantConsumer

open Bundle Manifold
open scoped Manifold Topology
open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakW22CollarRestriction
open SteklovLean.GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  [Nonempty κ]

/-- Completed trace on the actual invariant weak carrier, constructed from finite curved-chart
comparison data.  There is no final coefficient energy bound and no trace CLM among the inputs. -/
noncomputable def invariantCompletedTraceOfFiniteCurvedProductCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (G : FiniteCurvedProductCollarTraceData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ]
      ActualBoundarySobolevScale.B32 κ :=
  invariantCompletedTraceOfProductCollar I μ b rho δ hE A C
    G.toProductCollarFourierTraceData

theorem invariantCompletedTraceOfFiniteCurvedProductCollar_coe
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (G : FiniteCurvedProductCollarTraceData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantCompletedTraceOfFiniteCurvedProductCollar I μ b rho δ hE A C G
        (u : InvariantWeakW22Completion I μ b rho δ hE A) =
      G.toProductCollarFourierTraceData.boundaryB32
        (invariantCompactCollarRestriction I μ b rho δ hE A C u) := by
  exact invariantCompletedTraceOfProductCollar_coe I μ b rho δ hE A C
    G.toProductCollarFourierTraceData u

end InvariantConsumer

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.FiniteCurvedProductCollarTraceData.productCollarH2Energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.FiniteCurvedProductCollarTraceData.productCollarH2Energy_le

/-- info: 'SteklovLean.BoundaryCircle.FiniteCurvedProductCollarTraceData.boundaryTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.FiniteCurvedProductCollarTraceData.boundaryTrace

/-- info: 'SteklovLean.BoundaryCircle.invariantCompletedTraceOfFiniteCurvedProductCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.invariantCompletedTraceOfFiniteCurvedProductCollar

/-- info: 'SteklovLean.BoundaryCircle.invariantCompletedTraceOfFiniteCurvedProductCollar_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.invariantCompletedTraceOfFiniteCurvedProductCollar_coe

end AxiomCheck
