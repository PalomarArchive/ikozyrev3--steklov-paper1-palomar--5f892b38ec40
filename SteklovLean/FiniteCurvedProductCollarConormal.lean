module

public import SteklovLean.FiniteCurvedProductCollarTrace
public import SteklovLean.InvariantWeakW22ProductCollarConormal
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# Finite curved-product-collar conormal assembly

This module reuses the finite curved-collar data that already construct the `H^(3/2)` Dirichlet
trace.  The additional fields are only the genuinely new second-normal-derivative regularity and
the local Parseval subenergy estimate needed for the conormal.  In particular the same pulled-back
Fourier coefficients, chart energies, and curved metric--Jacobian comparison are used for both
boundary operators.

The finite-atlas sum, the outward Fourier reality, the global energy bound, the actual real
`B12` value, and the completed conormal operator are all derived.  What remains geometric is to
construct the input from an actual smooth boundary collar and identify its inward collar coordinate
with the intrinsic outward conormal convention.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.InvariantWeakW22ProductCollarConormal

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.FlatCollarConormal
open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakW22CollarRestriction
open SteklovLean.GenuineWeakW22

variable {κ X : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The extra finite-collar data needed to construct the conormal from the same charts and
coefficients as the already constructed `H^(3/2)` trace.

No conormal value, conormal map, global conormal-energy bound, or outward-reality statement is a
field.  The only new analytic inequality is the per-chart Fourier subenergy estimate for one
normal derivative and two normal derivatives.  The curved metric--Jacobian comparison is inherited
from `traceData` and is therefore shared by the trace and conormal constructions. -/
structure FiniteCurvedProductCollarConormalData
    (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
    (a : ℝ) where
  traceData : FiniteCurvedProductCollarTraceData X κ a
  pullbackCoeff_contDiff_two :
    ∀ u k n, ContDiff ℝ 2 (traceData.pullbackCoeff u k n)
  conormalModeEnergy_summable :
    ∀ u k, Summable fun n : ℤ =>
      collarH2ModeEnergy a (traceData.pullbackCoeff u k n) n
  conormalFourier_subenergy_le :
    ∀ u k,
      (∑' n : ℤ, collarH2ModeEnergy a (traceData.pullbackCoeff u k n) n) ≤
        traceData.chartEnergy u k

namespace FiniteCurvedProductCollarConormalData

variable {a : ℝ} (G : FiniteCurvedProductCollarConormalData X κ a)

/-- Function-level conjugate symmetry of the shared pulled-back coefficients differentiates to
conjugate symmetry of the outward coefficient.  Thus no separate target-reality premise is
needed. -/
theorem outward_reality (u : X) (k : κ) (n : ℤ) :
    flatOutwardConormal (G.traceData.pullbackCoeff u k) (-n) =
      conj (flatOutwardConormal (G.traceData.pullbackCoeff u k) n) := by
  have hfun :
      G.traceData.pullbackCoeff u k (-n) =
        fun t => conj (G.traceData.pullbackCoeff u k n t) := by
    funext t
    exact G.traceData.pullbackCoeff_reality u k n t
  simp only [flatOutwardConormal, hfun]
  have hd :
      deriv (fun t => star (G.traceData.pullbackCoeff u k n t)) 0 =
        star (deriv (G.traceData.pullbackCoeff u k n) 0) := by
    exact deriv.star
  rw [show (fun t => conj (G.traceData.pullbackCoeff u k n t)) =
    (fun t => star (G.traceData.pullbackCoeff u k n t)) by rfl, hd]
  simp

private theorem conormalEnergy_nonneg (u : X) (p : κ × ℤ) :
    0 ≤ collarH2ModeEnergy a (G.traceData.pullbackCoeff u p.1 p.2) p.2 := by
  unfold collarH2ModeEnergy
  have hfirst : 0 ≤ ∫ t in (0 : ℝ)..a,
      ‖deriv (G.traceData.pullbackCoeff u p.1 p.2) t‖ ^ 2 := by
    exact intervalIntegral.integral_nonneg G.traceData.width_pos.le
      (fun _ _ => sq_nonneg _)
  have hsecond : 0 ≤ ∫ t in (0 : ℝ)..a,
      ‖deriv (deriv (G.traceData.pullbackCoeff u p.1 p.2)) t‖ ^ 2 := by
    exact intervalIntegral.integral_nonneg G.traceData.width_pos.le
      (fun _ _ => sq_nonneg _)
  exact add_nonneg
    (mul_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) hfirst) hsecond

/-- The per-chart summability assumptions assemble automatically over the finite collar atlas. -/
theorem conormalEnergy_summable (u : X) :
    Summable fun p : κ × ℤ =>
      collarH2ModeEnergy a (G.traceData.pullbackCoeff u p.1 p.2) p.2 := by
  rw [summable_prod_of_nonneg (G.conormalEnergy_nonneg u)]
  exact ⟨G.conormalModeEnergy_summable u, Summable.of_finite⟩

private theorem summable_finite_real (f : κ → ℝ) : Summable f :=
  summable_of_hasFiniteSupport (Set.toFinite _)

/-- Finite-atlas assembly derives the global conormal-energy comparison from the separate local
Parseval and curved metric--Jacobian bounds. -/
theorem conormalEnergy_le (u : X) :
    (∑' p : κ × ℤ,
      collarH2ModeEnergy a (G.traceData.pullbackCoeff u p.1 p.2) p.2) ≤
        G.traceData.globalEnergyConstant ^ 2 * ‖u‖ ^ 2 := by
  rw [(G.conormalEnergy_summable u).tsum_prod]
  calc
    (∑' k : κ, ∑' n : ℤ,
        collarH2ModeEnergy a (G.traceData.pullbackCoeff u k n) n) ≤
        ∑' k : κ, G.traceData.chartEnergy u k :=
      Summable.tsum_le_tsum (G.conormalFourier_subenergy_le u)
        (summable_finite_real _) (summable_finite_real _)
    _ ≤ ∑' k : κ,
        G.traceData.metricJacobianDerivativeConstant k ^ 2 * ‖u‖ ^ 2 :=
      Summable.tsum_le_tsum (G.traceData.curvedToProduct_energy_le u)
        (summable_finite_real _) (summable_finite_real _)
    _ = (∑' k : κ,
        G.traceData.metricJacobianDerivativeConstant k ^ 2) * ‖u‖ ^ 2 :=
      tsum_mul_right
    _ = G.traceData.globalEnergyConstant ^ 2 * ‖u‖ ^ 2 := by
      rw [FiniteCurvedProductCollarTraceData.globalEnergyConstant,
        Real.sq_sqrt]
      exact tsum_nonneg (fun _ => sq_nonneg _)

/-- The exact `CurvedProductCollarConormalData` required by the completed field-3 constructor.
It is derived from finite curved charts; its final global bound and outward reality are not
premises. -/
noncomputable def toFlatProductCollarH2Data :
    FlatProductCollarH2Data X κ where
  width := a
  width_pos := G.traceData.width_pos
  coeff := G.traceData.pullbackCoeff
  coeff_contDiff := G.pullbackCoeff_contDiff_two
  outward_reality := G.outward_reality
  energy_summable := G.conormalModeEnergy_summable
  energyConstant := G.traceData.globalEnergyConstant
  energyConstant_nonneg := G.traceData.globalEnergyConstant_nonneg
  energy_le := G.conormalEnergy_le

/-- The bounded real `H² -> H^(1/2)` conormal operator constructed from the finite curved atlas. -/
noncomputable def boundaryConormal : X →L[ℝ] B12 κ :=
  G.toFlatProductCollarH2Data.outwardConormal

@[simp] theorem boundaryConormal_apply_coeff (u : X) (p : κ × ℤ) :
    (G.boundaryConormal u).1 p =
      -deriv (G.traceData.pullbackCoeff u p.1 p.2) 0 := by
  exact G.toFlatProductCollarH2Data.outwardConormal_apply_coeff u p

theorem norm_boundaryConormal_le (u : X) :
    ‖G.boundaryConormal u‖ ≤
      G.toFlatProductCollarH2Data.operatorConstant * ‖u‖ :=
  G.toFlatProductCollarH2Data.norm_outwardConormal_le u

end FiniteCurvedProductCollarConormalData

/-! ## Actual invariant-completion consumer -/

section InvariantConsumer

open Bundle Manifold
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The finite-atlas constructor specialized to the exact curved-collar contract consumed by
the Paper-1-shaped completion map. -/
noncomputable def FiniteCurvedProductCollarConormalData.toCurvedProductCollarConormalData
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (G : FiniteCurvedProductCollarConormalData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a) :
    CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C :=
  G.toFlatProductCollarH2Data

/-- Field 3 on the actual invariant completion, now reduced only to the finite curved-chart
regularity and per-chart subenergy statements above. -/
noncomputable def invariantCompletedConormalOfFiniteCurvedProductCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (G : FiniteCurvedProductCollarConormalData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ] B12 κ :=
  paper1ConormalFieldOfProductCollar I μ b rho δ hE A C
    (G.toCurvedProductCollarConormalData I μ b rho δ hE A C)

/-- On every raw representative, the completed conormal is the negative inward-coordinate
derivative of the same pulled-back Fourier family used by the finite curved trace. -/
@[simp] theorem invariantCompletedConormalOfFiniteCurvedProductCollar_coe_coeff
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (C : CompactBoundaryCollar (M := M) I)
    {a : ℝ}
    (G : FiniteCurvedProductCollarConormalData
      (InvariantCompactCollarT I μ b rho δ hE A C) κ a)
    (u : InvariantWeakW22T I μ b rho δ hE A) (p : κ × ℤ) :
    ((invariantCompletedConormalOfFiniteCurvedProductCollar I μ b rho δ hE A C G
      (u : InvariantWeakW22Completion I μ b rho δ hE A)).1 p) =
      -deriv (G.traceData.pullbackCoeff
        (invariantCompactCollarRestriction I μ b rho δ hE A C u) p.1 p.2) 0 := by
  exact paper1ConormalFieldOfProductCollar_coe_coeff
    I μ b rho δ hE A C G.toFlatProductCollarH2Data u p

end InvariantConsumer

end SteklovLean.InvariantWeakW22ProductCollarConormal

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.outward_reality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.outward_reality

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.conormalEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.conormalEnergy_le

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.boundaryConormal_apply_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.boundaryConormal_apply_coeff

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.toCurvedProductCollarConormalData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.FiniteCurvedProductCollarConormalData.toCurvedProductCollarConormalData

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.invariantCompletedConormalOfFiniteCurvedProductCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.invariantCompletedConormalOfFiniteCurvedProductCollar

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.invariantCompletedConormalOfFiniteCurvedProductCollar_coe_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.invariantCompletedConormalOfFiniteCurvedProductCollar_coe_coeff

end AxiomCheck
