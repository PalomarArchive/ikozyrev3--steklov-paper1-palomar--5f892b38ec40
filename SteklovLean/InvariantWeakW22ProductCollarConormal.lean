module

public import SteklovLean.FlatCollarConormalOperator
public import SteklovLean.InvariantWeakW22CompactCollarTrace

@[expose] public section

/-!
# Completed conormal from explicit curved-to-product collar data

This module composes the constructed flat outward-conormal operator with the already proved
restriction from the invariant weak W22 carrier to a compact boundary collar, then extends it to
the separated completion.  The remaining input is exactly the curved collar pullback: Fourier
coefficients, regularity/reality, and the Jacobian/norm comparison with the intrinsic collar norm.
-/

open Bundle Manifold MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.InvariantWeakW22ProductCollarConormal

open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakW22CollarRestriction
open SteklovLean.InvariantWeakW22CompactCollarTrace
open SteklovLean.FlatCollarConormal
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- The explicit remaining curved-collar contract.  It is not a conormal operator: its fields are
the product-collar coefficient pullback, C2/reality facts, and the Fourier-energy comparison with
the localized invariant W22 norm. -/
abbrev CurvedProductCollarConormalData
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :=
  FlatProductCollarH2Data
    (InvariantCompactCollarT I μ b rho δ hE A C) κ

/-- The local curved-collar conormal is constructed by the flat Fourier theorem, not supplied. -/
noncomputable def localConormal
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (P : CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C) :
    InvariantCompactCollarT I μ b rho δ hE A C →L[ℝ] B12 κ :=
  P.outwardConormal

/-- Restriction to the actual compact collar, followed by the constructed flat-model conormal. -/
noncomputable def conormalExtensionData
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (P : CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C) :
    LocalCompactCollarTraceData
      (InvariantWeakW22T I μ b rho δ hE A)
      (InvariantCompactCollarT I μ b rho δ hE A C) (B12 κ) where
  restriction := (invariantCompactCollarRestriction I μ b rho δ hE A C).toLinearMap
  restrictionConstant := 1
  restrictionConstant_nonneg := zero_le_one
  restriction_bound := fun u => by
    change ‖invariantCompactCollarRestriction I μ b rho δ hE A C u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using
      norm_invariantCompactCollarRestriction_le I μ b rho δ hE A C u
  localTrace := P.outwardConormal

/-- Paper-1-shaped field 3 on the concrete invariant completion, conditional only on the explicit
curved product-collar data above. -/
noncomputable def paper1ConormalFieldOfProductCollar
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (P : CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C) :
    InvariantWeakW22Completion I μ b rho δ hE A →L[ℝ] B12 κ :=
  (conormalExtensionData I μ b rho δ hE A C P).completedTrace

/-- On every raw representative, the completed field is literally compact-collar restriction
followed by the oriented coefficient rule -d/dt at t=0. -/
@[simp] theorem paper1ConormalFieldOfProductCollar_coe_coeff
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (P : CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C)
    (u : InvariantWeakW22T I μ b rho δ hE A) (p : κ × ℤ) :
    ((paper1ConormalFieldOfProductCollar I μ b rho δ hE A C P
      (u : InvariantWeakW22Completion I μ b rho δ hE A)).1 p) =
      -deriv (P.coeff (invariantCompactCollarRestriction I μ b rho δ hE A C u)
        p.1 p.2) 0 := by
  rw [paper1ConormalFieldOfProductCollar,
    LocalCompactCollarTraceData.completedTrace_coe]
  exact P.outwardConormal_apply_coeff
    (invariantCompactCollarRestriction I μ b rho δ hE A C u) p

/-- The global completion inherits the explicit product-collar operator bound. -/
theorem norm_paper1ConormalFieldOfProductCollar_le
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : GenuineWeakW22.WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (P : CurvedProductCollarConormalData I μ b (κ := κ) rho δ hE A C)
    (u : InvariantWeakW22Completion I μ b rho δ hE A) :
    ‖paper1ConormalFieldOfProductCollar I μ b rho δ hE A C P u‖ ≤
      ‖P.outwardConormal‖ * ‖u‖ := by
  simpa only [paper1ConormalFieldOfProductCollar, conormalExtensionData, mul_one] using
    LocalCompactCollarTraceData.norm_completedTrace_le
      (conormalExtensionData I μ b rho δ hE A C P) u

end SteklovLean.InvariantWeakW22ProductCollarConormal

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.paper1ConormalFieldOfProductCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.paper1ConormalFieldOfProductCollar

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.paper1ConormalFieldOfProductCollar_coe_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.paper1ConormalFieldOfProductCollar_coe_coeff

/-- info: 'SteklovLean.InvariantWeakW22ProductCollarConormal.norm_paper1ConormalFieldOfProductCollar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22ProductCollarConormal.norm_paper1ConormalFieldOfProductCollar_le

end AxiomCheck
