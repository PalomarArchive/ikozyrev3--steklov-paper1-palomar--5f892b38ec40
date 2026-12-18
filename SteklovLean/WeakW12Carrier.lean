module

public import SteklovLean.WeakFirstChartSemantics
public import SteklovLean.InvariantWeakNormComparison

@[expose] public section

/-! # The full finite weighted first-order weak graph

The two entries are the original scalar and its intrinsic weak differential.
Weak identities are required in every chart and only first-order finite energy
is required. There is no immersion, selected atlas, second derivative or smooth
approximation premise. This module constructs the linear graph; its norm and
closedness are separate analytic steps.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Carrier

open WeakFirstChartSemantics GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Only the scalar and a covector field occur in the algebraic carrier. -/
abbrev Raw := (M → ℝ) × (∀ p : M, TangentSpace I p →L[ℝ] ℝ)

/-- Full first-order weak membership and the two original weighted energies. -/
structure Data (rho : M → ℝ) (δ : ℝ) (u : Raw (M := M) I) : Prop where
  weak : HasWeakDifferential I μ b u.1 u.2
  value_mem : MemLp u.1 2 (MS.mu0 I μ b rho δ)
  gradient_mem : MemLp (fun p ↦ ‖u.2 p‖) 2 (MS.mu1 I μ b rho δ)

/-- Zero belongs to the full first-order graph. -/
theorem Data.zero (rho : M → ℝ) (δ : ℝ) : Data I μ b rho δ 0 := by
  refine ⟨HasWeakDifferential.zero I μ b, MemLp.zero, ?_⟩
  have he : (fun p ↦ ‖(0 : Raw (M := M) I).2 p‖) = (0 : M → ℝ) :=
    funext fun p ↦ (norm_zero (E := TangentSpace I p →L[ℝ] ℝ))
  rw [he]
  exact MemLp.zero

/-- The full finite weak graph is closed under addition. Measurability of the
sum's intrinsic norm is derived from its weak identities. -/
theorem Data.add {rho : M → ℝ} {δ : ℝ} {u v : Raw (M := M) I}
    (hu : Data I μ b rho δ u) (hv : Data I μ b rho δ v) : Data I μ b rho δ (u + v) := by
  have hw := hu.weak.add I μ b hv.weak
  refine ⟨hw, hu.value_mem.add hv.value_mem, ?_⟩
  apply (hu.gradient_mem.add hv.gradient_mem).of_le
    (hw.norm_measurable I μ b (Pointwise.wt rho (2 * δ + 2)))
  filter_upwards [] with p
  change ‖‖u.2 p + v.2 p‖‖ ≤ ‖‖u.2 p‖ + ‖v.2 p‖‖
  rw [Real.norm_of_nonneg (norm_nonneg (u.2 p + v.2 p)),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg (u.2 p)) (norm_nonneg (v.2 p)))]
  exact norm_add_le (u.2 p) (v.2 p)

/-- Real scalar multiplication preserves weak membership and both finite slots. -/
theorem Data.smul {rho : M → ℝ} {δ : ℝ} {u : Raw (M := M) I}
    (hu : Data I μ b rho δ u) (a : ℝ) : Data I μ b rho δ (a • u) := by
  refine ⟨hu.weak.smul I μ b a, hu.value_mem.const_smul a, ?_⟩
  have he : (fun p ↦ ‖(a • u).2 p‖) = fun p ↦ |a| * ‖u.2 p‖ := by
    funext p
    exact MS.dual_norm_smul I p a (u.2 p)
  rw [he]
  exact hu.gradient_mem.const_mul |a|

/-- The full graph is a genuine linear subspace of scalar/covector pairs. -/
def submodule (rho : M → ℝ) (δ : ℝ) : Submodule ℝ (Raw (M := M) I) where
  carrier := {u | Data I μ b rho δ u}
  zero_mem' := Data.zero I μ b rho δ
  add_mem' := fun hu hv ↦ hu.add I μ b hv
  smul_mem' := fun a _ hu ↦ hu.smul I μ b a

/-- This wrapper prevents the ambient function-space uniformity from being
mistaken for the weak graph topology when the energy seminorm is installed. -/
def Carrier (rho : M → ℝ) (δ : ℝ) := ↥(submodule I μ b rho δ)

instance (rho : M → ℝ) (δ : ℝ) : AddCommGroup (Carrier I μ b rho δ) :=
  inferInstanceAs (AddCommGroup ↥(submodule I μ b rho δ))
instance (rho : M → ℝ) (δ : ℝ) : Module ℝ (Carrier I μ b rho δ) :=
  inferInstanceAs (Module ℝ ↥(submodule I μ b rho δ))

/-- The original scalar and intrinsic differential, without a chosen smooth representative. -/
def raw {rho : M → ℝ} {δ : ℝ} (u : Carrier I μ b rho δ) : Raw (M := M) I :=
  (show ↥(submodule I μ b rho δ) from u).val

/-- Membership carries precisely the first-order weak and finite-energy conditions. -/
theorem data {rho : M → ℝ} {δ : ℝ} (u : Carrier I μ b rho δ) :
    Data I μ b rho δ (raw I μ b u) := (show ↥(submodule I μ b rho δ) from u).property

@[simp] theorem raw_zero (rho : M → ℝ) (δ : ℝ) :
    raw I μ b (0 : Carrier I μ b rho δ) = 0 := rfl
@[simp] theorem raw_add {rho : M → ℝ} {δ : ℝ} (u v : Carrier I μ b rho δ) :
    raw I μ b (u + v) = raw I μ b u + raw I μ b v := rfl
@[simp] theorem raw_smul {rho : M → ℝ} {δ : ℝ} (a : ℝ) (u : Carrier I μ b rho δ) :
    raw I μ b (a • u) = a • raw I μ b u := rfl
@[simp] theorem raw_sub {rho : M → ℝ} {δ : ℝ} (u v : Carrier I μ b rho δ) :
    raw I μ b (u - v) = raw I μ b u - raw I μ b v := rfl

/-- On the full first-order graph, a scalar weighted class determines the
actual covector field. There is no independent derivative slot in the quotient. -/
theorem gradient_unique {rho : M → ℝ} {δ : ℝ}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (u v : Carrier I μ b rho δ)
    (h : (raw I μ b u).1 =ᵐ[MS.mu0 I μ b rho δ] (raw I μ b v).1) :
    ∀ᵐ p ∂MS.mu1 I μ b rho δ, (raw I μ b u).2 p = (raw I μ b v).2 p :=
  (data I μ b u).weak.gradient_unique I μ b (data I μ b v).weak
    hrho hpos (2 * δ) h (Pointwise.wt rho (2 * δ + 2))

end SteklovLean.WeakW12Carrier

/-- info: 'SteklovLean.WeakW12Carrier.Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.Data

/-- info: 'SteklovLean.WeakW12Carrier.Data.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.Data.zero

/-- info: 'SteklovLean.WeakW12Carrier.Data.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.Data.add

/-- info: 'SteklovLean.WeakW12Carrier.Data.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.Data.smul

/-- info: 'SteklovLean.WeakW12Carrier.submodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.submodule

/-- info: 'SteklovLean.WeakW12Carrier.Carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.Carrier

/-- info: 'SteklovLean.WeakW12Carrier.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.raw

/-- info: 'SteklovLean.WeakW12Carrier.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.data

/-- info: 'SteklovLean.WeakW12Carrier.raw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.raw_zero

/-- info: 'SteklovLean.WeakW12Carrier.raw_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.raw_add

/-- info: 'SteklovLean.WeakW12Carrier.raw_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.raw_smul

/-- info: 'SteklovLean.WeakW12Carrier.raw_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.raw_sub

/-- info: 'SteklovLean.WeakW12Carrier.gradient_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Carrier.gradient_unique
