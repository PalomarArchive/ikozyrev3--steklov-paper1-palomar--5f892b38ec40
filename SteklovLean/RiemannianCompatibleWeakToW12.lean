module

public import SteklovLean.InvariantInteriorFirstWeak
public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.WeakW12

@[expose] public section

/-! # Forgetting the Hessian of an intrinsic compatible weak W22 carrier

The scalar and intrinsic covector of every invariant weak W22 representative
satisfy the weak first-order semantics in every physical chart.  Consequently
the intrinsic metric-compatible carrier, and then its canonical completion,
map continuously to the complete separated weak W12 space.  No immersion is
present in the construction.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleWeakToW12

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open WeakFirstChartSemantics WeakW12Quadratic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "Raw2" =>
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I mu b rho delta hE (C.fullAtlas I)
local notation "X2" => UniformSpace.Completion Raw2

include hrho hpos in
/-- Forgetting the Hessian retains the genuine weak first identity on every
physical chart. -/
theorem hasWeakDifferential (u : Raw2) :
    HasWeakDifferential I mu b (InvariantWeakW22T.raw I mu b u.1).fn
      (InvariantWeakW22T.raw I mu b u.1).gradient :=
  InvariantInteriorFirstWeak.hasWeakDifferential I mu b rho delta hE C u.1
    hrho.measurable hpos

/-- The raw first-order image consists of the same scalar and covector. -/
def rawToWeak (u : Raw2) : WeakW12Carrier.Carrier I mu b rho delta :=
  (show ↥(WeakW12Carrier.submodule I mu b rho delta) from
    ⟨((InvariantWeakW22T.raw I mu b u.1).fn,
        (InvariantWeakW22T.raw I mu b u.1).gradient),
      ⟨hasWeakDifferential I mu b C rho delta hE hrho hpos u,
        (InvariantWeakW22T.data I mu b u.1).value_mem,
        (InvariantWeakW22T.data I mu b u.1).gradient_mem⟩⟩)

theorem raw_rawToWeak (u : Raw2) :
    WeakW12Carrier.raw I mu b
      (rawToWeak I mu b C rho delta hE hrho hpos u) =
      ((InvariantWeakW22T.raw I mu b u.1).fn,
        (InvariantWeakW22T.raw I mu b u.1).gradient) := rfl

/-- Forgetting the Hessian is linear on raw compatible carriers. -/
def rawToWeakLinear : Raw2 →ₗ[ℝ] WeakW12Carrier.Carrier I mu b rho delta where
  toFun := rawToWeak I mu b C rho delta hE hrho hpos
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The W12 norm is bounded by the intrinsic W22 graph norm with constant
one. -/
theorem norm_rawToWeak_le (u : Raw2) :
    ‖rawToWeak I mu b C rho delta hE hrho hpos u‖ ≤ ‖u‖ := by
  rw [WeakW12Quadratic.norm_eq_energyNorm]
  change Real.sqrt
    (weakLpTerm (InvariantWeakW22T.raw I mu b u.1).fn
        (MS.mu0 I mu b rho delta) ^ 2 +
      weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I mu b u.1))
        (MS.mu1 I mu b rho delta) ^ 2) ≤ ‖u.1‖
  rw [norm_invariantWeakW22T]
  dsimp only [invariantWeakW22GraphNorm]
  have ha := weakLpTerm_nonneg (InvariantWeakW22T.raw I mu b u.1).fn
    (MS.mu0 I mu b rho delta)
  have hb := weakLpTerm_nonneg
    (invariantGradientNorm I (InvariantWeakW22T.raw I mu b u.1))
    (MS.mu1 I mu b rho delta)
  have hc := weakLpTerm_nonneg
    (invariantHessianNorm I hE (InvariantWeakW22T.raw I mu b u.1))
    (MS.mu2 I mu b rho delta)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

/-- The raw forgetful map is continuous with operator norm at most one. -/
def rawToWeakCLM : Raw2 →L[ℝ] WeakW12Carrier.Carrier I mu b rho delta :=
  (rawToWeakLinear I mu b C rho delta hE hrho hpos).mkContinuous 1
    (fun u ↦ by
      change ‖rawToWeak I mu b C rho delta hE hrho hpos u‖ ≤ (1 : ℝ) * ‖u‖
      rw [one_mul]
      exact norm_rawToWeak_le I mu b C rho delta hE hrho hpos u)

/-- The intrinsic compatible W22 completion maps continuously into the full
separated weak W12 space. -/
def toWeak : X2 →L[ℝ] WeakW12.Space I mu b rho delta := by
  let := WeakW12.completeSpace I mu b (δ := delta) hrho hpos
  exact ((SeparationQuotient.mkCLM ℝ _).comp
    (rawToWeakCLM I mu b C rho delta hE hrho hpos)).fromCompletion

theorem toWeak_coe (u : Raw2) :
    toWeak I mu b C rho delta hE hrho hpos (u : X2) =
      SeparationQuotient.mk
        (rawToWeak I mu b C rho delta hE hrho hpos u) := by
  let := WeakW12.completeSpace I mu b (δ := delta) hrho hpos
  exact ContinuousLinearMap.fromCompletion_apply_coe _ u

theorem norm_toWeak_le (x : X2) :
    ‖toWeak I mu b C rho delta hE hrho hpos x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [toWeak_coe, SeparationQuotient.norm_mk,
      UniformSpace.Completion.norm_coe]
    exact norm_rawToWeak_le I mu b C rho delta hE hrho hpos u

/-- The scalar weighted `L²` class of a completed intrinsic `W²,²`
element, obtained through its canonical weak `W¹,²` reading. -/
def valueToW02 : X2 →L[ℝ] W02 I mu b rho delta :=
  (WeakW12.scalar I mu b).comp
    (toWeak I mu b C rho delta hE hrho hpos)

/-- On a raw compatible representative the completed scalar reading is its
stored value slot. -/
theorem valueToW02_coe (u : Raw2) :
    valueToW02 I mu b C rho delta hE hrho hpos (u : X2) =
      (InvariantWeakW22T.data I mu b u.1).value_mem.toLp _ := by
  rw [valueToW02, ContinuousLinearMap.comp_apply, toWeak_coe]
  rfl

/-- The chosen `L²` representative agrees almost everywhere with the raw
scalar slot. -/
theorem valueToW02_coe_ae (u : Raw2) :
    ((show Lp ℝ 2 (MS.mu0 I mu b rho delta) from
      valueToW02 I mu b C rho delta hE hrho hpos (u : X2)) : M → ℝ)
      =ᵐ[MS.mu0 I mu b rho delta]
        (InvariantWeakW22T.raw I mu b u.1).fn := by
  rw [valueToW02_coe]
  exact (InvariantWeakW22T.data I mu b u.1).value_mem.coeFn_toLp

end SteklovLean.RiemannianCompatibleWeakToW12

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianCompatibleWeakToW12.hasWeakDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakToW12.hasWeakDifferential

/-- info: 'SteklovLean.RiemannianCompatibleWeakToW12.toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakToW12.toWeak

/-- info: 'SteklovLean.RiemannianCompatibleWeakToW12.norm_toWeak_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakToW12.norm_toWeak_le

/-- info: 'SteklovLean.RiemannianCompatibleWeakToW12.valueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakToW12.valueToW02

/-- info: 'SteklovLean.RiemannianCompatibleWeakToW12.valueToW02_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleWeakToW12.valueToW02_coe_ae
