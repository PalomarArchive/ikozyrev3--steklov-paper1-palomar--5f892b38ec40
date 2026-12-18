module

public import SteklovLean.CompatibleInteriorTargetWeak
public import SteklovLean.CompatibleWeakLaplacian
public import SteklovLean.WeakW12

@[expose] public section

/-! # The original compatible second-order space inside full weak W12
The map keeps the original scalar and intrinsic covector. Weak identities in
every chart are derived from the compatible second-order graph, not assumed.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleWeakToW12
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakFirstChartSemantics WeakW12Quadratic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "Raw2" => CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE
local notation "X2" => UniformSpace.Completion Raw2

include hrho hpos in
/-- Forgetting the Hessian retains the genuine weak first identity on every chart. -/
theorem hasWeakDifferential (u : Raw2) :
    HasWeakDifferential I μ b (InvariantWeakW22T.raw I μ b u.1).fn
      (InvariantWeakW22T.raw I μ b u.1).gradient := by
  intro c i
  have h := CompatibleInteriorTargetWeak.weak_second_on_chart I μ b F rho δ hE C c u
    hrho.measurable hpos i 0
  exact ⟨h.1.1, fun K hK hKU ↦ ⟨(h.2 K hK hKU).1, (h.2 K hK hKU).2.1⟩⟩

/-- The raw first-order image consists of the same scalar and covector. -/
def rawToWeak (u : Raw2) : WeakW12Carrier.Carrier I μ b rho δ :=
  (show ↥(WeakW12Carrier.submodule I μ b rho δ) from
    ⟨((InvariantWeakW22T.raw I μ b u.1).fn, (InvariantWeakW22T.raw I μ b u.1).gradient),
      ⟨hasWeakDifferential I μ b C F rho δ hE hrho hpos u,
        (InvariantWeakW22T.data I μ b u.1).value_mem,
        (InvariantWeakW22T.data I μ b u.1).gradient_mem⟩⟩)

theorem raw_rawToWeak (u : Raw2) :
    WeakW12Carrier.raw I μ b (rawToWeak I μ b C F rho δ hE hrho hpos u) =
      ((InvariantWeakW22T.raw I μ b u.1).fn, (InvariantWeakW22T.raw I μ b u.1).gradient) := rfl

def rawToWeakLinear : Raw2 →ₗ[ℝ] WeakW12Carrier.Carrier I μ b rho δ where
  toFun := rawToWeak I μ b C F rho δ hE hrho hpos
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The original first-order quadratic norm is bounded by the existing
second-order graph norm, with no norm-comparison package as a premise. -/
theorem norm_rawToWeak_le (u : Raw2) :
    ‖rawToWeak I μ b C F rho δ hE hrho hpos u‖ ≤ ‖u‖ := by
  rw [norm_eq_energyNorm]
  change Real.sqrt
    (weakLpTerm (InvariantWeakW22T.raw I μ b u.1).fn (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.1)) (MS.mu1 I μ b rho δ) ^ 2) ≤ ‖u.1‖
  rw [norm_invariantWeakW22T]
  dsimp only [invariantWeakW22GraphNorm]
  have ha := weakLpTerm_nonneg (InvariantWeakW22T.raw I μ b u.1).fn (MS.mu0 I μ b rho δ)
  have hb := weakLpTerm_nonneg (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.1)) (MS.mu1 I μ b rho δ)
  have hc := weakLpTerm_nonneg (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u.1)) (MS.mu2 I μ b rho δ)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

def rawToWeakCLM : Raw2 →L[ℝ] WeakW12Carrier.Carrier I μ b rho δ :=
  (rawToWeakLinear I μ b C F rho δ hE hrho hpos).mkContinuous 1 (fun u ↦ by
    change ‖rawToWeak I μ b C F rho δ hE hrho hpos u‖ ≤ (1 : ℝ) * ‖u‖
    rw [one_mul]
    exact norm_rawToWeak_le I μ b C F rho δ hE hrho hpos u)

/-- The original compatible completion maps into the entire first-order weak space. -/
def toWeak : X2 →L[ℝ] WeakW12.Space I μ b rho δ := by
  let := WeakW12.completeSpace I μ b (δ := δ) hrho hpos
  exact ((SeparationQuotient.mkCLM ℝ _).comp (rawToWeakCLM I μ b C F rho δ hE hrho hpos)).fromCompletion

theorem toWeak_coe (u : Raw2) :
    toWeak I μ b C F rho δ hE hrho hpos (u : X2) =
      SeparationQuotient.mk (rawToWeak I μ b C F rho δ hE hrho hpos u) := by
  let := WeakW12.completeSpace I μ b (δ := δ) hrho hpos
  exact ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- The weak inclusion preserves the very scalar used by the original Laplacian carrier. -/
theorem scalar_toWeak (x : X2) :
    WeakW12.scalar I μ b (toWeak I μ b C F rho δ hE hrho hpos x) =
      CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [toWeak_coe, CompatibleWeakLaplacian.completedValueToW02_coe]
    rfl

/-- No second-order elements are identified by forgetting their second slot:
the compatible source was already faithful to its scalar. -/
theorem toWeak_injective : Injective (toWeak I μ b C F rho δ hE hrho hpos) := by
  intro x y h
  apply CompatibleWeakLaplacian.completedValueToW02_injective I μ b C F rho δ hE hrho hpos
  rw [← scalar_toWeak I μ b C F rho δ hE hrho hpos x,
    ← scalar_toWeak I μ b C F rho δ hE hrho hpos y, h]

theorem norm_toWeak_le (x : X2) : ‖toWeak I μ b C F rho δ hE hrho hpos x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [toWeak_coe, SeparationQuotient.norm_mk, UniformSpace.Completion.norm_coe]
    exact norm_rawToWeak_le I μ b C F rho δ hE hrho hpos u

end SteklovLean.CompatibleWeakToW12

/-- info: 'SteklovLean.CompatibleWeakToW12.hasWeakDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.hasWeakDifferential

/-- info: 'SteklovLean.CompatibleWeakToW12.rawToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.rawToWeak

/-- info: 'SteklovLean.CompatibleWeakToW12.raw_rawToWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.raw_rawToWeak

/-- info: 'SteklovLean.CompatibleWeakToW12.rawToWeakLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.rawToWeakLinear

/-- info: 'SteklovLean.CompatibleWeakToW12.norm_rawToWeak_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.norm_rawToWeak_le

/-- info: 'SteklovLean.CompatibleWeakToW12.rawToWeakCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.rawToWeakCLM

/-- info: 'SteklovLean.CompatibleWeakToW12.toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.toWeak

/-- info: 'SteklovLean.CompatibleWeakToW12.toWeak_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.toWeak_coe

/-- info: 'SteklovLean.CompatibleWeakToW12.scalar_toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.scalar_toWeak

/-- info: 'SteklovLean.CompatibleWeakToW12.toWeak_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.toWeak_injective

/-- info: 'SteklovLean.CompatibleWeakToW12.norm_toWeak_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakToW12.norm_toWeak_le
