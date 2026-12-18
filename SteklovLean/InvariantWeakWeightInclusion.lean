module

public import SteklovLean.CompatibleQuadraticHilbert
public import SteklovLean.WeightedLp

@[expose] public section

/-! # Monotone inclusion of the original invariant weak weighted carriers

For rho >= 1 and delta <= tau, the SAME scalar, covector, Hessian and chart
coefficients at weight tau define a weak field at weight delta. The weak
second-derivative and induced Levi-Civita equations are retained. Both the
auxiliary graph norm and the actual quadratic norm decrease.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantWeakWeightInclusion

open GenuineWeakW22 InvariantWeakW22 InvariantWeakNormComparison
open LeviCompatibleWeakW22 ImmersionCoordinates

/-- All powers of a radius at least one are monotone in the exponent. -/
theorem weightedMeasure_mono {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (rho : α → ℝ) (hρ : ∀ p, 1 ≤ rho p)
    {s t : ℝ} (hst : s ≤ t) :
    ν.withDensity (Pointwise.wt rho s) ≤ ν.withDensity (Pointwise.wt rho t) := by
  apply withDensity_mono
  exact Eventually.of_forall fun p ↦ ENNReal.rpow_le_rpow_of_exponent_le
    (by simpa using ENNReal.ofReal_le_ofReal (hρ p)) hst

/-- A finite scalar L2 slot decreases when its measure decreases. -/
theorem weakLpTerm_mono {α : Type*} [MeasurableSpace α]
    {ν ν' : Measure α} (hν : ν ≤ ν') {f : α → ℝ} (hf : MemLp f 2 ν') :
    weakLpTerm f ν ≤ weakLpTerm f ν' :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hν)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ τ : ℝ)
  (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
  (hρ : ∀ p, 1 ≤ rho p) (hδ : δ ≤ τ)

omit [T2Space M] in
include hρ hδ in
/-- The paper's value measure is monotone in the weight. -/
theorem mu0_le : MS.mu0 I μ b rho δ ≤ MS.mu0 I μ b rho τ :=
  weightedMeasure_mono _ rho hρ (by linarith)

omit [T2Space M] in
include hρ hδ in
/-- The same order holds for the first-derivative measure. -/
theorem mu1_le : MS.mu1 I μ b rho δ ≤ MS.mu1 I μ b rho τ :=
  weightedMeasure_mono _ rho hρ (by linarith)

omit [T2Space M] in
include hρ hδ in
/-- The same order holds for the second-derivative measure. -/
theorem mu2_le : MS.mu2 I μ b rho δ ≤ MS.mu2 I μ b rho τ :=
  weightedMeasure_mono _ rho hρ (by linarith)

omit [T2Space M] in
include hρ hδ in
/-- The literal weak representative satisfies every original weak-data field
at the smaller weight; only the measures change. -/
theorem data_mono (u : WeakW22Raw I A)
    (hu : InvariantWeakW22Data I μ b rho τ hE A u) :
    InvariantWeakW22Data I μ b rho δ hE A u := by
  have h0 := mu0_le I μ b rho δ τ hρ hδ
  have h1 := mu1_le I μ b rho δ τ hρ hδ
  have h2 := mu2_le I μ b rho δ τ hρ hδ
  exact {
    gradient_coeff_measurable := fun n i ↦
      (hu.gradient_coeff_measurable n i).mono_measure (Measure.restrict_mono_measure h1 _)
    hessian_coeff_measurable := fun n i j ↦
      (hu.hessian_coeff_measurable n i j).mono_measure (Measure.restrict_mono_measure h2 _)
    gradient_chart_reading := fun n ↦
      (ae_mono (Measure.restrict_mono_measure h1 _)) (hu.gradient_chart_reading n)
    hessian_chart_reading := fun n ↦
      (ae_mono (Measure.restrict_mono_measure h2 _)) (hu.hessian_chart_reading n)
    hessian_symmetric := hu.hessian_symmetric
    weak_reading := hu.weak_reading
    value_mem := hu.value_mem.mono_measure h0
    gradient_mem := hu.gradient_mem.mono_measure h1
    hessian_mem := hu.hessian_mem.mono_measure h2 }

/-- Change only the weight of an invariant weak representative. -/
def invariant : InvariantWeakW22T I μ b rho τ hE A →ₗ[ℝ]
    InvariantWeakW22T I μ b rho δ hE A where
  toFun u := ⟨InvariantWeakW22T.raw I μ b u,
    data_mono I μ b rho δ τ hE A hρ hδ _ (InvariantWeakW22T.data I μ b u)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion preserves the whole raw field, including all derivative slots. -/
theorem raw_invariant (u : InvariantWeakW22T I μ b rho τ hE A) :
    InvariantWeakW22T.raw I μ b (invariant I μ b rho δ τ hE A hρ hδ u) =
      InvariantWeakW22T.raw I μ b u := rfl

/-- The induced Levi-Civita compatibility equation survives the same transfer. -/
def raw : CompatibleWeakW22 I b F A μ rho τ hE →ₗ[ℝ]
    CompatibleWeakW22 I b F A μ rho δ hE where
  toFun u := ⟨invariant I μ b rho δ τ hE A hρ hδ u.1, fun n ↦
    (ae_mono (Measure.restrict_mono_measure
      (mu2_le I μ b rho δ τ hρ hδ) _)) (u.2 n)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The compatible inclusion retains exactly the original raw field. -/
theorem raw_reading (u : CompatibleWeakW22 I b F A μ rho τ hE) :
    InvariantWeakW22T.raw I μ b (raw I μ b F rho δ τ hE A hρ hδ u).1 =
      InvariantWeakW22T.raw I μ b u.1 := rfl

include hρ hδ in
/-- All three finite L2 slots decrease separately. -/
theorem slots_le (u : InvariantWeakW22T I μ b rho τ hE A) :
    let r := InvariantWeakW22T.raw I μ b u
    weakLpTerm r.fn (MS.mu0 I μ b rho δ) ≤ weakLpTerm r.fn (MS.mu0 I μ b rho τ) ∧
    weakLpTerm (invariantGradientNorm I r) (MS.mu1 I μ b rho δ) ≤
      weakLpTerm (invariantGradientNorm I r) (MS.mu1 I μ b rho τ) ∧
    weakLpTerm (invariantHessianNorm I hE r) (MS.mu2 I μ b rho δ) ≤
      weakLpTerm (invariantHessianNorm I hE r) (MS.mu2 I μ b rho τ) := by
  exact ⟨weakLpTerm_mono (mu0_le I μ b rho δ τ hρ hδ) (InvariantWeakW22T.data I μ b u).value_mem,
    weakLpTerm_mono (mu1_le I μ b rho δ τ hρ hδ) (InvariantWeakW22T.data I μ b u).gradient_mem,
    weakLpTerm_mono (mu2_le I μ b rho δ τ hρ hδ) (InvariantWeakW22T.data I μ b u).hessian_mem⟩

/-- The original auxiliary graph norm is contractive under the inclusion. -/
theorem norm_raw_le (u : CompatibleWeakW22 I b F A μ rho τ hE) :
    ‖raw I μ b F rho δ τ hE A hρ hδ u‖ ≤ ‖u‖ := by
  obtain ⟨h0, h1, h2⟩ := slots_le I μ b rho δ τ hE A hρ hδ u.1
  exact add_le_add (add_le_add h0 h1) h2

/-- The exact quadratic article norm is also contractive. -/
theorem quadratic_norm_raw_le (u : CompatibleWeakW22 I b F A μ rho τ hE) :
    quadraticWeakNorm I μ b (raw I μ b F rho δ τ hE A hρ hδ u).1 ≤
      quadraticWeakNorm I μ b u.1 := by
  obtain ⟨h0, h1, h2⟩ := slots_le I μ b rho δ τ hE A hρ hδ u.1
  apply Real.sqrt_le_sqrt
  exact add_le_add (add_le_add
    ((sq_le_sq₀ (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)).mpr h0)
    ((sq_le_sq₀ (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)).mpr h1))
    ((sq_le_sq₀ (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)).mpr h2)

/-- Bounded inclusion of the original compatible weak graph carriers. -/
def rawCLM : CompatibleWeakW22 I b F A μ rho τ hE →L[ℝ]
    CompatibleWeakW22 I b F A μ rho δ hE :=
  (raw I μ b F rho δ τ hE A hρ hδ).mkContinuous 1
    (fun u ↦ by simpa using norm_raw_le I μ b F rho δ τ hE A hρ hδ u)

/-- Weight inclusion with equal weights is the identity on representatives. -/
theorem raw_self (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    raw I μ b F rho δ δ hE A hρ le_rfl u = u := rfl

/-- Successive inclusions preserve exactly the same representative. -/
theorem raw_comp (σ : ℝ) (hτσ : τ ≤ σ)
    (u : CompatibleWeakW22 I b F A μ rho σ hE) :
    raw I μ b F rho δ τ hE A hρ hδ
      (raw I μ b F rho τ σ hE A hρ hτσ u) =
        raw I μ b F rho δ σ hE A hρ (hδ.trans hτσ) u := rfl

end SteklovLean.InvariantWeakWeightInclusion

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.weightedMeasure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.weightedMeasure_mono

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.weakLpTerm_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.weakLpTerm_mono

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.mu0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.mu0_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.mu1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.mu1_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.mu2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.mu2_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.data_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.data_mono

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.invariant

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.raw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.raw_invariant

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.raw

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.raw_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.raw_reading

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.slots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.slots_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.norm_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.norm_raw_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.quadratic_norm_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.quadratic_norm_raw_le

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.rawCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.rawCLM

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.raw_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.raw_self

/-- info: 'SteklovLean.InvariantWeakWeightInclusion.raw_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakWeightInclusion.raw_comp
