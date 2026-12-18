module

public import SteklovLean.RobinEnergyTestLocalL2
public import SteklovLean.RobinBoundaryResponse

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyLocalReading

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A family of actual bounded compact physical scalar readings. -/
abbrev Family := ∀ K : {K : Set M // IsCompact K},
  RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K.val)

/-- Readings agree with the original compact C2 tests, not arbitrary maps. -/
def OnTests (T : Family I μ ν) : Prop :=
  ∀ K (u : RobinEnergySeminorm.Test I μ ν), T K (u : RobinEnergyCompletion.Space I μ ν) =
    RobinEnergyTestLocalL2.reading I μ ν K.val K.property u

/-- The SAME physical scalar represents the specified completion element
under every compact reading. This equality is retained through regularity. -/
def Reads (T : Family I μ ν) (w : RobinEnergyCompletion.Space I μ ν) (f : M → ℝ) : Prop :=
  ∀ K, f =ᵐ[μ.restrict K.val] (T K w : M → ℝ)

omit [T2Space M] in
/-- Exact physical mass of the retained representative, before estimation. -/
theorem integral_sq_eq (T : Family I μ ν) (w : RobinEnergyCompletion.Space I μ ν)
    (f : M → ℝ) (hread : Reads I μ ν T w f) (K : {K : Set M // IsCompact K}) :
    (∫ p in K.val, (f p)^2 ∂μ) = ‖T K w‖^2 := by
  rw [Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp (T K w))]
  exact integral_congr_ae ((hread K).mono fun p hp ↦ congrArg (fun x : ℝ ↦ x^2) hp)

omit [T2Space M] in
/-- Compact physical scalar mass is bounded by the canonical energy norm
using exactly the same representative, with a fixed operator norm constant. -/
theorem integral_sq_le (T : Family I μ ν) (w : RobinEnergyCompletion.Space I μ ν)
    (f : M → ℝ) (hread : Reads I μ ν T w f) (K : {K : Set M // IsCompact K}) :
    (∫ p in K.val, (f p)^2 ∂μ) ≤ ‖T K‖^2 * ‖w‖^2 := by
  rw [integral_sq_eq I μ ν T w f hread K, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T K).le_opNorm w) 2

omit [T2Space M] in
/-- For the genuine Robin solution the same physical compact mass is
controlled by the L2 load. Contractivity is proved, not an extra hypothesis. -/
theorem solution_integral_sq_le (T : Family I μ ν) (ρ : Lp ℝ 2 ν) (f : M → ℝ)
    (hread : Reads I μ ν T (RobinBoundaryResponse.solution I μ ν ρ) f)
    (K : {K : Set M // IsCompact K}) :
    (∫ p in K.val, (f p)^2 ∂μ) ≤ ‖T K‖^2 * ‖ρ‖^2 := by
  apply (integral_sq_le I μ ν T _ f hread K).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ‖RobinBoundaryResponse.solution I μ ν‖ * ‖ρ‖ :=
      (RobinBoundaryResponse.solution I μ ν).le_opNorm ρ
    _ ≤ 1 * ‖ρ‖ := mul_le_mul_of_nonneg_right
      (RobinBoundaryResponse.norm_solution_le I μ ν) (norm_nonneg ρ)
    _ = _ := one_mul _

end SteklovLean.RobinEnergyLocalReading

/-- info: 'SteklovLean.RobinEnergyLocalReading.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.Family

/-- info: 'SteklovLean.RobinEnergyLocalReading.OnTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.OnTests

/-- info: 'SteklovLean.RobinEnergyLocalReading.Reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.Reads

/-- info: 'SteklovLean.RobinEnergyLocalReading.integral_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.integral_sq_eq

/-- info: 'SteklovLean.RobinEnergyLocalReading.integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.integral_sq_le

/-- info: 'SteklovLean.RobinEnergyLocalReading.solution_integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalReading.solution_integral_sq_le
