module

public import SteklovLean.RobinEnergyCompletion

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyTestLocalL2
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem memLp {K : Set M} (hK : IsCompact K) (u : Test I μ ν) :
    MemLp (fn I μ ν u) 2 (μ.restrict K) :=
  (memLp_two_iff_integrable_sq_norm (regular I μ ν u).continuous.aestronglyMeasurable).2
    (((regular I μ ν u).continuous.norm.pow 2).continuousOn.integrableOn_compact hK)

/-- The original scalar test, read as its actual local L2 equivalence class. -/
def reading (K : Set M) (hK : IsCompact K) : Test I μ ν →ₗ[ℝ] Lp ℝ 2 (μ.restrict K) where
  toFun u := (memLp I μ ν hK u).toLp (fn I μ ν u)
  map_add' u v := MemLp.toLp_add (memLp I μ ν hK u) (memLp I μ ν hK v)
  map_smul' c u := MemLp.toLp_const_smul c (memLp I μ ν hK u)

theorem reading_ae (K : Set M) (hK : IsCompact K) (u : Test I μ ν) :
    reading I μ ν K hK u =ᵐ[μ.restrict K] fn I μ ν u := (memLp I μ ν hK u).coeFn_toLp

theorem norm_sq (K : Set M) (hK : IsCompact K) (u : Test I μ ν) :
    ‖reading I μ ν K hK u‖^2 = ∫ x in K, (fn I μ ν u x)^2 ∂μ := by
  change ‖(memLp I μ ν hK u).toLp (fn I μ ν u)‖^2 = _
  rw [Lp.norm_toLp]
  exact MS.eLpNorm_toReal_sq (memLp I μ ν hK u)

end SteklovLean.RobinEnergyTestLocalL2

/-- info: 'SteklovLean.RobinEnergyTestLocalL2.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestLocalL2.memLp

/-- info: 'SteklovLean.RobinEnergyTestLocalL2.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestLocalL2.reading

/-- info: 'SteklovLean.RobinEnergyTestLocalL2.reading_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestLocalL2.reading_ae

/-- info: 'SteklovLean.RobinEnergyTestLocalL2.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyTestLocalL2.norm_sq
