module

public import SteklovLean.RobinHarmonicProjection
public import SteklovLean.EnergyGradientLoad
public import SteklovLean.RobinEnergyTestLocalL2
public import SteklovLean.EnergyTestLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyPhysicalCorrection
open DirichletToRobinEnergy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b
variable [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := M) I μ b)]
  (hν : ∀ᵐ p ∂ν, p ∈ (I).boundary M)
include hν

/-- Any two actual compact scalar readings commute with the canonical
inclusion, by their agreement on the same dense classical tests. -/
theorem reading_inclusion {K : Set M} (hK : IsCompact K)
    (R : RobinEnergyCompletion.Space I dA ν →L[ℝ] Lp ℝ 2 ((dA).restrict K))
    (hR : ∀ u : RobinEnergySeminorm.Test I dA ν,
      R (u : RobinEnergyCompletion.Space I dA ν) = RobinEnergyTestLocalL2.reading I dA ν K hK u)
    (L : DirichletEnergyCompletion.Space I dA →L[ℝ] Lp ℝ 2 ((dA).restrict K))
    (hL : ∀ u : DirichletEnergySeminorm.Test I dA,
      L (u : DirichletEnergyCompletion.Space I dA) = EnergyTestLocalL2.reading I dA K hK u) :
    R.comp (inclusion I dA ν hν) = L := by
  apply ContinuousLinearMap.ext
  intro w
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change R (inclusion I dA ν hν (u : DirichletEnergyCompletion.Space I dA)) = L u
    rw [inclusion_coe, hR, hL]
    apply Lp.ext
    filter_upwards [RobinEnergyTestLocalL2.reading_ae I dA ν K hK (testMap I dA ν u),
      EnergyTestLocalL2.reading_ae I dA K hK u] with p hp hq
    exact hp.trans hq.symm

/-- The Robin bilinear formula reduces to the physical gradient integral
on exactly the old zero-boundary tests. -/
theorem pairing_inclusion
    (w : RobinEnergyCompletion.Space I dA ν) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hpair : ∀ v : RobinEnergySeminorm.Test I dA ν,
      inner ℝ w (v : RobinEnergyCompletion.Space I dA ν) =
        (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I dA ν v) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary I dA ν w : M → ℝ) p *
            RobinEnergySeminorm.fn I dA ν v p ∂ν)
    (v : DirichletEnergySeminorm.Test I dA) :
    inner ℝ w (inclusion I dA ν hν (v : DirichletEnergyCompletion.Space I dA)) =
      ∫ p, G p (ContGrad.grad I (DirichletEnergySeminorm.fn I dA v) p) ∂dA := by
  rw [inclusion_coe, hpair, fn_testMap]
  have hz : (∫ p, (RobinEnergyCompletion.boundary I dA ν w : M → ℝ) p *
      DirichletEnergySeminorm.fn I dA v p ∂ν) = 0 := by
    calc
      _ = ∫ _ : M, (0 : ℝ) ∂ν := integral_congr_ae (by
        filter_upwards [test_zero_ae I dA ν hν v] with p hp
        change DirichletEnergySeminorm.fn I dA v p = 0 at hp
        rw [hp, mul_zero])
      _ = 0 := integral_zero _ _
  rw [hz, add_zero]

/-- The adjoint correction is precisely the OLD physical gradient-load
Riesz correction. The geometric representative theorem supplies this pairing;
no identification of a new energy problem with the old one is assumed. -/
theorem correction_eq (w : RobinEnergyCompletion.Space I dA ν)
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (hG : MemLp (fun p ↦ ‖G p‖) 2 dA)
    (hpair : ∀ v : RobinEnergySeminorm.Test I dA ν,
      inner ℝ w (v : RobinEnergyCompletion.Space I dA ν) =
        (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I dA ν v) p) ∂dA) +
          ∫ p, (RobinEnergyCompletion.boundary I dA ν w : M → ℝ) p *
            RobinEnergySeminorm.fn I dA ν v p ∂ν) :
    RobinHarmonicProjection.correction I dA ν hν w = EnergyGradientLoad.correction I μ b hf hG := by
  apply EnergyGradientLoad.correction_unique
  intro v
  change inner ℝ ((inclusion I dA ν hν).adjoint w) (v : DirichletEnergyCompletion.Space I dA) = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact pairing_inclusion I μ b ν hν w G hpair v

end SteklovLean.RobinEnergyPhysicalCorrection

/-- info: 'SteklovLean.RobinEnergyPhysicalCorrection.reading_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyPhysicalCorrection.reading_inclusion

/-- info: 'SteklovLean.RobinEnergyPhysicalCorrection.pairing_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyPhysicalCorrection.pairing_inclusion

/-- info: 'SteklovLean.RobinEnergyPhysicalCorrection.correction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyPhysicalCorrection.correction_eq
