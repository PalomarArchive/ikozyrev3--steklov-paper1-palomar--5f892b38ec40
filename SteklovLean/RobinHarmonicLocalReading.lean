module

public import SteklovLean.RobinEnergyPhysicalCorrection

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinHarmonicLocalReading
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

/-- The harmonic projection reads the actual scalar difference whenever
its correction is represented in the original Dirichlet compact reading. -/
theorem reading {K : Set M} (hK : IsCompact K)
    (R : RobinEnergyCompletion.Space I dA ν →L[ℝ] Lp ℝ 2 ((dA).restrict K))
    (hR : ∀ t : RobinEnergySeminorm.Test I dA ν,
      R (t : RobinEnergyCompletion.Space I dA ν) = RobinEnergyTestLocalL2.reading I dA ν K hK t)
    (L : DirichletEnergyCompletion.Space I dA →L[ℝ] Lp ℝ 2 ((dA).restrict K))
    (hL : ∀ t : DirichletEnergySeminorm.Test I dA,
      L (t : DirichletEnergyCompletion.Space I dA) = EnergyTestLocalL2.reading I dA K hK t)
    (w : RobinEnergyCompletion.Space I dA ν) (c : DirichletEnergyCompletion.Space I dA)
    (hc : RobinHarmonicProjection.correction I dA ν hν w = c)
    (f q : M → ℝ) (hf : (R w : M → ℝ) =ᵐ[(dA).restrict K] f)
    (hq : q =ᵐ[(dA).restrict K] (L c : M → ℝ)) :
    (R (RobinHarmonicProjection.harmonic I dA ν hν w) : M → ℝ) =ᵐ[(dA).restrict K] f-q := by
  have hRL := RobinEnergyPhysicalCorrection.reading_inclusion I μ b ν hν hK R hR L hL
  have hj : R (inclusion I dA ν hν c) = L c :=
    congrArg (fun T : DirichletEnergyCompletion.Space I dA →L[ℝ] Lp ℝ 2 ((dA).restrict K) ↦ T c) hRL
  have hjc : R (inclusion I dA ν hν (RobinHarmonicProjection.correction I dA ν hν w)) = L c :=
    (congrArg (fun z ↦ R (inclusion I dA ν hν z)) hc).trans hj
  have hx : R (RobinHarmonicProjection.harmonic I dA ν hν w) = R w - L c :=
    (congrArg R (RobinHarmonicProjection.harmonic_apply I dA ν hν w)).trans
      ((R.map_sub w (inclusion I dA ν hν (RobinHarmonicProjection.correction I dA ν hν w))).trans
        (congrArg (fun a ↦ R w - a) hjc))
  have hfn := congrArg (fun a : Lp ℝ 2 ((dA).restrict K) ↦ (a : M → ℝ)) hx
  have he : (R (RobinHarmonicProjection.harmonic I dA ν hν w) : M → ℝ) =ᵐ[(dA).restrict K]
      (R w - L c : Lp ℝ 2 ((dA).restrict K)) := Eventually.of_forall (congrFun hfn)
  exact he.trans ((Lp.coeFn_sub _ _).trans (hf.sub hq.symm))

end SteklovLean.RobinHarmonicLocalReading

/-- info: 'SteklovLean.RobinHarmonicLocalReading.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicLocalReading.reading
