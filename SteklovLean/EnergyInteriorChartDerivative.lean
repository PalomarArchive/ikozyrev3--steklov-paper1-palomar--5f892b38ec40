module

public import SteklovLean.EnergyChartDerivativeMemLp
public import SteklovLean.InteriorCutoffDerivative

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyInteriorChartDerivative
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The actual inverse-chart reading of every original test is C2 at every
interior chart point; no smoothness outside the chart is assumed. -/
theorem regular (ν : Measure M) (c : M) (u : DirichletEnergySeminorm.Test I ν)
    {z : E} (hz : z ∈ ClosableManifold.chartU I c) :
    ContDiffAt ℝ 2 (DirichletEnergySeminorm.fn I ν u ∘ (extChartAt I c).symm) z := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
      (DirichletEnergySeminorm.fn I ν u ∘ (extChartAt I c).symm) (range I) z :=
    ContMDiffAt.comp_contMDiffWithinAt (I := 𝓘(ℝ, E)) z
      ((show ↥(DirichletEnergyTests.tests I) from u).property.1 _)
      (contMDiffWithinAt_extChartAt_symm_range c (ChartBridge.chartU_subset_target'' I c hz))
  exact contMDiffAt_iff_contDiffAt.mp (h1.contMDiffAt (ChartBridge.range_mem_nhds' I hz))

/-- Actual ordinary chart derivatives of original tests are locally L2 in
interior compacts, by equality with the already controlled within derivatives. -/
theorem memLp (ν : Measure M) (c : M) (i : Fin 2) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c)
    (u : DirichletEnergySeminorm.Test I ν) :
    MemLp (fun z ↦ fderiv ℝ (DirichletEnergySeminorm.fn I ν u ∘ (extChartAt I c).symm)
      z (b i)) 2 (μ.restrict K) := by
  apply (EnergyChartDerivativeMemLp.test I μ b ν c i hK
    (hKU.trans (ChartBridge.chartU_subset_target'' I c)) u).ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [fderivWithin_of_mem_nhds (ChartBridge.range_mem_nhds' I (hKU hz))]

/-- The retained within-derivative limits of the SAME original approximating
sequence are limits of actual ordinary derivatives on interior compacts. -/
theorem tendsto (ν : Measure M) (c : M) (i : Fin 2) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c)
    (u : ℕ → DirichletEnergySeminorm.Test I ν) (G : E → ℝ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun z ↦
      fderivWithin ℝ (DirichletEnergySeminorm.fn I ν (u n) ∘ (extChartAt I c).symm)
        (range I) z (b i) - G z) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun z ↦
      fderiv ℝ (DirichletEnergySeminorm.fn I ν (u n) ∘ (extChartAt I c).symm)
        z (b i) - G z) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  apply ht.congr
  intro n
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [fderivWithin_of_mem_nhds (ChartBridge.range_mem_nhds' I (hKU hz))]

/-- Actual original energy tests, localized in an interior chart, have globally
L2 pair derivatives converging to the full cutoff weak-derivative reading. -/
theorem localized_first (ν : Measure M) (c : M) (i : Fin 2) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ K)
    (u : ℕ → DirichletEnergySeminorm.Test I ν) (f G : E → ℝ)
    (hf : MemLp f 2 (μ.restrict K)) (hG : MemLp G 2 (μ.restrict K))
    (hval : Tendsto (fun n ↦ (eLpNorm (fun z ↦
      DirichletEnergySeminorm.fn I ν (u n) ((extChartAt I c).symm z) - f z)
      2 (μ.restrict K)).toReal) atTop (𝓝 0))
    (hder : Tendsto (fun n ↦ (eLpNorm (fun z ↦
      fderivWithin ℝ (DirichletEnergySeminorm.fn I ν (u n) ∘ (extChartAt I c).symm)
        (range I) z (b i) - G z) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    let q := (BasisPairJacobian.toPair b).symm
    let V := fun n y ↦ ψ (q y) * DirichletEnergySeminorm.fn I ν (u n) ((extChartAt I c).symm (q y))
    let J := fun y ↦ ψ (q y) * G (q y) + fderiv ℝ ψ (q y) (b i) * f (q y)
    MemLp J 2 (volume : Measure (ℝ × ℝ)) ∧
      (∀ n, MemLp (fun y ↦ fderiv ℝ (V n) y (BasisPairJacobian.toPair b (b i))) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderiv ℝ (V n) y (BasisPairJacobian.toPair b (b i)) - J y) 2 volume).toReal)
        atTop (𝓝 0) := by
  have hreg (n : ℕ) (z : E) (hz : z ∈ K) := regular I ν c (u n) (hKU hz)
  have hm (n : ℕ) : MemLp (DirichletEnergySeminorm.fn I ν (u n) ∘ (extChartAt I c).symm)
      2 (μ.restrict K) := by
    have hc : ContinuousOn (DirichletEnergySeminorm.fn I ν (u n) ∘ (extChartAt I c).symm) K :=
      fun z hz ↦ (hreg n z hz).continuousAt.continuousWithinAt
    exact (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hK.measurableSet)).mpr
      ((hc.norm.pow 2).integrableOn_compact hK)
  have hd := tendsto I μ b ν c i hK hKU u G hder
  have hp := InteriorCutoffDerivative.pair_tendsto μ b hK ψ hψ hs
    (fun n z hz ↦ (hreg n z (hs hz)).differentiableAt (by norm_num))
    (BasisPairJacobian.toPair b (b i)) hm hf
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (fun n ↦ memLp I μ b ν c i hK hKU (u n))) hG hval
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd)
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply] using hp

end SteklovLean.EnergyInteriorChartDerivative

/-- info: 'SteklovLean.EnergyInteriorChartDerivative.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyInteriorChartDerivative.regular

/-- info: 'SteklovLean.EnergyInteriorChartDerivative.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyInteriorChartDerivative.memLp

/-- info: 'SteklovLean.EnergyInteriorChartDerivative.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyInteriorChartDerivative.tendsto

/-- info: 'SteklovLean.EnergyInteriorChartDerivative.localized_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyInteriorChartDerivative.localized_first
