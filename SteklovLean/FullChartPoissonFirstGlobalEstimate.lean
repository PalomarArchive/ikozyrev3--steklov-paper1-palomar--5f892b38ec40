module

public import SteklovLean.FullChartPoissonFirstPhysicalEstimate
public import SteklovLean.CompactWeightedL2

@[expose] public section

/-! # Global physical first-order control of the same finite Poisson lifts

All scalars and differentials are supported in the fixed compact patch core.
Positive continuous weights can therefore be removed with constants chosen
before the boundary datum and the Fourier truncation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonFirstGlobalEstimate
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartPoissonFiniteFamilyEstimate FullChartPoissonFirstPhysicalEstimate
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open HalfSpaceW22Extension

/-- On one fixed compact support both weighted slots control their global
unweighted physical L2 terms, with no hypothesis on a varying function's size. -/
theorem exists_supported_two_slot_bound {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (ν : Measure Y) {rho : Y → ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (s0 s1 : ℝ) {K : Set Y} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f g : Y → ℝ,
      MemLp f 2 (ν.withDensity (Pointwise.wt rho s0)) →
      MemLp g 2 (ν.withDensity (Pointwise.wt rho s1)) →
      support f ⊆ K → support g ⊆ K →
      MemLp f 2 ν ∧ MemLp g 2 ν ∧
        weakLpTerm f ν + weakLpTerm g ν ≤ B *
          (weakLpTerm f ((ν.withDensity (Pointwise.wt rho s0)).restrict K) +
            weakLpTerm g ((ν.withDensity (Pointwise.wt rho s1)).restrict K)) := by
  obtain ⟨B0, hB0, h0⟩ := CompactWeightedL2.exists_norm_bound ν hrho hpos s0 hK
  obtain ⟨B1, hB1, h1⟩ := CompactWeightedL2.exists_norm_bound ν hrho hpos s1 hK
  refine ⟨B0 + B1, by positivity, fun f g hf hg hfs hgs ↦ ?_⟩
  obtain ⟨hfm, hfb⟩ := h0 f hf
  obtain ⟨hgm, hgb⟩ := h1 g hg
  have hfm' : MemLp f 2 ν := by
    have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hfm
    simpa only [Set.indicator_eq_self.2 hfs] using hi
  have hgm' : MemLp g 2 ν := by
    have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hgm
    simpa only [Set.indicator_eq_self.2 hgs] using hi
  refine ⟨hfm', hgm', ?_⟩
  unfold weakLpTerm at hfb hgb ⊢
  rw [eLpNorm_restrict_eq_of_support_subset hfm'.aestronglyMeasurable hfs] at hfb
  rw [eLpNorm_restrict_eq_of_support_subset hgm'.aestronglyMeasurable hgs] at hgb
  rw [eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hfs,
    eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hgs]
  nlinarith [mul_nonneg hB1.le (ENNReal.toReal_nonneg (a := eLpNorm f 2
      (ν.withDensity (Pointwise.wt rho s0)))),
    mul_nonneg hB0.le (ENNReal.toReal_nonneg (a := eLpNorm g 2
      (ν.withDensity (Pointwise.wt rho s1))))]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The unweighted physical value and genuine differential of the local scalar. -/
def localPhysicalFirstEnergy {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : ℝ :=
  let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let ν := Pointwise.riemannianMeasure (M := M) (I e) μ (halfSpaceBasis e)
  let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
  weakLpTerm f ν + weakLpTerm (fun p ↦ ‖mvfderiv (I e) f p‖) ν

set_option maxHeartbeats 10000000 in
/-- The same collar controls the global unweighted physical first energy by
H1/2 data and retains the complete weighted W22 estimate at H3/2 scale. -/
theorem exists_global_joint_bounds {scale : ℝ} (hscale : 0 < scale) (i : Fin r) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        localPhysicalFirstEnergy e μ C F P Q R ha scale g N i ≤
          B1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ∧
        localPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R ha scale g N i ≤
          B2 * ‖g i‖ := by
  let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let ν := Pointwise.riemannianMeasure (M := M) (I e) μ (halfSpaceBasis e)
  obtain ⟨a, ha, D1, D2, hD1, hD2, hcore⟩ :=
    exists_core_joint_bounds e μ C F rho δ hE hrho hpos P Q R hscale i
  obtain ⟨A, hA, hphysical⟩ := exists_supported_two_slot_bound ν hrho hpos
    (2 * δ) (2 * δ + 2) (P i).compact_core
  refine ⟨a, ha, A * D1, D2, mul_nonneg hA hD1, hD2, fun g N ↦ ?_⟩
  constructor
  · let f := surfacePlateauLocalPoisson e C P Q R ha scale g N i
    let u := weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R ha scale g N i
    have hts : tsupport f ⊆ (P i).core :=
      (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i).trans
        (P i).region_subset_core
    have hfs : support f ⊆ (P i).core := (subset_tsupport f).trans hts
    have hgs : support (fun p ↦ ‖mvfderiv (I e) f p‖) ⊆ (P i).core := by
      intro p hp
      by_contra hpcore
      have hnot : p ∉ tsupport f := fun h ↦ hpcore (hts h)
      have hz : mvfderiv (I e) f p = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rw [ContGrad.mvfderiv_eq_inner_grad, ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hnot]
        simp
      apply hp
      change ‖mvfderiv (I e) f p‖ = 0
      exact (congrArg norm hz).trans ContinuousLinearMap.opNorm_zero
    have hm0 : MemLp f 2 (ν.withDensity (Pointwise.wt rho (2 * δ))) :=
      (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).value_mem
    have hm1 : MemLp (fun p ↦ ‖mvfderiv (I e) f p‖) 2
        (ν.withDensity (Pointwise.wt rho (2 * δ + 2))) :=
      (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).gradient_mem
    have hh := (hphysical f (fun p ↦ ‖mvfderiv (I e) f p‖) hm0 hm1 hfs hgs).2.2
    exact hh.trans ((mul_le_mul_of_nonneg_left (hcore g N).1 hA).trans_eq (by ring))
  · rw [localPoissonGlobalEnergy_eq_localPoissonCoreEnergy]
    exact (hcore g N).2

end SteklovLean.FullChartPoissonFirstGlobalEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFirstGlobalEstimate.exists_supported_two_slot_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstGlobalEstimate.exists_supported_two_slot_bound

/-- info: 'SteklovLean.FullChartPoissonFirstGlobalEstimate.localPhysicalFirstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstGlobalEstimate.localPhysicalFirstEnergy

/-- info: 'SteklovLean.FullChartPoissonFirstGlobalEstimate.exists_global_joint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstGlobalEstimate.exists_global_joint_bounds

end AxiomCheck
