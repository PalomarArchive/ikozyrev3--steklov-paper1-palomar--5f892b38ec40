module

public import SteklovLean.FullChartPoissonFirstGlobalEstimate
public import SteklovLean.FullChartPoissonFiniteTrace

@[expose] public section

/-! # H1/2 bounds and W22 convergence for one family of physical Poisson lifts -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonFirstFamilyConvergence
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartPoissonFiniteFamilyEstimate FullChartPoissonFirstGlobalEstimate
open FullChartPoissonCarrierCauchy FullChartPoissonFiniteTrace
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open FiniteDataPoissonTruncation InvariantWeakLimitCarrier
open HalfSpaceW22Extension

section ScalarEnergy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

/-- The value and intrinsic differential are measured in the displayed physical measure. -/
def physicalFirstEnergy (f : M → ℝ) : ℝ :=
  weakLpTerm f ν + weakLpTerm (Pointwise.dfNorm I f) ν

theorem physicalFirstEnergy_add_le {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    physicalFirstEnergy I ν (f + g) ≤ physicalFirstEnergy I ν f + physicalFirstEnergy I ν g := by
  have hv := weakLpTerm_add_le (hf.continuous.memLp_of_hasCompactSupport hfc (p := 2) (μ := ν))
    (hg.continuous.memLp_of_hasCompactSupport hgc (p := 2) (μ := ν))
  have hd := weakLpTerm_le_add_of_pointwise
    ((ContGrad.continuous_dfNorm_of_contMDiff I hf).memLp_of_hasCompactSupport
      (ContGrad.hasCompactSupport_dfNorm I hfc) (p := 2) (μ := ν))
    ((ContGrad.continuous_dfNorm_of_contMDiff I hg).memLp_of_hasCompactSupport
      (ContGrad.hasCompactSupport_dfNorm I hgc) (p := 2) (μ := ν))
    (fun p ↦ norm_nonneg (mvfderiv I f p))
    (fun p ↦ norm_nonneg (mvfderiv I g p))
    (fun p ↦ norm_nonneg (mvfderiv I (f + g) p))
    (fun p ↦ by
      change ‖mvfderiv I (f + g) p‖ ≤ _
      rw [mvfderiv_add (hf.mdifferentiable (by norm_num) p)
        (hg.mdifferentiable (by norm_num) p)]
      exact norm_add_le (mvfderiv I f p) (mvfderiv I g p))
    (ContGrad.continuous_dfNorm_of_contMDiff I (hf.add hg)).aestronglyMeasurable
  change weakLpTerm (Pointwise.dfNorm I (f + g)) ν ≤
    weakLpTerm (Pointwise.dfNorm I f) ν + weakLpTerm (Pointwise.dfNorm I g) ν at hd
  dsimp only [physicalFirstEnergy]
  linarith

theorem physicalFirstEnergy_sum_le {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (f i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    physicalFirstEnergy I ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, physicalFirstEnergy I ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hz : Pointwise.dfNorm I (0 : M → ℝ) = 0 := by
        funext p
        change ‖mvfderiv I (0 : M → ℝ) p‖ = 0
        rw [mvfderiv_zero]
        exact ContinuousLinearMap.opNorm_zero
      simp [physicalFirstEnergy, hz, weakLpTerm]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hs : ContMDiff I 𝓘(ℝ, ℝ) 1 (∑ j ∈ s, f j) := by
        have heq : (∑ j ∈ s, f j) = (fun p ↦ ∑ j ∈ s, f j p) := by
          funext p
          exact Finset.sum_apply p s f
        rw [heq]
        exact ContMDiff.sum (t := s) (fun j _ ↦ hf j)
      have hsc : HasCompactSupport (∑ j ∈ s, f j) :=
        HasCompactSupport.finset_sum (fun j _ ↦ hfc j)
      exact (physicalFirstEnergy_add_le I ν (hf i) hs (hfc i) hsc).trans
        (add_le_add le_rfl ih)
end ScalarEnergy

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

set_option maxHeartbeats 10000000 in
/-- One choice of all collar parameters gives an H1/2 estimate for the literal
physical scalar sum and an H3/2 bound for its compatible W22 carrier. -/
theorem exists_family_joint_bounds {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ 0 ≤ B2 ∧
      ∀ (g : Data r (3 / 2)) (N : ℕ),
        let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
        let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        physicalFirstEnergy (I e) (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e))
            (finitePoissonScalar e C P Q R a ha scale g N) ≤
          B1 * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ∧
        ‖poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N‖ ≤ B2 * ‖g‖ := by
  choose a ha B1 B2 hB1 hB2 hlocal using
    fun i ↦ exists_global_joint_bounds e μ C F rho δ hE hrho hpos P Q R hscale i
  refine ⟨a, ha, ∑ i, B1 i, Real.sqrt (∑ i, B2 i ^ 2),
    Finset.sum_nonneg (fun i _ ↦ hB1 i), Real.sqrt_nonneg _, fun g N ↦ ?_⟩
  intro metric instMetric instContinuous
  let ν := Pointwise.riemannianMeasure (M := M) (I e) μ (halfSpaceBasis e)
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_riemannianMeasure (I e) μ (halfSpaceBasis e)
  constructor
  · have hs := physicalFirstEnergy_sum_le (I e) ν Finset.univ
      (fun i ↦ surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i)
      (fun i ↦ (surfacePlateauLocalPoisson_contMDiff e C P Q R (ha i) scale g N i).of_le
        (by norm_num))
      (fun i ↦ surfacePlateauLocalPoisson_compactSupport e C P Q R (ha i) scale g N i)
    calc
      _ ≤ ∑ i, localPhysicalFirstEnergy e μ C F P Q R (ha i) scale g N i := hs
      _ ≤ ∑ i, B1 i * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ :=
        Finset.sum_le_sum (fun i _ ↦ (hlocal i g N).1)
      _ = _ := (Finset.sum_mul ..).symm
  · calc
      _ ≤ totalLocalPoissonGlobalEnergy e μ C F rho δ hE hrho hpos P Q R a ha scale g N :=
        norm_sum_weakSurfacePlateauPoisson_le_totalLocalPoissonGlobalEnergy
          e μ C F rho δ hE hrho hpos P Q R a ha scale g N
      _ ≤ ∑ i, B2 i * ‖g i‖ := Finset.sum_le_sum (fun i _ ↦ (hlocal i g N).2)
      _ ≤ _ := sum_const_mul_localNorm_le B2 g

set_option maxHeartbeats 10000000 in
/-- The same H1/2-bounded physical approximants converge in the genuine compatible
W22 space. This statement keeps the first-order estimate on every approximant. -/
theorem exists_limit_with_first_bound {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ B : ℝ, 0 ≤ B ∧
      ∀ g : Data r (3 / 2),
        let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
        let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := ⟨metric.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        ∃ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
          Tendsto (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g) atTop (𝓝 u) ∧
          ∀ N, physicalFirstEnergy (I e) (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e))
              (finitePoissonScalar e C P Q R a ha scale g N) ≤
            B * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ := by
  obtain ⟨a, ha, B, K, hB, hK, hfamily⟩ :=
    exists_family_joint_bounds e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, B, hB, fun g ↦ ?_⟩
  intro metric instMetric instContinuous
  have hbound (d : Data r (3 / 2)) (N : ℕ) :
      ‖∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
        (ha i) scale d N i‖ ≤ K * ‖d‖ := (hfamily d N).2
  have hc : CauchySeq (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun N ↦ K * ‖g - poissonTruncData g N‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_norm_sub_poissonTruncData g).const_mul K
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' := dist_poissonCarrierSum_le_tail e μ C F rho δ hE hrho hpos
      P Q R a ha scale K hbound g hm
    have hn' := dist_poissonCarrierSum_le_tail e μ C F rho δ hE hrho hpos
      P Q R a ha scale K hbound g hn
    have hsmall := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hK (norm_nonneg (g - poissonTruncData g N)))] at hsmall
    calc
      _ ≤ dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g m)
            (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N) +
          dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N)
            (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g n) :=
        dist_triangle _ _ _
      _ ≤ K * ‖g - poissonTruncData g N‖ + K * ‖g - poissonTruncData g N‖ :=
        add_le_add hm' (by simpa only [dist_comm] using hn')
      _ < ε := by linarith
  obtain ⟨u, hu⟩ := exists_compatible_limit_of_cauchy (I e) (halfSpaceBasis e) μ F rho δ hE
    hrho hpos (C.fullAtlas (I e)) hc
  exact ⟨u, hu, fun N ↦ (hfamily g N).1⟩

end SteklovLean.FullChartPoissonFirstFamilyConvergence

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy

/-- info: 'SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy_add_le

/-- info: 'SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstFamilyConvergence.physicalFirstEnergy_sum_le

/-- info: 'SteklovLean.FullChartPoissonFirstFamilyConvergence.exists_family_joint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstFamilyConvergence.exists_family_joint_bounds

/-- info: 'SteklovLean.FullChartPoissonFirstFamilyConvergence.exists_limit_with_first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFirstFamilyConvergence.exists_limit_with_first_bound

end AxiomCheck
