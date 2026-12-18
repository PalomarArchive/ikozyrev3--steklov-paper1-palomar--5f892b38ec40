module

public import SteklovLean.FinitePoissonFieldAlgebra
public import SteklovLean.BoundaryWeakScalarClasses

@[expose] public section

/-!
# Cauchy convergence of finite geometric Poisson carriers
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonCarrierCauchy

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartAffineWeakJet
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCoordinateJet
open FullChartPoissonFiniteFamilyEstimate FiniteCircleSobolevSynthesis
open FiniteDataPoissonTruncation FinitePoissonFieldAlgebra
open BoundaryWeakScalarClasses
open HalfSpaceW22Extension
open InvariantWeakLimitCarrier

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

/-- The actual finite sum of compatible plateau Poisson carriers. -/
def poissonCarrierSum (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE :=
  let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  ∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
    (ha i) scale g N i

set_option maxHeartbeats 10000000 in
/-- The distance from a later Fourier carrier to level `N` is bounded by the norm of the omitted
full finite boundary datum at level `N`. -/
theorem dist_poissonCarrierSum_le_tail
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale K : ℝ)
    (hbound : ∀ (g : Data r (3 / 2)) (N : ℕ),
      let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ‖∑ i, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
          (ha i) scale g N i‖ ≤ K * ‖g‖)
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g L)
        (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N) ≤
      K * ‖g - poissonTruncData g N‖ := by
  intro metric instMetric instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let U := fun n ↦ poissonCarrierSum e μ C F rho δ hE hrho hpos
    P Q R a ha scale g n
  let tail := g - poissonTruncData g N
  let V := poissonCarrierSum e μ C F rho δ hE hrho hpos
    P Q R a ha scale tail L
  have hsum_fn (d : Data r (3 / 2)) (n : ℕ) (s : Finset (Fin r)) (p : M) :
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
        ((∑ i ∈ s, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos
          P Q R (ha i) scale d n i).1)).fn p =
        ∑ i ∈ s, surfacePlateauLocalPoisson e C P Q R (ha i) scale d n i p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
              (weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
                (ha i) scale d n i).1).fn p +
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
              ((∑ x ∈ s, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos
                P Q R (ha x) scale d n x).1)).fn p =
          surfacePlateauLocalPoisson e C P Q R (ha i) scale d n i p +
            ∑ x ∈ s, surfacePlateauLocalPoisson e C P Q R (ha x) scale d n x p
        rw [ih]
        rfl
  have hscalar :
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) ((U L - U N).1)).fn =
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) V.1).fn := by
    funext p
    dsimp [U, V, poissonCarrierSum]
    simp only [sub_eq_add_neg, InvariantWeakW22T.raw_add, InvariantWeakW22T.raw_neg,
      WeakW22Raw.fn_add, WeakW22Raw.fn_neg, Pi.add_apply, Pi.neg_apply]
    rw [hsum_fn g L Finset.univ p, hsum_fn g N Finset.univ p,
      hsum_fn tail L Finset.univ p]
    change (∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g L i p) -
        (∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i p) =
      ∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale tail L i p
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [surfacePlateauLocalPoisson_sub]
    rw [surfacePlateauLocalPoisson_poissonTruncData_of_le e C P Q R (ha i) scale g hNL i]
    rfl
  have hzero : dist (U L - U N) V = 0 :=
    (compatible_dist_eq_zero_iff_fn_ae_eq (I e) μ (halfSpaceBasis e) C F
      hrho.measurable hpos (U L - U N) V).2
        (Filter.Eventually.of_forall fun p ↦ congrFun hscalar p)
  calc
    dist (U L) (U N) = ‖U L - U N‖ := dist_eq_norm _ _
    _ = dist (U L - U N) 0 := (dist_zero_right _).symm
    _ ≤ dist (U L - U N) V + dist V 0 := dist_triangle _ _ _
    _ = ‖V‖ := by rw [hzero, zero_add, dist_zero_right]
    _ ≤ K * ‖tail‖ := hbound tail L

set_option maxHeartbeats 10000000 in
/-- One fixed geometric collar choice makes the finite Poisson carrier sums a Cauchy sequence for
every full finite `H³/²` boundary datum. -/
theorem exists_cauchySeq_poissonCarrierSum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ g : Data r (3 / 2),
        let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
        let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        CauchySeq (poissonCarrierSum e μ C F rho δ hE hrho hpos
          P Q R a ha scale g) := by
  obtain ⟨a, ha, K, hK, hbound⟩ :=
    exists_norm_sum_weakSurfacePlateauPoisson_le_boundaryNorm
      e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, K, hK, fun g ↦ ?_⟩
  intro metric instMetric instContinuous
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
    dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g m)
        (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g n) ≤
      dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g m)
          (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N) +
        dist (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N)
          (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g n) :=
      dist_triangle _ _ _
    _ ≤ K * ‖g - poissonTruncData g N‖ + K * ‖g - poissonTruncData g N‖ := by
      gcongr
      simpa only [dist_comm] using hn'
    _ < ε := by linarith

set_option maxHeartbeats 10000000 in
/-- Completeness of the genuine compatible carrier turns the Fourier Cauchy sequence into an
actual weak `W²,²` representative. -/
theorem exists_limit_poissonCarrierSum {scale : ℝ} (hscale : 0 < scale) :
    ∃ a : Fin r → ℝ, ∃ ha : ∀ i, 0 < a i, ∀ g : Data r (3 / 2),
      let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ∃ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e))
          μ rho δ hE,
        Tendsto (poissonCarrierSum e μ C F rho δ hE hrho hpos
          P Q R a ha scale g) atTop (𝓝 u) := by
  obtain ⟨a, ha, K, hK, hcauchy⟩ :=
    exists_cauchySeq_poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R hscale
  refine ⟨a, ha, fun g ↦ ?_⟩
  intro metric instMetric instContinuous
  exact exists_compatible_limit_of_cauchy (I e) (halfSpaceBasis e) μ F rho δ hE
    hrho hpos (C.fullAtlas (I e)) (hcauchy g)

end SteklovLean.FullChartPoissonCarrierCauchy

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonCarrierCauchy.dist_poissonCarrierSum_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonCarrierCauchy.dist_poissonCarrierSum_le_tail

/-- info: 'SteklovLean.FullChartPoissonCarrierCauchy.exists_cauchySeq_poissonCarrierSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonCarrierCauchy.exists_cauchySeq_poissonCarrierSum

/-- info: 'SteklovLean.FullChartPoissonCarrierCauchy.exists_limit_poissonCarrierSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonCarrierCauchy.exists_limit_poissonCarrierSum

end AxiomCheck
