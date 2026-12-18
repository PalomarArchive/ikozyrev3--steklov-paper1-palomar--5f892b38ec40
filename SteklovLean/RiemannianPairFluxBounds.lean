module

public import SteklovLean.RiemannianFluxUniformConstants
public import SteklovLean.BasisPairJacobian
public import SteklovLean.PlaneDifferenceIntegration
public import SteklovLean.NestedInteriorCutoffs

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianPairFluxBounds
open RiemannianChartFlux
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)


/-- Literal original metric flux coefficients in the fixed basis pair. -/
def coeff (i j : Fin 2) (y : ℝ × ℝ) : ℝ :=
  fluxCoeff I b c i j ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y))

/-- Pair translation along an original basis direction is exactly model
translation along that same basis vector. -/
theorem inverse_shift (y : ℝ × ℝ) (k : Fin 2) (h : ℝ) :
    (BasisPairJacobian.toPair b).symm (y+h•BasisPairJacobian.toPair b (b k)) =
      (BasisPairJacobian.toPair b).symm y+h•b k := by
  simp only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- The actual shifted coefficients and their difference quotients are
continuous on any pair region whose two endpoint images stay in the chart.
This includes the zero step. -/
theorem continuous {P : Set (ℝ × ℝ)} (k : Fin 2) (h : ℝ)
    (h0 : ∀ y ∈ P, (BasisPairJacobian.toPair b).symm y ∈ ClosableManifold.chartU I c)
    (h1 : ∀ y ∈ P, (BasisPairJacobian.toPair b).symm
      (y+h•BasisPairJacobian.toPair b (b k)) ∈ ClosableManifold.chartU I c) :
    (∀ i j, ContinuousOn (fun y ↦ coeff (I := I) b c i j
      (y+h•BasisPairJacobian.toPair b (b k))) P) ∧
    (∀ i j, ContinuousOn (PlaneDifferenceIntegration.quotient (coeff (I := I) b c i j)
      (BasisPairJacobian.toPair b (b k)) h) P) := by
  have hc (i j : Fin 2) := (RiemannianFluxRegularity.regular I b c i j).continuousOn
  have h0T : Set.MapsTo (BasisPairJacobian.toPair b).symm P (extChartAt I c).target :=
    fun y hy ↦ ChartBridge.chartU_subset_target'' I c (h0 y hy)
  have h1T : Set.MapsTo
      (fun y ↦ (BasisPairJacobian.toPair b).symm
        (y + h • BasisPairJacobian.toPair b (b k))) P (extChartAt I c).target :=
    fun y hy ↦ ChartBridge.chartU_subset_target'' I c (h1 y hy)
  have hbase (i j : Fin 2) : ContinuousOn (coeff (I := I) b c i j) P :=
    (hc i j).comp (BasisPairJacobian.toPair b).symm.continuous.continuousOn h0T
  have hshift (i j : Fin 2) : ContinuousOn (fun y ↦ coeff (I := I) b c i j
      (y+h•BasisPairJacobian.toPair b (b k))) P :=
    (hc i j).comp ((BasisPairJacobian.toPair b).symm.continuous.comp
      (continuous_id.add continuous_const)).continuousOn h1T
  exact ⟨hshift, fun i j ↦ ((hshift i j).sub (hbase i j)).div_const h⟩

/-- Geometric compact bounds transfer to the pair coefficients with one
constant for both original basis directions and every signed step. The
basis norm factor is derived and absorbed, not assumed to equal one. -/
theorem constants {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ κ A B : ℝ, 0 < κ ∧ 0 < A ∧ 0 < B ∧
      ∀ (y : ℝ × ℝ) (k : Fin 2) (h : ℝ),
        (BasisPairJacobian.toPair b).symm y ∈ K →
        (BasisPairJacobian.toPair b).symm (y+h•BasisPairJacobian.toPair b (b k)) ∈ K →
        (∀ ξ : Fin 2 → ℝ, κ*(∑ i : Fin 2, (ξ i)^2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2, ξ i*coeff (I := I) b c i j
            (y+h•BasisPairJacobian.toPair b (b k))*ξ j) ∧
        (∑ i : Fin 2, ∑ j : Fin 2, (coeff (I := I) b c i j
          (y+h•BasisPairJacobian.toPair b (b k)))^2) ≤ A ∧
        (∑ i : Fin 2, ∑ j : Fin 2, (PlaneDifferenceIntegration.quotient (coeff (I := I) b c i j)
          (BasisPairJacobian.toPair b (b k)) h y)^2) ≤ B := by
  have hKT : K ⊆ (extChartAt I c).target :=
    hKU.trans (ChartBridge.chartU_subset_target'' I c)
  obtain ⟨κ, hκ, hk⟩ := RiemannianFluxUniformConstants.ellipticity I b c hK hKT
  obtain ⟨A, hA, ha⟩ := RiemannianFluxUniformConstants.entries I b c hK hKT
  obtain ⟨B, hB, hb⟩ := RiemannianFluxUniformConstants.differences I b c hK hconv hKT
  let N := ‖b 0‖^2+‖b 1‖^2+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hn (k : Fin 2) : ‖b k‖^2 ≤ N := by
    fin_cases k
    · change ‖b 0‖^2 ≤ ‖b 0‖^2+‖b 1‖^2+1
      nlinarith [sq_nonneg ‖b 1‖]
    · change ‖b 1‖^2 ≤ ‖b 0‖^2+‖b 1‖^2+1
      nlinarith [sq_nonneg ‖b 0‖]
  refine ⟨κ, A, B*N, hκ, hA, mul_pos hB hN, ?_⟩
  intro y k h h0 h1
  refine ⟨?_, ha _ h1, ?_⟩
  · intro ξ
    simpa only [Fin.sum_univ_two, coeff] using hk _ h1 ξ
  · have h1' : (BasisPairJacobian.toPair b).symm y+h•b k ∈ K := by
      simpa only [inverse_shift] using h1
    have he := (hb ((BasisPairJacobian.toPair b).symm y) (b k) h h0 h1').trans
      (mul_le_mul_of_nonneg_left (hn k) hB.le)
    simpa only [PlaneDifferenceIntegration.quotient, coeff, inverse_shift] using he

/-- A single positive pair displacement allowance implies the required
model displacement bound for every direction and signed step. -/
theorem displacement (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : ℝ × ℝ) (h : ℝ), ‖h•v‖ < δ →
      ‖h•(BasisPairJacobian.toPair b).symm v‖ < r := by
  let q := (BasisPairJacobian.toPair b).symm.toContinuousLinearMap
  have hp : 0 < ‖q‖+1 := by positivity
  refine ⟨r/(‖q‖+1), div_pos hr hp, ?_⟩
  intro v h hh
  have he := q.le_opNorm (h•v)
  have hs := (lt_div_iff₀ hp).mp hh
  have hz := norm_nonneg (h•v)
  have hout : ‖q (h•v)‖ < r := by nlinarith
  change ‖(BasisPairJacobian.toPair b).symm (h•v)‖ < r at hout
  simpa only [map_smul] using hout

/-- Small pair shifts from the inner integration ball stay inside the outer
coefficient ball. This does not require the inner ball to be shift invariant. -/
theorem ball_endpoints (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y v : ℝ × ℝ) (h : ℝ),
      y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r) → ‖h•v‖ < δ →
      (BasisPairJacobian.toPair b).symm y ∈ Metric.closedBall x (4*r) ∧
      (BasisPairJacobian.toPair b).symm (y+h•v) ∈ Metric.closedBall x (4*r) := by
  obtain ⟨δ, hδ, hb⟩ := displacement b r hr
  refine ⟨δ, hδ, ?_⟩
  intro y v h hy hh
  have hy0 : (BasisPairJacobian.toPair b).symm y ∈ Metric.closedBall x (2*r) := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have hyD := Metric.mem_closedBall.mp hy0
  have hshift : dist ((BasisPairJacobian.toPair b).symm (y+h•v))
      ((BasisPairJacobian.toPair b).symm y) < r := by
    simpa only [dist_eq_norm, map_add, map_smul, add_sub_cancel_left] using hb v h hh
  have ht := dist_triangle ((BasisPairJacobian.toPair b).symm (y+h•v))
    ((BasisPairJacobian.toPair b).symm y) x
  constructor <;> apply Metric.mem_closedBall.mpr <;> linarith

/-- The intrinsic Riemannian metric supplies all pair coefficient hypotheses of the
weak energy estimate on an inner ball, uniformly over both directions and
small steps, from containment of the outer ball in the interior chart. -/
theorem on_ball (x : E) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall x (4*r) ⊆ ClosableManifold.chartU I c) :
    ∃ κ A B δ : ℝ, 0 < κ ∧ 0 < A ∧ 0 < B ∧ 0 < δ ∧
      ∀ (k : Fin 2) (h : ℝ), ‖h•BasisPairJacobian.toPair b (b k)‖ < δ →
        let P := BasisPairJacobian.toPair b '' Metric.closedBall x (2*r)
        (∀ i j, ContinuousOn (fun y ↦ coeff (I := I) b c i j
          (y+h•BasisPairJacobian.toPair b (b k))) P) ∧
        (∀ i j, ContinuousOn (PlaneDifferenceIntegration.quotient (coeff (I := I) b c i j)
          (BasisPairJacobian.toPair b (b k)) h) P) ∧
        ∀ y ∈ P,
          (∀ ξ : Fin 2 → ℝ, κ*(∑ i : Fin 2, (ξ i)^2) ≤
            ∑ i : Fin 2, ∑ j : Fin 2, ξ i*coeff (I := I) b c i j
              (y+h•BasisPairJacobian.toPair b (b k))*ξ j) ∧
          (∑ i : Fin 2, ∑ j : Fin 2, (coeff (I := I) b c i j
            (y+h•BasisPairJacobian.toPair b (b k)))^2) ≤ A ∧
          (∑ i : Fin 2, ∑ j : Fin 2, (PlaneDifferenceIntegration.quotient (coeff (I := I) b c i j)
            (BasisPairJacobian.toPair b (b k)) h y)^2) ≤ B := by
  obtain ⟨κ, A, B, hκ, hA, hB, hb⟩ := constants (I := I) b c (isCompact_closedBall x (4*r))
    (convex_closedBall x (4*r)) houter
  obtain ⟨δ, hδ, hend⟩ := ball_endpoints b x r hr
  refine ⟨κ, A, B, δ, hκ, hA, hB, hδ, ?_⟩
  intro k h hh P
  have hends y (hy : y ∈ P) := hend y (BasisPairJacobian.toPair b (b k)) h hy hh
  obtain ⟨ha, hq⟩ := continuous (I := I) b c k h
    (fun y hy ↦ houter (hends y hy).1) (fun y hy ↦ houter (hends y hy).2)
  exact ⟨ha, hq, fun y hy ↦ hb y k h (hends y hy).1 (hends y hy).2⟩

end SteklovLean.RiemannianPairFluxBounds

/-- info: 'SteklovLean.RiemannianPairFluxBounds.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.coeff

/-- info: 'SteklovLean.RiemannianPairFluxBounds.inverse_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.inverse_shift

/-- info: 'SteklovLean.RiemannianPairFluxBounds.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.continuous

/-- info: 'SteklovLean.RiemannianPairFluxBounds.constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.constants

/-- info: 'SteklovLean.RiemannianPairFluxBounds.displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.displacement

/-- info: 'SteklovLean.RiemannianPairFluxBounds.ball_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.ball_endpoints

/-- info: 'SteklovLean.RiemannianPairFluxBounds.on_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairFluxBounds.on_ball
