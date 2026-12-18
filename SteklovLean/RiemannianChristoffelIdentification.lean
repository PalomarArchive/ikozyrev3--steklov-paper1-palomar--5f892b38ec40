module

public import SteklovLean.RiemannianChartHessian
public import SteklovLean.RiemannianMetricChristoffel
public import SteklovLean.ConformalFrameConnection

@[expose] public section

/-! # Identification of the intrinsic chart Christoffel coefficients

The Levi--Civita connection constructed by a chart partition is metric and
torsion free.  This file identifies its chart reading with the usual Koszul
formula formed directly from the installed Riemannian metric.
-/

noncomputable section

open Bundle Manifold Set Filter Module VectorField
open scoped ContDiff Manifold Topology BigOperators RealInnerProductSpace

namespace SteklovLean.RiemannianChristoffelIdentification

open ClosableManifold InducedLeviChristoffelTransition

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Constant coordinate vector fields commute on their common chart. -/
theorem mlieBracket_chartConstantField_eq_zero
    (centre p : M) (hp : p ∈ (chartAt H centre).source) (v w : E) :
    mlieBracket I (chartConstantField (I := I) centre v)
      (chartConstantField (I := I) centre w) p = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let X := chartConstantField (I := I) centre v
  let Y := chartConstantField (I := I) centre w
  have hX := chartConstantField_mdifferentiableAt (I := I) centre p v hp
  have hY := chartConstantField_mdifferentiableAt (I := I) centre p w hp
  have hflat := ChartConnection.flatOnTrivialization_torsion_eq_zero
    I centre p X Y hX hY hp
  rw [flatOnTrivialization_chartConstantField_eq_zero (I := I) centre p w hp,
    flatOnTrivialization_chartConstantField_eq_zero (I := I) centre p v hp,
    zero_apply, zero_apply, sub_zero] at hflat
  exact hflat.symm

/-- The within derivative used in the explicit Koszul formula is the
manifold directional derivative of the corresponding chart-frame Gram
entry at every interior chart point. -/
theorem metricDerivative_eq_mvfderiv_inner
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre)
    (direction i j : Fin 2) :
    RiemannianMetricChristoffel.metricDerivative I b centre p direction i j =
      mvfderiv I
        (fun q ↦ inner ℝ
          (chartConstantField (I := I) centre (b i) q)
          (chartConstantField (I := I) centre (b j) q))
        p (chartConstantField (I := I) centre (b direction) p) := by
  let e := extChartAt I centre
  let f : M → ℝ := fun q ↦ inner ℝ
    (chartConstantField (I := I) centre (b i) q)
    (chartConstantField (I := I) centre (b j) q)
  have htarget : e.target ∈ 𝓝 (e p) :=
    Filter.mem_of_superset (isOpen_chartU I centre |>.mem_nhds hy)
      (chartU_subset_target I centre)
  have hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (chartAt H centre).source := by
    intro q hq
    simpa only [f, chartConstantField, chartGram_apply] using
      (RiemannianFluxRegularity.contMDiffAt_gram I b centre q hq i j).contMDiffWithinAt
  have heq :
      (fun z ↦ chartGram I b centre (e.symm z) i j) =ᶠ[𝓝 (e p)]
        ClosableManifold.chartRep I centre f := by
    filter_upwards [isOpen_chartU I centre |>.mem_nhds hy] with z hz
    have hzT : z ∈ e.target := chartU_subset_target I centre hz
    have hzS : e.symm z ∈ (chartAt H centre).source := by
      rw [← extChartAt_source I centre]
      exact e.map_target hzT
    rw [ClosableManifold.chartRep_eq_of_mem I centre f hz]
    exact chartGram_apply I b centre (e.symm z) i j
  unfold RiemannianMetricChristoffel.metricDerivative
  rw [fderivWithin_of_mem_nhds htarget, heq.fderiv_eq]
  have hpE : p ∈ e.source := by
    simpa only [e, extChartAt_source] using hp
  have hleft := e.left_inv hpE
  have hd := ClassicalWeakChartDerivative.fderiv_chartRep_reading
    I centre (chartAt H centre).open_source hf
      (y := e p) ⟨hy, by
        change e.symm (e p) ∈ (chartAt H centre).source
        rw [hleft]
        exact hp⟩ (b direction)
  rw [hleft] at hd
  simpa only [f, e, chartConstantField, chartFrameFib] using hd

/-- Koszul's identity for the actual chart Christoffel vector, expressed in
the metric derivatives used by the explicit coordinate formula. -/
theorem two_mul_inner_coefficients_basis
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre)
    (i j k : Fin 2) :
    2 * inner ℝ
        (chartFrameFib I centre p
          (RiemannianChartHessian.coefficients I centre p (b i) (b j)))
        (chartFrameFib I centre p (b k)) =
      RiemannianMetricChristoffel.metricDerivative I b centre p i j k +
        RiemannianMetricChristoffel.metricDerivative I b centre p j i k -
        RiemannianMetricChristoffel.metricDerivative I b centre p k i j := by
  let cov := RiemannianLeviCivita.connection (M := M) I
  let X : Fin 2 → (q : M) → TangentSpace I q :=
    fun a ↦ chartConstantField (I := I) centre (b a)
  have hX (a : Fin 2) := chartConstantField_mdifferentiableAt
    (I := I) centre p (b a) hp
  have hbr (a d : Fin 2) : mlieBracket I (X a) (X d) p = 0 :=
    mlieBracket_chartConstantField_eq_zero I centre p hp (b a) (b d)
  have hK := ConformalFrameConnection.koszul I cov
    (RiemannianLeviCivita.connection_metric (M := M) I)
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) I)
    (X i) (X j) (X k) p (hX i) (hX j) (hX k)
    (hbr i j) (hbr i k) (hbr j k)
  have hconn := chartChristoffel_apply_eq_connection cov centre p (b i) (b j) hp
  have hframe : chartFrameFib I centre p
      (RiemannianChartHessian.coefficients I centre p (b i) (b j)) =
      cov (X j) p (X i p) := by
    unfold RiemannianChartHessian.coefficients
    rw [hconn]
    let tau := trivializationAt E (TangentSpace I (M := M)) centre
    have hcf (z : E) : chartFrameFib I centre p z = tau.symmL ℝ p z :=
      DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
    rw [hcf]
    change tau.symmL ℝ p
        (tau.continuousLinearMapAt ℝ p
          (cov (chartConstantField (I := I) centre (b j)) p
            (tau.symmL ℝ p (b i)))) = cov (X j) p (X i p)
    rw [tau.symmL_continuousLinearMapAt hp]
    congr 1
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) (b i)).symm
  rw [hframe]
  change 2 * inner ℝ (cov (X j) p (X i p)) (X k p) = _
  rw [hK]
  rw [metricDerivative_eq_mvfderiv_inner I b centre p hp hy i j k,
    metricDerivative_eq_mvfderiv_inner I b centre p hp hy j i k,
    metricDerivative_eq_mvfderiv_inner I b centre p hp hy k i j]

/-- On the interior of a chart, the Christoffel vector of the constructed
Levi--Civita connection is exactly the explicit inverse-Gram Koszul vector. -/
theorem coefficients_apply_basis_eq_onBasis
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre)
    (i j : Fin 2) :
    RiemannianChartHessian.coefficients I centre p (b i) (b j) =
      RiemannianMetricChristoffel.onBasis I b centre p i j := by
  classical
  let Gamma := RiemannianChartHessian.coefficients I centre p (b i) (b j)
  let G := chartGram I b centre p
  let q : Fin 2 → ℝ := fun k ↦ b.coord k Gamma
  let d : Fin 2 → ℝ := fun k ↦
    RiemannianMetricChristoffel.metricDerivative I b centre p i j k +
      RiemannianMetricChristoffel.metricDerivative I b centre p j i k -
      RiemannianMetricChristoffel.metricDerivative I b centre p k i j
  have hinner (k : Fin 2) :
      inner ℝ (chartFrameFib I centre p Gamma)
          (chartFrameFib I centre p (b k)) = G.mulVec q k := by
    rw [show Gamma = ∑ m, q m • b m by
      simpa only [q, Module.Basis.coord_apply] using (b.sum_repr Gamma).symm]
    let tau := trivializationAt E (TangentSpace I (M := M)) centre
    have hcf (z : E) : chartFrameFib I centre p z = tau.symmL ℝ p z :=
      DFunLike.congr_fun (chartFrame_eq_symmL I hp) z
    rw [hcf]
    rw [map_sum, sum_inner]
    simp only [map_smul, real_inner_smul_left, G, q, Module.Basis.coord_apply,
      Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro m _
    rw [chartGram_apply, ← hcf (b m), real_inner_comm]
    ring
  have hGq : G.mulVec q = (1 / 2 : ℝ) • d := by
    funext k
    have hk := two_mul_inner_coefficients_basis I b centre p hp hy i j k
    rw [hinner k] at hk
    change 2 * G.mulVec q k = d k at hk
    change G.mulVec q k = (1 / 2 : ℝ) * d k
    linarith
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (det_chartGram_pos I b
      (by simpa only [extChartAt_source] using hp)).ne'
  have hq : q = G⁻¹.mulVec ((1 / 2 : ℝ) • d) := by
    calc
      q = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec q := by simp
      _ = (G⁻¹ * G).mulVec q := by rw [Matrix.nonsing_inv_mul G hdet]
      _ = G⁻¹.mulVec (G.mulVec q) := (Matrix.mulVec_mulVec q G⁻¹ G).symm
      _ = G⁻¹.mulVec ((1 / 2 : ℝ) • d) := congrArg G⁻¹.mulVec hGq
  apply b.ext_elem
  intro k
  change q k = b.coord k (RiemannianMetricChristoffel.onBasis I b centre p i j)
  rw [hq]
  rw [show b.coord k (RiemannianMetricChristoffel.onBasis I b centre p i j) =
      RiemannianMetricChristoffel.component I b centre p k i j by
    fin_cases k <;> simp [RiemannianMetricChristoffel.onBasis]]
  simp only [RiemannianMetricChristoffel.component, G, d, Matrix.mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Identification holds for all model vectors, not only basis pairs. -/
theorem coefficients_eq_explicit
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre) (v w : E) :
    RiemannianChartHessian.coefficients I centre p v w =
      RiemannianMetricChristoffel.coefficients I b centre p v w := by
  classical
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [RiemannianChartHessian.coefficients, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  unfold RiemannianMetricChristoffel.coefficients
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 1
  exact coefficients_apply_basis_eq_onBasis I b centre p hp hy i j

/-- Metric compatibility in the actual coordinate frame, derived from
Koszul's formula for the constructed intrinsic Levi-Civita connection. -/
theorem metricDerivative_eq_inner_coefficients
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre)
    (i j k : Fin 2) :
    RiemannianMetricChristoffel.metricDerivative I b centre p i j k =
      inner ℝ (chartFrameFib I centre p
        (RiemannianChartHessian.coefficients I centre p (b i) (b j)))
        (chartFrameFib I centre p (b k)) +
      inner ℝ (chartFrameFib I centre p (b j))
        (chartFrameFib I centre p
          (RiemannianChartHessian.coefficients I centre p (b i) (b k))) := by
  have h₁ := two_mul_inner_coefficients_basis I b centre p hp hy i j k
  have h₂ := two_mul_inner_coefficients_basis I b centre p hp hy i k j
  rw [RiemannianMetricChristoffel.metricDerivative_symm I b centre p i k j,
    RiemannianMetricChristoffel.metricDerivative_symm I b centre p k i j,
    RiemannianMetricChristoffel.metricDerivative_symm I b centre p j i k] at h₂
  have hc := @real_inner_comm (TangentSpace I p) _ _
    (chartFrameFib I centre p (b j))
    (chartFrameFib I centre p (RiemannianChartHessian.coefficients I centre p (b i) (b k)))
  rw [← hc]
  rw [RiemannianMetricChristoffel.metricDerivative_symm I b centre p j i k,
    RiemannianMetricChristoffel.metricDerivative_symm I b centre p k i j] at h₁
  linarith

/-- The explicit inverse-Gram Christoffel formula obeys metric
compatibility for every coordinate-frame triple of the original metric. -/
theorem metricDerivative_eq_inner_onBasis
    (centre p : M) (hp : p ∈ (chartAt H centre).source)
    (hy : extChartAt I centre p ∈ chartU I centre)
    (i j k : Fin 2) :
    RiemannianMetricChristoffel.metricDerivative I b centre p i j k =
      inner ℝ (chartFrameFib I centre p
        (RiemannianMetricChristoffel.onBasis I b centre p i j))
        (chartFrameFib I centre p (b k)) +
      inner ℝ (chartFrameFib I centre p (b j))
        (chartFrameFib I centre p
          (RiemannianMetricChristoffel.onBasis I b centre p i k)) := by
  have h := metricDerivative_eq_inner_coefficients I b centre p hp hy i j k
  simpa only [coefficients_apply_basis_eq_onBasis I b centre p hp hy] using h

end SteklovLean.RiemannianChristoffelIdentification

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.mlieBracket_chartConstantField_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.mlieBracket_chartConstantField_eq_zero

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_mvfderiv_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_mvfderiv_inner

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.coefficients_apply_basis_eq_onBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.coefficients_apply_basis_eq_onBasis

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_inner_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_inner_coefficients

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_inner_onBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.metricDerivative_eq_inner_onBasis

/-- info: 'SteklovLean.RiemannianChristoffelIdentification.coefficients_eq_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChristoffelIdentification.coefficients_eq_explicit
