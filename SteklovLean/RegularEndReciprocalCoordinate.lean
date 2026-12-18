module

public import SteklovLean.RegularEndPoleNormalForm
public import SteklovLean.ReciprocalRemainderMap
public import SteklovLean.AnalyticZeroJetBounds

@[expose] public section

/-! # The original puncture coordinate in reciprocal physical coordinates

The inverse of the actual horizontal pole form is real analytic across zero.
It agrees with the previously constructed physical puncture chart on the
entire sufficiently far physical radial tail. Its multiplicative correction
is analytic and has vanishing value and first differential at zero.
-/
noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Topology Manifold ComplexConjugate
namespace SteklovLean.RegularEndReciprocalCoordinate
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndGraph RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndClosedTail RegularEndSmoothParametrization
open ExteriorPunctureChart PuncturedInverseRemainder ReciprocalRemainderMap
open HorizontalConjugateMetric

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- Construct the analytic inverse for a fixed physical pole chart. All inputs are properties
of this very chart; no fresh geometric chart or inverse is chosen. -/
theorem exists_inverse_for_chart (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (p : OpenPartialHomeomorph M ℂ)
    (hR : 0 < (targetRadius D)⁻¹)
    (hpt : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹})
    (htail : {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source)
    (hr : AnalyticOnNhd ℝ (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹))
    (hreading : ∀ z ∈ p.target,
      baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z)
    (hbound : ∀ z ∈ p.target, ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖) :
    ∃ a : OpenPartialHomeomorph ℂ ℂ, ∃ ε δ S : ℝ,
      (∀ z, a z = coord (Function.update (remainder e) 0 0) z) ∧
      a 0 = 0 ∧ a.symm 0 = 0 ∧ 0 < ε ∧ 0 < δ ∧ 0 < S ∧
      ball 0 ε ⊆ a.source ∧ ball 0 δ ⊆ a.target ∧
      AnalyticOnNhd ℝ a (ball 0 ε) ∧ AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧
      HasFDerivAt a.symm (ContinuousLinearMap.id ℝ ℂ) 0 ∧
      (let Q := fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)
       AnalyticOnNhd ℝ Q (ball 0 δ) ∧ Q 0 = 0 ∧
       HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0 ∧
       (∀ ξ ∈ ball 0 δ, a.symm ξ = ξ * (1 + Q ξ)) ∧
       (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖Q ξ‖ ≤ C * ‖ξ‖ ^ 2 ∧ ‖fderiv ℝ Q ξ‖ ≤ C * ‖ξ‖ ∧
         ‖a.symm ξ - ξ‖ ≤ C * ‖ξ‖ ^ 3) ∧
       ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖iteratedFDeriv ℝ n a.symm ξ‖ ≤ C ∧ ‖iteratedFDeriv ℝ n Q ξ‖ ≤ C) ∧
      ∀ q ∈ D.endSet, S < frameRadius D q →
        q ∈ p.source ∧ p q ∈ a.source ∧
        (baseComplex (frameBase D q))⁻¹ ∈ ball 0 (δ / 2) ∧
        a (p q) = (baseComplex (frameBase D q))⁻¹ ∧
        a.symm ((baseComplex (frameBase D q))⁻¹) = p q := by
  let r := Function.update (remainder e) 0 0
  have hr0 : r 0 = 0 := by simp [r]
  have hra : AnalyticAt ℝ r 0 := hr 0 (by simpa only [mem_ball, dist_self] using hR)
  obtain ⟨a, ε, δ, ha, ha0, hai0, hε, hδ, hes, hδt, haa, hia, hre, him, _, hid⟩ :=
    exists_analytic_inverse hra
  let Q := fun ξ ↦ a.symm ξ * r (a.symm ξ)
  have hQa : AnalyticOnNhd ℝ Q (ball 0 δ) := by
    intro ξ hξ
    exact (hia ξ hξ).mul ((hre _ (him hξ)).comp (hia ξ hξ))
  have hQjet := relative_correction_zero_jet hra (hia 0 (by simpa using hδ)) hr0 hai0
  let S := max 1 (max (targetRadius D + valueConstant D)
    (max (ε⁻¹ + (2 * valueConstant D) * (targetRadius D)⁻¹) ((δ / 2)⁻¹)))
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hST : targetRadius D + valueConstant D ≤ S :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hSε : ε⁻¹ + (2 * valueConstant D) * (targetRadius D)⁻¹ ≤ S :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSδ : (δ / 2)⁻¹ ≤ S :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, ε, δ, S, ha, ha0, hai0, hε, hδ, hS, hes, hδt, haa, hia, hid, ?_, ?_⟩
  · change AnalyticOnNhd ℝ Q (ball 0 δ) ∧ Q 0 = 0 ∧ _
    refine ⟨hQa, hQjet.2.1, hQjet.2.2,
      fun ξ hξ ↦ inverse_factorization a ha hai0 (hδt hξ), ?_, ?_⟩
    · obtain ⟨C, hC, hc⟩ := AnalyticZeroJetBounds.exists_quadratic_bound hQa
        hQjet.2.1 hQjet.2.2.fderiv (half_pos hδ) (half_lt_self hδ)
      refine ⟨C, hC, fun ξ hξ ↦ ⟨(hc ξ hξ).1, (hc ξ hξ).2, ?_⟩⟩
      have hf := inverse_factorization a ha hai0 (hδt (closedBall_subset_ball (half_lt_self hδ) hξ))
      change a.symm ξ = ξ * (1 + Q ξ) at hf
      have he : a.symm ξ - ξ = ξ * Q ξ := by rw [hf]; ring
      rw [he, norm_mul]
      calc
        _ ≤ ‖ξ‖ * (C * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hc ξ hξ).1 (norm_nonneg ξ)
        _ = C * ‖ξ‖ ^ 3 := by ring
    · intro n
      obtain ⟨C, hC, hc⟩ := AnalyticRemainderExtension.exists_derivative_bound hia (half_lt_self hδ) n
      obtain ⟨B, hB, hb⟩ := AnalyticRemainderExtension.exists_derivative_bound hQa (half_lt_self hδ) n
      exact ⟨max C B, hC.trans (le_max_left _ _), fun ξ hξ ↦
        ⟨(hc ξ hξ).trans (le_max_left _ _), (hb ξ hξ).trans (le_max_right _ _)⟩⟩
  · intro q hq hfar
    have hqp : q ∈ p.source := htail ⟨hq, hST.trans_lt hfar⟩
    have hpq : p q ∈ p.target := p.map_source hqp
    have hpq' : p q ≠ 0 ∧ ‖p q‖ < (targetRadius D)⁻¹ := by rwa [hpt] at hpq
    have hw : baseComplex (frameBase D q) = (p q)⁻¹ + remainder e (p q) := by
      simpa only [p.left_inv hqp] using hreading (p q) hpq
    have hnw : ‖baseComplex (frameBase D q)‖ = frameRadius D q := by
      rw [baseComplex.norm_map, frameRadius_eq_norm]
    have hpε : ‖p q‖ < ε := norm_lt_of_pole_radius hpq'.2
      (mul_nonneg (by norm_num) (valueConstant_nonneg D)) hε
      (hbound (p q) hpq) hw (by rw [hnw]; exact hSε.trans_lt hfar)
    have hpa : p q ∈ a.source := hes (by simpa only [mem_ball, dist_zero_right] using hpε)
    have hξδ : (baseComplex (frameBase D q))⁻¹ ∈ ball 0 (δ / 2) := by
      simp only [mem_ball, dist_zero_right, norm_inv, hnw]
      exact (inv_lt_comm₀ (hS.trans hfar) (half_pos hδ)).mpr (hSδ.trans_lt hfar)
    have hap : a (p q) = (baseComplex (frameBase D q))⁻¹ := by
      rw [ha, ← reciprocal_eq r hpq'.1]
      change ((p q)⁻¹ + Function.update (remainder e) 0 0 (p q))⁻¹ = _
      rw [Function.update_of_ne hpq'.1, ← hw]
    exact ⟨hqp, hpa, hξδ, hap, by rw [← hap, a.left_inv hpa]⟩

/-- Original minimality and original regular end data construct an analytic
inverse of the reciprocal horizontal coordinate. It is identified with the
same physical chart on a whole radial tail, with all real derivative bounds
on a fixed smaller reciprocal disk. No inverse or asymptotic jet is assumed. -/
theorem exists_original_inverse (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ p : OpenPartialHomeomorph M ℂ,
    ∃ a : OpenPartialHomeomorph ℂ ℂ, ∃ ε δ S : ℝ,
      (∀ x, e x = coordinateMap u x) ∧ c = (physicalChart D).trans e ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹} ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      (∀ z ∈ p.target, baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z) ∧
      AnalyticOnNhd ℝ (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      (∀ z, a z = coord (Function.update (remainder e) 0 0) z) ∧
      a 0 = 0 ∧ a.symm 0 = 0 ∧ 0 < ε ∧ 0 < δ ∧ 0 < S ∧
      ball 0 ε ⊆ a.source ∧ ball 0 δ ⊆ a.target ∧
      AnalyticOnNhd ℝ a (ball 0 ε) ∧ AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧
      HasFDerivAt a.symm (ContinuousLinearMap.id ℝ ℂ) 0 ∧
      (let Q := fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)
       AnalyticOnNhd ℝ Q (ball 0 δ) ∧ Q 0 = 0 ∧
       HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0 ∧
       (∀ ξ ∈ ball 0 δ, a.symm ξ = ξ * (1 + Q ξ)) ∧
       (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖Q ξ‖ ≤ C * ‖ξ‖ ^ 2 ∧ ‖fderiv ℝ Q ξ‖ ≤ C * ‖ξ‖ ∧
         ‖a.symm ξ - ξ‖ ≤ C * ‖ξ‖ ^ 3) ∧
       ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖iteratedFDeriv ℝ n a.symm ξ‖ ≤ C ∧ ‖iteratedFDeriv ℝ n Q ξ‖ ≤ C) ∧
      ∀ q ∈ D.endSet, S < frameRadius D q →
        q ∈ p.source ∧ p q ∈ a.source ∧
        (baseComplex (frameBase D q))⁻¹ ∈ ball 0 (δ / 2) ∧
        a (p q) = (baseComplex (frameBase D q))⁻¹ ∧
        a.symm ((baseComplex (frameBase D q))⁻¹) = p q := by
  obtain ⟨u, e, c, p, ψ, h₁, h₂, heq, hceq, _, het, hcs, _, _, _, _, _, _, _, _, _,
    _, _, hR, _, hp, hpi, hps, hpt, htail, hpc, hpic, _, _, _, _, hr, _, _, _, hdata⟩ :=
    RegularEndPoleNormalForm.exists_original_pole_normal_form D hE hminimal
  have hreading (z : ℂ) (hz : z ∈ p.target) :
      baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
    obtain ⟨_, hh, _, _, hf, _⟩ := hdata z hz
    rw [hh, hf, one_div, add_zero]
    ring
  obtain ⟨a, ε, δ, S, hrest⟩ := exists_inverse_for_chart D e p hR hpt htail hr hreading
    (fun z hz ↦ (hdata z hz).2.2.2.2.2.1)
  exact ⟨u, e, c, p, a, ε, δ, S, heq, hceq, het, hcs, hp, hpi, hps, hpt, hpc, hpic,
    hreading, hr, hrest⟩

end SteklovLean.RegularEndReciprocalCoordinate

/-- info: 'SteklovLean.RegularEndReciprocalCoordinate.exists_original_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndReciprocalCoordinate.exists_original_inverse

/-- info: 'SteklovLean.RegularEndReciprocalCoordinate.exists_inverse_for_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndReciprocalCoordinate.exists_inverse_for_chart
