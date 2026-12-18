module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

/-!
# Bounded unit sublevels of positive bilinear forms

On a nontrivial finite-dimensional real normed space, the unit sublevel of a
continuous strictly positive bilinear form is von Neumann bounded.  This is
the pointwise boundedness field needed to package a smooth positive tensor as
a Mathlib Riemannian metric.
-/

noncomputable section

open Bornology Metric Set Topology

namespace SteklovLean.PositiveBilinearVonNBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- A continuous strictly positive bilinear form has a von Neumann bounded
open unit sublevel. -/
theorem isVonNBounded_unit_sublevel
    (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < A v v) :
    IsVonNBounded ℝ {v : E | A v v < 1} := by
  let S : Set E := sphere 0 1
  have hScompact : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := by
    obtain ⟨e : E, he⟩ := exists_ne (0 : E)
    refine ⟨‖e‖⁻¹ • e, ?_⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr he
  have hcont : Continuous (fun v : E ↦ A v v) :=
    A.continuous.clm_apply continuous_id
  obtain ⟨u, huS, humin⟩ :=
    hScompact.exists_isMinOn hSne hcont.continuousOn
  have hunorm : ‖u‖ = 1 := by
    simpa [S, mem_sphere, dist_zero_right] using huS
  have hu0 : u ≠ 0 := by
    intro hu
    simp [hu] at hunorm
  have hAu : 0 < A u u := hpos u hu0
  let C : ℝ := max 1 (1 / (A u u))
  apply (NormedSpace.isVonNBounded_ball ℝ E C).subset
  intro v hv
  rw [mem_ball, dist_zero_right]
  by_cases hv0 : v = 0
  · subst v
    simpa only [norm_zero, C] using (show (0 : ℝ) < max 1 (1 / (A u u)) from
      lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : E := ‖v‖⁻¹ • v
    have hwnorm : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hwS : w ∈ S := by
      simp [S, hwnorm]
    have hmin : A u u ≤ A w w := humin hwS
    have hscale : A w w = ‖v‖⁻¹ * ‖v‖⁻¹ * A v v := by
      simp [w, map_smul, smul_eq_mul]
      ring
    have hcoercive : A u u * ‖v‖ ^ 2 ≤ A v v := by
      rw [hscale] at hmin
      calc
        A u u * ‖v‖ ^ 2 ≤
            (‖v‖⁻¹ * ‖v‖⁻¹ * A v v) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        _ = A v v := by
          field_simp
    have hcoercive_lt : A u u * ‖v‖ ^ 2 < 1 :=
      lt_of_le_of_lt hcoercive hv
    have hnormlt : ‖v‖ < C := by
      by_contra hnot
      have hCle : C ≤ ‖v‖ := le_of_not_gt hnot
      have hone : 1 ≤ ‖v‖ := (le_max_left 1 (1 / (A u u))).trans hCle
      have hinv : 1 / (A u u) ≤ ‖v‖ :=
        (le_max_right 1 (1 / (A u u))).trans hCle
      have hmul : 1 ≤ A u u * ‖v‖ := by
        rw [div_le_iff₀ hAu] at hinv
        simpa [mul_comm] using hinv
      nlinarith [norm_nonneg v]
    exact hnormlt

/-- Equivalence-invariant form for a seminormed source.  This is useful for
manifold tangent fibres, whose canonical topology is presented through a
continuous linear equivalence with the normed model space. -/
theorem isVonNBounded_unit_sublevel_of_equiv
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F]
    (e : V ≃L[ℝ] F) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v : V, v ≠ 0 → 0 < A v v) :
    IsVonNBounded ℝ {v : V | A v v < 1} := by
  let innerArrow : (V →L[ℝ] ℝ) ≃L[ℝ] (F →L[ℝ] ℝ) :=
    e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let formArrow : (V →L[ℝ] V →L[ℝ] ℝ) ≃L[ℝ]
      (F →L[ℝ] F →L[ℝ] ℝ) := e.arrowCongr innerArrow
  let B : F →L[ℝ] F →L[ℝ] ℝ := formArrow A
  have hBpos : ∀ u : F, u ≠ 0 → 0 < B u u := by
    intro u hu
    apply hpos
    simpa using e.symm.injective.ne hu
  have hB : IsVonNBounded ℝ {u : F | B u u < 1} :=
    isVonNBounded_unit_sublevel B hBpos
  apply (hB.image e.symm.toContinuousLinearMap).subset
  intro v hv
  refine ⟨e v, ?_, ?_⟩
  · simpa [B, formArrow, innerArrow] using hv
  · exact e.symm_apply_apply v

end SteklovLean.PositiveBilinearVonNBounded

section AxiomCheck

open SteklovLean.PositiveBilinearVonNBounded

/-- info: 'SteklovLean.PositiveBilinearVonNBounded.isVonNBounded_unit_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isVonNBounded_unit_sublevel

end AxiomCheck
