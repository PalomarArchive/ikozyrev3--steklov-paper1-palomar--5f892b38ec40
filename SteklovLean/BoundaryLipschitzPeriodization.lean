module

public import SteklovLean.BoundaryLinePeriodization
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Lipschitz control under the actual boundary periodization

Matching endpoint values allow a Lipschitz function on a fundamental interval
to descend with the same constant for the circle's quotient metric. The proof
controls both arcs, including pairs that cross the cut in the angular parameter.
-/

noncomputable section

open Set Function
open scoped NNReal Topology

namespace SteklovLean.BoundaryLipschitzPeriodization

private theorem ordered_circle_bound {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc 0 T)) (hend : f 0 = f T)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    dist (f x) (f y) ≤ L * dist (x : AddCircle T) (y : AddCircle T) := by
  have hxI : x ∈ Icc 0 T := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Icc 0 T := ⟨hx.trans hxy, hy⟩
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hdT : y - x ≤ T := by linarith
  have hdist : dist (x : AddCircle T) (y : AddCircle T) = ‖((y - x : ℝ) : AddCircle T)‖ := by
    rw [dist_comm, dist_eq_norm, AddCircle.coe_sub]
  rw [hdist]
  by_cases hhalf : y - x ≤ T / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff T hT.ne').mpr
      (by rwa [abs_of_nonneg hd, abs_of_pos hT]), abs_of_nonneg hd]
    have h := hf.dist_le_mul x hxI y hyI
    have hxyDist : dist x y = y - x := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hd]
    rw [hxyDist] at h
    exact h
  · have hshift : (((y - x - T : ℝ) : AddCircle T)) = ((y - x : ℝ) : AddCircle T) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← hshift, (AddCircle.norm_coe_eq_abs_iff T hT.ne').mpr
      (by rw [abs_of_nonpos (by linarith), abs_of_pos hT]; linarith),
      abs_of_nonpos (by linarith : y - x - T ≤ 0)]
    have h0 := hf.dist_le_mul x hxI 0 ⟨le_rfl, hT.le⟩
    have hT' := hf.dist_le_mul T ⟨hT.le, le_rfl⟩ y hyI
    have htri := dist_triangle (f x) (f 0) (f y)
    rw [hend] at htri
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx] at h0
    have hyDist : dist T y = T - y := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)]
    rw [hyDist] at hT'
    rw [hend] at h0
    linarith

/-- A Lipschitz function with matching endpoint values descends to the
actual quotient metric of the circle with the same Lipschitz constant. -/
theorem liftIoc_lipschitzWith {T : ℝ} [hT : Fact (0 < T)]
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f (Icc 0 T))
    (hend : f 0 = f T) : LipschitzWith L (AddCircle.liftIoc T 0 f) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  let x := AddCircle.equivIoc T 0 θ
  let y := AddCircle.equivIoc T 0 φ
  have hx : (x : ℝ) ∈ Icc 0 T := ⟨x.property.1.le, by simpa using x.property.2⟩
  have hy : (y : ℝ) ∈ Icc 0 T := ⟨y.property.1.le, by simpa using y.property.2⟩
  change dist (f x) (f y) ≤ L * dist θ φ
  have hθ : ((x : ℝ) : AddCircle T) = θ := AddCircle.coe_equivIoc
  have hφ : ((y : ℝ) : AddCircle T) = φ := AddCircle.coe_equivIoc
  rw [← hθ, ← hφ]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact ordered_circle_bound hT.out hf hend hx.1 hxy hy.2
  · rw [dist_comm (f x), dist_comm (x : AddCircle T)]
    exact ordered_circle_bound hT.out hf hend hy.1 hyx hx.2

/-- Actual circle coefficient in the same angular parameter used by the
real L² and Fourier traces. -/
def periodize (scale : ℝ) (f : ℝ → ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  f (BoundaryLinePeriodization.parameter scale θ)

theorem periodize_eq_liftIoc (scale : ℝ) (f : ℝ → ℝ) :
    periodize scale f = AddCircle.liftIoc (2 * Real.pi) 0
      (fun t ↦ f (scale * (t - Real.pi))) := rfl

/-- A line Lipschitz bound descends through the actual scaled boundary
parameter when the two endpoint values match. -/
theorem periodize_lipschitzWith {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {scale : ℝ} (hend : f (-scale * Real.pi) = f (scale * Real.pi)) :
    LipschitzWith (L * ‖scale‖₊) (periodize scale f) := by
  have ha : LipschitzWith ‖scale‖₊ (fun t : ℝ ↦ scale * (t - Real.pi)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
    rw [show scale * (x - Real.pi) - scale * (y - Real.pi) = scale * (x - y) by ring,
      abs_mul]
  rw [periodize_eq_liftIoc]
  apply liftIoc_lipschitzWith (hf.comp ha).lipschitzOnWith
  change f (scale * (0 - Real.pi)) = f (scale * (2 * Real.pi - Real.pi))
  rw [show scale * (0 - Real.pi) = -scale * Real.pi by ring,
    show scale * (2 * Real.pi - Real.pi) = scale * Real.pi by ring]
  exact hend

end SteklovLean.BoundaryLipschitzPeriodization

section AxiomCheck

/-- info: 'SteklovLean.BoundaryLipschitzPeriodization.liftIoc_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLipschitzPeriodization.liftIoc_lipschitzWith

/-- info: 'SteklovLean.BoundaryLipschitzPeriodization.periodize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLipschitzPeriodization.periodize

/-- info: 'SteklovLean.BoundaryLipschitzPeriodization.periodize_eq_liftIoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLipschitzPeriodization.periodize_eq_liftIoc

/-- info: 'SteklovLean.BoundaryLipschitzPeriodization.periodize_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLipschitzPeriodization.periodize_lipschitzWith

end AxiomCheck
