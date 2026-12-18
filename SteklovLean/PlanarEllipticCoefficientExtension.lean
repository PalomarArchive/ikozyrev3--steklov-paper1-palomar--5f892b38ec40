module

public import SteklovLean.HalfBallScalarExtension
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-! # Extending a planar elliptic coefficient across a flat boundary

Extend the four actual scalar entries, symmetrize, and shrink the ball using
continuity of the first principal minor and determinant. No elliptic extension
is assumed as input.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology Matrix

namespace SteklovLean.PlanarEllipticCoefficientExtension

open PlanarFluxReflection PlanarFluxOneSided HalfBallScalarExtension

/-- The two principal minors certify positivity of a real symmetric 2x2 matrix. -/
theorem posDef_of_minors {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : A.IsSymm) (h00 : 0 < A 0 0) (hd : 0 < A.det) : A.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · ext i j
    exact hs.apply i j
  · intro x hx
    have hs10 : A 1 0 = A 0 1 := hs.apply 0 1
    have hident : A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) =
        (A 0 0 * x 0 + A 0 1 * x 1)^2 + A.det * (x 1)^2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        star_trivial, Matrix.det_fin_two, hs10]
      ring
    have hpos : 0 < (A 0 0 * x 0 + A 0 1 * x 1)^2 + A.det * (x 1)^2 := by
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          fin_cases i <;> assumption
        simpa only [h1, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
          sq_pos_of_ne_zero (mul_ne_zero h00.ne' h0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h1))
    rw [← hident] at hpos
    exact (mul_pos_iff_of_pos_left h00).mp hpos

/-- Construct a symmetric C2 positive-definite continuation on a full ball
which retains every original coefficient on the physical half-ball. -/
theorem exists_extension {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    {p : Plane} {R : ℝ} (hp : p.1 = 0) (hR : 0 < R)
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ A z i j) (halfBall p R))
    (hs : ∀ z ∈ halfBall p R, (A z).IsSymm) (hpos : (A p).PosDef) :
    ∃ r, 0 < r ∧ r < R ∧ ∃ B : Plane → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, ContDiffOn ℝ 2 (fun z ↦ B z i j) (ball p r)) ∧
      EqOn B A (halfBall p r) ∧ (∀ z ∈ ball p r, (B z).PosDef) := by
  have hex (i j : Fin 2) := HalfBallScalarExtension.exists_extension hp hR (hA i j)
  choose B hB hBA hDB using hex
  let C : Plane → Matrix (Fin 2) (Fin 2) ℝ := fun z i j ↦ (B i j z + B j i z) / 2
  have hC (i j : Fin 2) : ContDiffOn ℝ 2 (fun z ↦ C z i j) (ball p (R / 12)) :=
    ((hB i j).add (hB j i)).div_const 2
  have hsub : halfBall p (R / 12) ⊆ halfBall p R := by
    intro z hz
    exact ⟨hz.1, lt_trans hz.2 (by linarith : R / 12 < R)⟩
  have hCA : EqOn C A (halfBall p (R / 12)) := by
    intro z hz
    ext i j
    dsimp only [C]
    rw [hBA i j hz, hBA j i hz]
    dsimp only
    rw [(hs z (hsub hz)).apply i j]
    ring
  have hCs (z : Plane) : (C z).IsSymm := by
    ext i j
    change (B j i z + B i j z) / 2 = (B i j z + B j i z) / 2
    rw [add_comm]
  have hpball : p ∈ ball p (R / 12) := mem_ball_self (by positivity)
  have hCp : C p = A p := hCA ⟨by change 0 ≤ p.1; simp [hp], hpball⟩
  have h00 : 0 < C p 0 0 := by rw [hCp]; exact hpos.diag_pos
  have hdet : 0 < (C p).det := by rw [hCp]; exact hpos.det_pos
  have hc00 := ((hC 0 0).continuousOn.continuousAt (isOpen_ball.mem_nhds hpball))
  have hcdet : ContinuousAt (fun z ↦ (C z).det) p := by
    have h := (((hC 0 0).continuousOn.mul (hC 1 1).continuousOn).sub
      ((hC 0 1).continuousOn.mul (hC 1 0).continuousOn)).continuousAt
        (isOpen_ball.mem_nhds hpball)
    change ContinuousAt (fun z ↦ C z 0 0 * C z 1 1 - C z 0 1 * C z 1 0) p at h
    simpa only [Matrix.det_fin_two] using h
  have hn : {z | 0 < C z 0 0 ∧ 0 < (C z).det} ∈ 𝓝 p :=
    (hc00.eventually (Ioi_mem_nhds h00)).and (hcdet.eventually (Ioi_mem_nhds hdet))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min δ (R / 12) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; have := min_le_left δ (R / 12); linarith
  have hrR : r < R / 12 := by dsimp [r]; have := min_le_right δ (R / 12); linarith
  refine ⟨r, hr, hrR.trans (by linarith), C, ?_, ?_, ?_⟩
  · exact fun i j ↦ (hC i j).mono (ball_subset_ball hrR.le)
  · intro z hz
    exact hCA ⟨hz.1, hz.2.trans hrR⟩
  · intro z hz
    have hzpos := hδsub (hz.trans hrδ)
    exact posDef_of_minors (hCs z) hzpos.1 hzpos.2

end SteklovLean.PlanarEllipticCoefficientExtension

/-- info: 'SteklovLean.PlanarEllipticCoefficientExtension.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarEllipticCoefficientExtension.exists_extension
