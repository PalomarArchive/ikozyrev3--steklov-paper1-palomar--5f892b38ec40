module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! # Global exterior injectivity and image inclusion from actual error bounds

A bounded perturbation of the identity with derivative norm less than one on
an exterior region is injective on a farther tail. Contraction on a closed ball
constructs a preimage for every point of a still farther target exterior.
-/
noncomputable section
open Set Metric
namespace SteklovLean.ExteriorNearIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem ball_exterior {R B : ℝ} {x z : E} (hx : R + B < ‖x‖)
    (hz : z ∈ closedBall x B) : R < ‖z‖ := by
  have hd : ‖z - x‖ ≤ B := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hn := norm_sub_norm_le x z
  rw [norm_sub_rev] at hn
  linarith

/-- Bounded value error forces any possible collision to be close enough for
the derivative estimate to apply on its full joining segment. -/
theorem injOn_exterior {g : E → E} {R B : ℝ} (hB : 0 ≤ B)
    {q : NNReal} (hq : q < 1)
    (hf : ∀ x, R < ‖x‖ → DifferentiableAt ℝ (fun z ↦ g z - z) x)
    (hd : ∀ x, R < ‖x‖ → ‖fderiv ℝ (fun z ↦ g z - z) x‖ ≤ q)
    (hv : ∀ x, R < ‖x‖ → ‖g x - x‖ ≤ B) :
    InjOn g {x | R + 2 * B < ‖x‖} := by
  intro x hx y hy heq
  have hxR : R < ‖x‖ := by change R + 2 * B < ‖x‖ at hx; linarith
  have hyR : R < ‖y‖ := by change R + 2 * B < ‖y‖ at hy; linarith
  have hdist : ‖y - x‖ ≤ 2 * B := by
    calc
      _ = ‖(g x - x) - (g y - y)‖ := by rw [heq]; congr 1; abel
      _ ≤ ‖g x - x‖ + ‖g y - y‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hv x hxR, hv y hyR]
  have hball (z : E) (hz : z ∈ closedBall x (2 * B)) : R < ‖z‖ := ball_exterior hx hz
  have hm := (convex_closedBall x (2 * B)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hf z (hball z hz)) (fun z hz ↦ hd z (hball z hz))
    (mem_closedBall_self (by positivity))
    (show y ∈ closedBall x (2 * B) by simpa only [mem_closedBall, dist_eq_norm] using hdist)
  have he : (g y - y) - (g x - x) = x - y := by rw [heq]; abel
  rw [he, norm_sub_rev] at hm
  have hqr : (q : ℝ) < 1 := by exact_mod_cast hq
  have hz : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

variable [CompleteSpace E]

/-- Every point outside R+3B has an actual preimage outside the injectivity
tail R+2B. The preimage is constructed by contraction, not assumed. -/
theorem exterior_subset_image {g : E → E} {R B : ℝ} (hB : 0 ≤ B)
    {q : NNReal} (hq : q < 1)
    (hf : ∀ x, R < ‖x‖ → DifferentiableAt ℝ (fun z ↦ g z - z) x)
    (hd : ∀ x, R < ‖x‖ → ‖fderiv ℝ (fun z ↦ g z - z) x‖ ≤ q)
    (hv : ∀ x, R < ‖x‖ → ‖g x - x‖ ≤ B) :
    {y | R + 3 * B < ‖y‖} ⊆ g '' {x | R + 2 * B < ‖x‖} := by
  intro y hy
  have hyR : R + B < ‖y‖ := by change R + 3 * B < ‖y‖ at hy; linarith
  have hball (z : E) (hz : z ∈ closedBall y B) : R < ‖z‖ := ball_exterior hyR hz
  let S := closedBall y B
  let T : S → S := fun x ↦ ⟨y - (g x.1 - x.1), by
    change dist (y - (g x.1 - x.1)) y ≤ B
    rw [dist_eq_norm]
    simpa only [sub_sub_cancel_left, norm_neg] using hv x.1 (hball x.1 x.2)⟩
  let : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let : Nonempty S := ⟨⟨y, mem_closedBall_self hB⟩⟩
  have hcontract : ContractingWith q T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    have hm := (convex_closedBall y B).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hf z (hball z hz)) (fun z hz ↦ hd z (hball z hz)) b.2 a.2
    change dist (y - (g a.1 - a.1)) (y - (g b.1 - b.1)) ≤ (q : ℝ) * dist a.1 b.1
    rw [dist_eq_norm, dist_eq_norm]
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hm
  let x := hcontract.fixedPoint T
  have hfix := congrArg Subtype.val (hcontract.fixedPoint_isFixedPt (f := T))
  have hx : g x.1 = y := by
    change y - (g x.1 - x.1) = x.1 at hfix
    calc
      g x.1 = x.1 + (g x.1 - x.1) := by abel
      _ = y := (sub_eq_iff_eq_add.mp hfix).symm
  refine ⟨x.1, ?_, hx⟩
  exact ball_exterior (R := R + 2 * B) (by change R + 3 * B < ‖y‖ at hy; linarith) x.2

end SteklovLean.ExteriorNearIdentity

/-- info: 'SteklovLean.ExteriorNearIdentity.injOn_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorNearIdentity.injOn_exterior

/-- info: 'SteklovLean.ExteriorNearIdentity.exterior_subset_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorNearIdentity.exterior_subset_image
