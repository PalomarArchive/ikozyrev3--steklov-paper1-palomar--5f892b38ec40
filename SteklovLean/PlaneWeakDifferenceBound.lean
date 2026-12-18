module

public import SteklovLean.PlaneDifferenceSegment
public import SteklovLean.PlaneDifferenceConvergence
public import SteklovLean.IntrinsicL2NormLimit
public import SteklovLean.SobolevW12

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace SteklovLean.PlaneWeakDifferenceBound
open PlaneDifferenceIntegration

/-- Scalar L2 error convergence gives convergence of actual squared integrals. -/
theorem integral_sq_tendsto {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, (u n x)^2) atTop (𝓝 (∫ x, (f x)^2)) := by
  have hd (n : ℕ) :
      eLpNorm (fun x ↦ ‖u n x - f x‖) 2 volume = eLpNorm (fun x ↦ u n x - f x) 2 volume :=
    eLpNorm_norm (u n - f) ((hu n).sub hf).aestronglyMeasurable
  have hn := IntrinsicL2NormLimit.tendsto volume u f (fun n ↦ (hu n).norm) hf.norm
    (fun n ↦ ((hu n).sub hf).norm) (by simpa only [hd] using ht)
  have hnorm (n : ℕ) := eLpNorm_norm (p := 2) (u n) (hu n).aestronglyMeasurable
  simp only [hnorm,
    eLpNorm_norm _ hf.aestronglyMeasurable] at hn
  have hp := hn.pow 2
  rw [MS.eLpNorm_toReal_sq hf] at hp
  exact hp.congr (fun n ↦ MS.eLpNorm_toReal_sq (hu n))

/-- The uniform directional difference bound passes to a genuine H1 limit.
There is no differentiability assumption on the limiting scalar and no factor
1/abs(h); the constant is one for every signed step. -/
theorem integral_sq {u : ℕ → ℝ × ℝ → ℝ} {f G : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (v : ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n, MemLp (fun x ↦ fderiv ℝ (u n) x v) 2 volume)
    (hG : MemLp G 2 volume)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x v - G x)
      2 volume).toReal) atTop (𝓝 0)) (h : ℝ) :
    MemLp (quotient f v h) 2 volume ∧
    (∫ x, (quotient f v h x)^2) ≤ ∫ x, (G x)^2 := by
  have hq := PlaneDifferenceIntegration.memLp hf v h
  have hleft := integral_sq_tendsto (fun n ↦ PlaneDifferenceIntegration.memLp (huL n) v h) hq
    (PlaneDifferenceConvergence.tendsto huL hf hv v h)
  have hright := integral_sq_tendsto hD hG hd
  exact ⟨hq, le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall (fun n ↦ (PlaneDifferenceSegment.integral_sq (u n) (hu n) v (hD n) h).2))⟩

end SteklovLean.PlaneWeakDifferenceBound

/-- info: 'SteklovLean.PlaneWeakDifferenceBound.integral_sq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakDifferenceBound.integral_sq_tendsto

/-- info: 'SteklovLean.PlaneWeakDifferenceBound.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakDifferenceBound.integral_sq
