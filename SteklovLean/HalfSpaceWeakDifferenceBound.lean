module

public import SteklovLean.HalfSpaceDifferenceSegment
public import SteklovLean.HalfSpaceDifferenceConvergence
public import SteklovLean.IntrinsicL2NormLimit
public import SteklovLean.SobolevW12

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceWeakDifferenceBound
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference HalfSpaceWithinGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- Scalar L2 error convergence gives convergence of actual squared integrals. -/
theorem integral_sq_tendsto {u : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hu : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 ν).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in upperHalfPlane, (u n x)^2) atTop (𝓝 (∫ x in upperHalfPlane, (f x)^2)) := by
  have hd (n : ℕ) :
      eLpNorm (fun x ↦ ‖u n x - f x‖) 2 ν = eLpNorm (fun x ↦ u n x - f x) 2 ν :=
    eLpNorm_norm (u n - f) ((hu n).sub hf).aestronglyMeasurable
  have hn := IntrinsicL2NormLimit.tendsto ν u f (fun n ↦ (hu n).norm) hf.norm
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
theorem integral_sq {u : ℕ → CoordinatePlane → ℝ} {f G : CoordinatePlane → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) upperHalfPlane)
    (huL : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 ν).toReal) atTop (𝓝 0))
    (hD : ∀ n, MemLp (withinPartial (u n) 1) 2 ν)
    (hG : MemLp G 2 ν)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (u n) 1 x - G x)
      2 ν).toReal) atTop (𝓝 0)) (h : ℝ) :
    MemLp (difference f h) 2 ν ∧
    (∫ x in upperHalfPlane, (difference f h x)^2) ≤ ∫ x in upperHalfPlane, (G x)^2 := by
  have hq := memLp hf h
  have hleft := integral_sq_tendsto (fun n ↦ memLp (huL n) h) hq
    (HalfSpaceDifferenceConvergence.tendsto huL hf hv h)
  have hright := integral_sq_tendsto hD hG hd
  exact ⟨hq, le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall (fun n ↦ (HalfSpaceDifferenceSegment.integral_sq (u n) (hu n) (hD n) h).2))⟩

end SteklovLean.HalfSpaceWeakDifferenceBound

/-- info: 'SteklovLean.HalfSpaceWeakDifferenceBound.integral_sq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakDifferenceBound.integral_sq_tendsto

/-- info: 'SteklovLean.HalfSpaceWeakDifferenceBound.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakDifferenceBound.integral_sq
