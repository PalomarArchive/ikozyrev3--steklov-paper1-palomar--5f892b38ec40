module

public import SteklovLean.HalfSpaceWeakFirstApprox
public import SteklovLean.HalfSpaceWeakDifferenceBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.HalfSpaceFirstApproxDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- The scalar differences of an actual first-order approximation are
bounded by its first-jet energy for every signed step. The limiting function
need not have any classical derivative or second weak derivative. -/
theorem integral_sq {V : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    (S : HalfSpaceWeakFirstApprox.Approx V J) (a : ℝ) :
    MemLp (difference V a) 2 ν ∧
      (∫ x in upperHalfPlane, (difference V a x)^2) ≤
        ∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2 := by
  have hs (n : ℕ) : ContDiffOn ℝ 1 (S.seq n) upperHalfPlane :=
    ((S.seq_contDiff n).of_le (by simp)).contDiffOn
  have hd : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ withinPartial (S.seq n) 1 x - J 1 x) 2 ν).toReal) atTop (𝓝 0) := by
    apply (S.tendsto_first 1).congr
    intro n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial, ((S.seq_contDiff n).differentiable (by simp) x).fderivWithin
      (uniqueDiffOn_upper x hx)]
  obtain ⟨hL, hb⟩ := HalfSpaceWeakDifferenceBound.integral_sq hs S.seq_value_memLp
    S.value_memLp S.tendsto_value
    (fun n ↦ memLp_withinPartial (hs n) (S.seq_hasCompactSupport n) 1 2)
    (S.first_memLp 1) hd a
  have hi : Integrable (fun x ↦ ∑ i : Fin 2, (J i x)^2) ν := by
    apply ((S.first_memLp 0).integrable_sq.add (S.first_memLp 1).integrable_sq).congr
    filter_upwards [] with x
    simp only [Fin.sum_univ_two, Pi.add_apply]
  refine ⟨hL, hb.trans (integral_mono (S.first_memLp 1).integrable_sq hi ?_)⟩
  intro x
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (J 0 x)]

end SteklovLean.HalfSpaceFirstApproxDifference

/-- info: 'SteklovLean.HalfSpaceFirstApproxDifference.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFirstApproxDifference.integral_sq
