module

public import SteklovLean.HalfSpaceWeakTestLimit
public import SteklovLean.HalfSpaceDoubleDifferenceConvergence

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.HalfSpaceDoubleDifferenceLimit
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- The exact fixed-step equation passes from the original approximants to the
original scalar/first weak data, with the complete cutoff derivative retained. -/
theorem equation (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hR : MemLp R 2 ν)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    (hfreg : ∀ n, ContDiffOn ℝ 2 (f n) upperHalfPlane) (hfc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) i x - J i x) 2 ν).toReal)
      atTop (𝓝 0)) (a : ℝ)
    (H : ∀ n, let φ := difference (fun x ↦ (η x)^2 * difference (f n) a x) (-a)
      (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * withinPartial φ i x) =
        ∫ x in upperHalfPlane, R x * φ x) :
    let c := fun x ↦ (η x)^2
    let V := difference (fun x ↦ c x * difference g a x) (-a)
    let W := fun i ↦ difference (fun x ↦ c x * difference (J i) a x +
      fderiv ℝ c x (coordinateAxis i) * difference g a x) (-a)
    Integrable (fun x ↦ ∑ i : Fin 2, A i x * W i x) ν ∧ Integrable (fun x ↦ R x * V x) ν ∧
      (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * W i x) = ∫ x in upperHalfPlane, R x * V x := by
  intro c V W
  have hc : ContDiff ℝ 1 c := (hη.pow 2).of_le (by norm_num)
  have hcc : HasCompactSupport c := by
    have hh := hηc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at hh
    simpa only [c, pow_two] using hh
  have hct : MemLp c ⊤ ν := hc.continuous.memLp_top_of_hasCompactSupport hcc ν
  have hd (i : Fin 2) (n : ℕ) := memLp_withinPartial ((hfreg n).of_le (by norm_num)) (hfc n) i 2
  have hdc (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ c x (coordinateAxis i)) ⊤ ν :=
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hcc.fderiv_apply ℝ (coordinateAxis i)) ν
  have hW (i : Fin 2) : MemLp (W i) 2 ν :=
    memLp ((hct.fun_mul (memLp (hJ i) a)).add ((hdc i).fun_mul (memLp hg a))) (-a)
  obtain ⟨hV, hVn, hVt⟩ := HalfSpaceDoubleDifferenceConvergence.value η hη.continuous hηc hf hg ht a
  have hfirst (i : Fin 2) := HalfSpaceDoubleDifferenceConvergence.first c hc hcc hfreg i
    hf hg (hd i) (hJ i) ht (htd i) a
  exact HalfSpaceWeakTestLimit.equation A R hA hR hVn hV
    (fun i ↦ (hfirst i).1) hW hVt (fun i ↦ (hfirst i).2) H

end SteklovLean.HalfSpaceDoubleDifferenceLimit

/-- info: 'SteklovLean.HalfSpaceDoubleDifferenceLimit.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDoubleDifferenceLimit.equation
