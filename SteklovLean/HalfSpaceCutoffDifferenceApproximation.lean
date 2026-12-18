module

public import SteklovLean.HalfSpaceDoubleDifferenceConvergence

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceCutoffDifferenceApproximation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference HalfSpaceDoubleDifferenceConvergence
local notation "ν" => volume.restrict upperHalfPlane

/-- Retain actual C1-within approximants for the inner cutoff difference,
including L2 value and full Leibniz first-derivative convergence. -/
theorem approximation (c : CoordinatePlane → ℝ) (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c)
    {f : ℕ → CoordinatePlane → ℝ} {g J : CoordinatePlane → ℝ}
    (hreg : ∀ n, ContDiffOn ℝ 2 (f n) upperHalfPlane) (i : Fin 2)
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hd : ∀ n, MemLp (withinPartial (f n) i) 2 ν) (hJ : MemLp J 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) i x - J x) 2 ν).toReal) atTop (𝓝 0))
    (a : ℝ) :
    let Q := fun n x ↦ c x * difference (f n) a x
    let L := fun x ↦ c x * difference J a x + fderiv ℝ c x (coordinateAxis i) * difference g a x
    let V := fun x ↦ c x * difference g a x
    MemLp V 2 ν ∧ MemLp L 2 ν ∧
      (∀ n, ContDiffOn ℝ 1 (Q n) upperHalfPlane) ∧
      (∀ n, MemLp (Q n) 2 ν) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ Q n x - V x) 2 ν).toReal) atTop (𝓝 0) ∧
      (∀ n, MemLp (withinPartial (Q n) i) 2 ν) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (Q n) i x - L x) 2 ν).toReal)
        atTop (𝓝 0) := by
  intro Q L V
  let dc := fun x ↦ fderiv ℝ c x (coordinateAxis i)
  have hct : MemLp c ⊤ ν := hc.continuous.memLp_top_of_hasCompactSupport hcc ν
  have hdct : MemLp dc ⊤ ν :=
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hcc.fderiv_apply ℝ (coordinateAxis i)) ν
  obtain ⟨hLm, hLmn, hLt⟩ := L2BoundedMultiplierConvergence.tendsto ν hct
    (fun n ↦ memLp (hd n) a) (memLp hJ a) (HalfSpaceDifferenceConvergence.tendsto hd hJ htd a)
  obtain ⟨hRm, hRmn, hRt⟩ := L2BoundedMultiplierConvergence.tendsto ν hdct
    (fun n ↦ memLp (hf n) a) (memLp hg a) (HalfSpaceDifferenceConvergence.tendsto hf hg ht a)
  have hsum := L2SumConvergence.tendsto ν hLmn hLm hRmn hRm hLt hRt
  have hqreg (n : ℕ) : ContDiffOn ℝ 1 (Q n) upperHalfPlane :=
    hc.contDiffOn.mul ((EnergyBoundaryC2Tests.difference_c2 (hreg n) a).of_le (by norm_num))
  have he (n : ℕ) : withinPartial (Q n) i =ᵐ[ν]
      (fun x ↦ c x * difference (withinPartial (f n) i) a x + dc x * difference (f n) a x) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    rw [within_mul c hc ((EnergyBoundaryC2Tests.difference_c2 (hreg n) a).of_le (by norm_num)) i hx,
      HalfSpaceDifferenceDerivative.within ((hreg n).of_le (by norm_num)) a i hx]
    simp only [dc, mul_comm]
  have hdm (n : ℕ) : MemLp (withinPartial (Q n) i) 2 ν :=
    ((hLmn n).add (hRmn n)).ae_eq (he n).symm
  have hLtend : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (Q n) i x - L x) 2 ν).toReal)
      atTop (𝓝 0) := by
    apply hsum.congr
    intro n
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_ae ((he n).symm.sub (Filter.EventuallyEq.rfl))
  obtain ⟨hV, hVn, hVt⟩ := L2BoundedMultiplierConvergence.tendsto ν hct
    (fun n ↦ memLp (hf n) a) (memLp hg a) (HalfSpaceDifferenceConvergence.tendsto hf hg ht a)
  exact ⟨hV, hLm.add hRm, hqreg, hVn, hVt, hdm, hLtend⟩

end SteklovLean.HalfSpaceCutoffDifferenceApproximation

/-- info: 'SteklovLean.HalfSpaceCutoffDifferenceApproximation.approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffDifferenceApproximation.approximation
