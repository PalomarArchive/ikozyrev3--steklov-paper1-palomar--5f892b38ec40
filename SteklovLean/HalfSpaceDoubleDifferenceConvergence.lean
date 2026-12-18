module

public import SteklovLean.L2BoundedMultiplierConvergence
public import SteklovLean.HalfSpaceDifferenceConvergence
public import SteklovLean.HalfSpaceWithinGreen
public import SteklovLean.HalfSpaceDifferenceDerivative
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.L2SumConvergence

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceDoubleDifferenceConvergence
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- The literal double-difference test converges in L2 at every fixed step.
The cutoff bound is derived from compactness, not assumed as extra input. -/
theorem value (η : CoordinatePlane → ℝ) (hη : Continuous η) (hc : HasCompactSupport η)
    {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0)) (a : ℝ) :
    let φ := fun u ↦ difference (fun x ↦ (η x)^2 * difference u a x) (-a)
    MemLp (φ g) 2 ν ∧ (∀ n, MemLp (φ (f n)) 2 ν) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ φ (f n) x - φ g x) 2 ν).toReal) atTop (𝓝 0) := by
  have hc2 : HasCompactSupport (fun x ↦ (η x)^2) := by
    have h := hc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at h
    simpa only [pow_two] using h
  have htop : MemLp (fun x ↦ (η x)^2) ⊤ ν :=
    (hη.pow 2).memLp_top_of_hasCompactSupport hc2 ν
  have hd := HalfSpaceDifferenceConvergence.tendsto hf hg ht a
  obtain ⟨hm, hmn, hmt⟩ := L2BoundedMultiplierConvergence.tendsto ν htop
    (fun n ↦ memLp (hf n) a) (memLp hg a) hd
  exact ⟨memLp hm (-a), fun n ↦ memLp (hmn n) (-a),
    HalfSpaceDifferenceConvergence.tendsto hmn hm hmt (-a)⟩

/-- The actual within derivative of a smooth coefficient times a half-plane
function obeys Leibniz at boundary points as well as interior points. -/
theorem within_mul (c : CoordinatePlane → ℝ) (hc : ContDiff ℝ 1 c)
    {f : CoordinatePlane → ℝ} (hf : ContDiffOn ℝ 1 f upperHalfPlane)
    (i : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinPartial (fun y ↦ c y * f y) i x =
      c x * withinPartial f i x + f x * fderiv ℝ c x (coordinateAxis i) := by
  have hdc := (hc.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt (s := upperHalfPlane)
  have hdf := (hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hd := (hdc.mul hdf).fderivWithin (uniqueDiffOn_upper x hx)
  change fderivWithin ℝ (fun y ↦ c y * f y) upperHalfPlane x = _ at hd
  simp only [withinPartial, hd, add_apply, smul_apply, smul_eq_mul]

/-- Both genuine within first derivatives of the double-difference approximants
converge to the full Leibniz reading of the ORIGINAL scalar and first weak slot. -/
theorem first (c : CoordinatePlane → ℝ) (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c)
    {f : ℕ → CoordinatePlane → ℝ} {g J : CoordinatePlane → ℝ}
    (hreg : ∀ n, ContDiffOn ℝ 2 (f n) upperHalfPlane) (i : Fin 2)
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hd : ∀ n, MemLp (withinPartial (f n) i) 2 ν) (hJ : MemLp J 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) i x - J x) 2 ν).toReal) atTop (𝓝 0))
    (a : ℝ) :
    let Q := fun n x ↦ c x * difference (f n) a x
    let L := fun x ↦ c x * difference J a x + fderiv ℝ c x (coordinateAxis i) * difference g a x
    (∀ n, MemLp (withinPartial (difference (Q n) (-a)) i) 2 ν) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (difference (Q n) (-a)) i x -
        difference L (-a) x) 2 ν).toReal) atTop (𝓝 0) := by
  intro Q L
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
  exact HalfSpaceDifferenceDerivative.tendsto_first hqreg i hdm (hLm.add hRm) hLtend (-a)

end SteklovLean.HalfSpaceDoubleDifferenceConvergence

/-- info: 'SteklovLean.HalfSpaceDoubleDifferenceConvergence.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDoubleDifferenceConvergence.value

/-- info: 'SteklovLean.HalfSpaceDoubleDifferenceConvergence.within_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDoubleDifferenceConvergence.within_mul

/-- info: 'SteklovLean.HalfSpaceDoubleDifferenceConvergence.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDoubleDifferenceConvergence.first
