module

public import SteklovLean.HalfSpaceCutoffDifferenceApproximation
public import SteklovLean.HalfSpaceWeakDifferenceBound
public import SteklovLean.PlaneDifferenceSourceBound

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceDifferenceSourceBound
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference HalfSpaceWithinGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- The undifferentiated L2 source has arbitrarily small first-order energy cost. -/
theorem difference {u : ℕ → CoordinatePlane → ℝ} {f G R : CoordinatePlane → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) upperHalfPlane)
    (huL : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 ν).toReal) atTop (𝓝 0))
    (hD : ∀ n, MemLp (withinPartial (u n) 1) 2 ν) (hG : MemLp G 2 ν)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (u n) 1 x - G x) 2 ν).toReal)
      atTop (𝓝 0)) (hR : MemLp R 2 ν) (a ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x ↦ difference f a x * R x) ν ∧
    |∫ x in upperHalfPlane, difference f a x * R x| ≤
      ε * (∫ x in upperHalfPlane, (G x)^2) + (4*ε)⁻¹ * (∫ x in upperHalfPlane, (R x)^2) := by
  obtain ⟨hq, hb⟩ := HalfSpaceWeakDifferenceBound.integral_sq hu huL hf hv hD hG hd a
  obtain ⟨hi, he⟩ := PlaneDifferenceSourceBound.pairing ν hq hR ε hε
  exact ⟨hi, he.trans (add_le_add (mul_le_mul_of_nonneg_left hb hε.le) le_rfl)⟩

/-- Control the genuine nested difference test with its full first Leibniz slot.
The estimate needs neither a derivative of the load nor a second derivative of g. -/
theorem energy_test (c : CoordinatePlane → ℝ) (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c)
    {f : ℕ → CoordinatePlane → ℝ} {g J R : CoordinatePlane → ℝ}
    (hreg : ∀ n, ContDiffOn ℝ 2 (f n) upperHalfPlane)
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hd : ∀ n, MemLp (withinPartial (f n) 1) 2 ν) (hJ : MemLp J 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) 1 x - J x) 2 ν).toReal)
      atTop (𝓝 0)) (hR : MemLp R 2 ν) (a ε : ℝ) (hε : 0 < ε) :
    let V := fun x ↦ c x * HalfSpaceDirichletDifference.difference g a x
    let L := fun x ↦ c x * HalfSpaceDirichletDifference.difference J a x +
      fderiv ℝ c x (coordinateAxis 1) * HalfSpaceDirichletDifference.difference g a x
    Integrable (fun x ↦ HalfSpaceDirichletDifference.difference V (-a) x * R x) ν ∧
    |∫ x in upperHalfPlane, HalfSpaceDirichletDifference.difference V (-a) x * R x| ≤
      ε * (∫ x in upperHalfPlane, (L x)^2) + (4*ε)⁻¹ * (∫ x in upperHalfPlane, (R x)^2) := by
  intro V L
  obtain ⟨hV, hL, hregV, hVn, hVt, hDn, hDt⟩ :=
    HalfSpaceCutoffDifferenceApproximation.approximation c hc hcc hreg 1 hf hg hd hJ ht htd a
  exact difference hregV hVn hV hVt hDn hL hDt hR (-a) ε hε

end SteklovLean.HalfSpaceDifferenceSourceBound

/-- info: 'SteklovLean.HalfSpaceDifferenceSourceBound.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSourceBound.difference

/-- info: 'SteklovLean.HalfSpaceDifferenceSourceBound.energy_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSourceBound.energy_test
