module

public import SteklovLean.HalfSpaceDifferenceConvergence
public import SteklovLean.HalfSpaceWithinGreen

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceDifferenceDerivative
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference HalfSpaceWithinGreen

/-- Tangential finite differences commute with both actual within partials
of a C1 half-plane function, including at boundary points. -/
theorem within {f : CoordinatePlane → ℝ} (hf : ContDiffOn ℝ 1 f upperHalfPlane)
    (a : ℝ) (i : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinPartial (difference f a) i x = difference (withinPartial f i) a x := by
  have hmap : MapsTo (tangentShift a) upperHalfPlane upperHalfPlane := by
    intro y hy
    simpa [tangentShift, upperHalfPlane, boundaryPoint] using hy
  have hshift : HasFDerivAt (tangentShift a) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const (boundaryPoint a)
  have hcomp := (hf.differentiableOn one_ne_zero _ (hmap hx)).hasFDerivWithinAt.comp x
    hshift.hasFDerivWithinAt hmap
  have hd := (hcomp.sub (hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt).const_smul a⁻¹
  have he := hd.fderivWithin (uniqueDiffOn_upper x hx)
  have hfun : a⁻¹ • (f ∘ tangentShift a - f) = difference f a := by
    funext y
    simp [difference, div_eq_mul_inv, mul_comm]
  rw [hfun] at he
  simp only [withinPartial, he, ContinuousLinearMap.comp_id, sub_apply,
    smul_apply, smul_eq_mul, difference, div_eq_mul_inv, mul_comm]

/-- Actual first derivative convergence survives tangential finite differences;
the new approximant derivative is identified by the proved within chain rule. -/
theorem tendsto_first {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ}
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) upperHalfPlane) (i : Fin 2)
    (hd : ∀ n, MemLp (withinPartial (f n) i) 2 (volume.restrict upperHalfPlane))
    (hg : MemLp g 2 (volume.restrict upperHalfPlane))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) i x - g x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) (a : ℝ) :
    (∀ n, MemLp (withinPartial (difference (f n) a) i) 2 (volume.restrict upperHalfPlane)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (difference (f n) a) i x - difference g a x)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  have he (n : ℕ) : withinPartial (difference (f n) a) i =ᵐ[volume.restrict upperHalfPlane]
      difference (withinPartial (f n) i) a :=
    ae_restrict_of_forall_mem measurableSet_upperHalfPlane (fun x hx ↦ within (hf n) a i hx)
  refine ⟨fun n ↦ (memLp (hd n) a).ae_eq (he n).symm, ?_⟩
  apply (HalfSpaceDifferenceConvergence.tendsto hd hg ht a).congr
  intro n
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae ((he n).symm.sub (Filter.EventuallyEq.rfl))

end SteklovLean.HalfSpaceDifferenceDerivative

/-- info: 'SteklovLean.HalfSpaceDifferenceDerivative.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceDerivative.within

/-- info: 'SteklovLean.HalfSpaceDifferenceDerivative.tendsto_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceDerivative.tendsto_first
