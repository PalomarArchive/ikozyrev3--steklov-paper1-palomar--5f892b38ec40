module

public import SteklovLean.HalfSpaceWeakRellich
public import SteklovLean.HalfSpaceRellichStress
public import SteklovLean.HalfSpaceProductGreen

@[expose] public section

/-! # Exact coordinate transfer for the full Rellich source
The coordinate-plane and product-plane presentations have the same
Lebesgue measure, derivatives, boundary axes and full divergence.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceRellichCoordinates
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceSmoothGreenWitness HalfSpaceProductGreen HalfSpaceRellichStress
open HalfSpaceWeakRellich HalfSpaceLocalFluxDivergence HalfSpaceDivergenceExpansion

theorem measurePreserving_cle_restrict_upper :
    MeasurePreserving cle (volume.restrict upperHalfPlane)
      (volume.restrict productUpperHalfPlane) := by
  have H := measurePreserving_cle.restrict_image_emb measurableEmbedding_cle upperHalfPlane
  simpa only [image_upperHalfPlane, productUpperHalfPlane] using H

theorem measurePreserving_cle_symm_restrict_upper :
    MeasurePreserving cle.symm (volume.restrict productUpperHalfPlane)
      (volume.restrict upperHalfPlane) :=
  MeasurePreserving.symm cle.toHomeomorph.toMeasurableEquiv
    measurePreserving_cle_restrict_upper

theorem rderiv_comp_cle_symm {f : CoordinatePlane → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (cle.symm z)) (i : Fin 2) :
    rderiv (f ∘ cle.symm) i z = smoothFirst f i (cle.symm z) := by
  unfold rderiv smoothFirst
  rw [fderiv_comp z hf cle.symm.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  have haxis : cle.symm (Module.Basis.finTwoProd ℝ i) = coordinateAxis i := by
    fin_cases i <;> simp [cle_symm_one_zero, cle_symm_zero_one]
  exact congrArg (fderiv ℝ f (cle.symm z)) haxis

/-- The classical product-coordinate divergence is exactly the source
formed from the ordered coordinate-plane slots and all coefficient derivatives. -/
theorem divergence_comp_cle_symm
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    {v : CoordinatePlane → ℝ} (hv : ContDiff ℝ ∞ v)
    {z : ℝ × ℝ} (hz : z ∈ productOpenUpperHalfPlane) :
    (∑ i, rderiv (flux (fun z i j ↦ A i j (cle.symm z)) (v ∘ cle.symm) i) i z) =
      divergence A (smoothFirst v) (smoothSecond v) (cle.symm z) := by
  let x := cle.symm z
  have hx : 0 < x 0 := by simpa only [x, cle_symm_apply_zero, mem_Ioi] using hz.1
  have hxU : x ∈ upperHalfPlane := hx.le
  have hdv := hv.differentiable (by simp)
  have hdJ (j : Fin 2) : Differentiable ℝ (smoothFirst v j) :=
    (EuclideanClosable.contDiff_fderiv_apply hv (coordinateAxis j)).differentiable (by simp)
  have hdA (i j : Fin 2) : DifferentiableAt ℝ (A i j) x :=
    ((hA i j).differentiableOn one_ne_zero x hxU).differentiableAt (upper_mem_nhds hx)
  unfold divergence
  apply Finset.sum_congr rfl
  intro i _
  let q : CoordinatePlane → ℝ := fun y ↦ ∑ j, A i j y * smoothFirst v j y
  have hq : DifferentiableAt ℝ q x :=
    DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun j y ↦ A i j y * smoothFirst v j y)
      (fun j _ ↦ (hdA i j).mul (hdJ j x))
  have hflux : flux (fun z i j ↦ A i j (cle.symm z)) (v ∘ cle.symm) i = q ∘ cle.symm := by
    funext w
    change (∑ j, A i j (cle.symm w) * rderiv (v ∘ cle.symm) j w) = _
    change _ = ∑ j, A i j (cle.symm w) * smoothFirst v j (cle.symm w)
    apply Finset.sum_congr rfl
    intro j _
    rw [rderiv_comp_cle_symm (hdv (cle.symm w)) j]
  rw [hflux, rderiv_comp_cle_symm hq]
  change fderiv ℝ q x (coordinateAxis i) =
    ∑ j, (A i j x * smoothSecond v j i x + withinPartial (A i j) i x * smoothFirst v j x)
  dsimp only [q]
  have hs := fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ (hdA i j).mul (hdJ j x))
  simp only [Pi.mul_apply] at hs
  rw [hs]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_mul (hdA i j) (hdJ j x)]
  simp only [add_apply, smul_apply, smul_eq_mul, withinPartial,
    fderivWithin_of_mem_nhds (upper_mem_nhds hx), smoothSecond, smoothFirst]
  ring

end SteklovLean.HalfSpaceRellichCoordinates

/-- info: 'SteklovLean.HalfSpaceRellichCoordinates.divergence_comp_cle_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichCoordinates.divergence_comp_cle_symm
