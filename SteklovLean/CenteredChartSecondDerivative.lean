module

public import SteklovLean.LaplacianComposition
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.FullChartPlateauJetMultiplier

@[expose] public section

/-!
# Second derivatives under the centered boundary-chart affine map
-/

noncomputable section

open Function
open scoped ContDiff

namespace SteklovLean.CenteredChartSecondDerivative

open FullChartAffineWeakJet FullChartPlateauJetMultiplier
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The ordered second derivative in the half-space basis is exactly the
ordered second slot after the affine centering used by the boundary charts. -/
theorem classicalJet_second_comp_centeredAffine
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z y : E)
    (g : E → ℝ) (hg : ContDiffAt ℝ 2 g y) (i j : Fin 2) :
    fderiv ℝ (fun w ↦ fderiv ℝ g w (halfSpaceBasis e i)) y
        (halfSpaceBasis e j) =
      (classicalJet
        (g ∘ (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e z)).symm)
        (AffineHaarWeakTransport.affine (coordinateFrame e)
          (-coordinateFrame e z) y)).second i j := by
  let T := AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)
  let U : CoordinatePlane → E := fun q ↦
    (coordinateFrame e).symm (q - (-coordinateFrame e z))
  let x := T y
  have hUall : ContDiff ℝ ∞ U :=
    (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hU : ContDiffAt ℝ 2 U x := hUall.of_le (by norm_num) |>.contDiffAt
  have hUy : U x = y := by
    dsimp only [U, x, T]
    rw [AffineHaarWeakTransport.affine_apply]
    simp
  have hUderiv (q : CoordinatePlane) : HasFDerivAt U
      (coordinateFrame e).symm.toContinuousLinearMap q := by
    dsimp only [U]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (coordinateFrame e).symm.hasFDerivAt.comp q
        ((hasFDerivAt_id q).sub_const (-coordinateFrame e z))
  have hDU (k : Fin 2) : fderiv ℝ U x (coordinateAxis k) = halfSpaceBasis e k := by
    rw [(hUderiv x).fderiv]
    apply (coordinateFrame e).injective
    change coordinateFrame e ((coordinateFrame e).symm (coordinateAxis k)) =
      coordinateFrame e (halfSpaceBasis e k)
    rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]
  have hDDU : fderiv ℝ (fderiv ℝ U) x (coordinateAxis j) (coordinateAxis i) = 0 := by
    have hconst : fderiv ℝ U = fun _ ↦ (coordinateFrame e).symm.toContinuousLinearMap := by
      funext q
      exact (hUderiv q).fderiv
    rw [hconst]
    simp
  have hg' : ContDiffAt ℝ 2 g (U x) := by simpa only [hUy] using hg
  have hchain := LaplacianComposition.second_chain hg' hU
    (coordinateAxis j) (coordinateAxis i)
  have hleft : fderiv ℝ (fun w ↦ fderiv ℝ g w (halfSpaceBasis e i)) y
      (halfSpaceBasis e j) =
      fderiv ℝ (fderiv ℝ g) y (halfSpaceBasis e j) (halfSpaceBasis e i) := by
    rw [fderiv_clm_apply]
    · simp
    · exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    · exact differentiableAt_const _
  have hsmooth : ContDiffAt ℝ 2 (g ∘ U) x := hg'.comp x hU
  have hright : fderiv ℝ
      (fun w ↦ fderiv ℝ (g ∘ U) w (coordinateAxis i)) x (coordinateAxis j) =
      fderiv ℝ (fderiv ℝ (g ∘ U)) x (coordinateAxis j) (coordinateAxis i) := by
    rw [fderiv_clm_apply]
    · simp
    · exact (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    · exact differentiableAt_const _
  have hUT : U = (T.symm : CoordinatePlane → E) := by
    funext q
    exact (AffineHaarWeakTransport.affine_symm_apply
      (coordinateFrame e) (-coordinateFrame e z) q).symm
  rw [hUy, hDU, hDU, hDDU, map_zero, add_zero] at hchain
  calc
    _ = fderiv ℝ (fderiv ℝ g) y (halfSpaceBasis e j) (halfSpaceBasis e i) := hleft
    _ = fderiv ℝ (fderiv ℝ (g ∘ U)) x (coordinateAxis j) (coordinateAxis i) :=
      hchain.symm
    _ = fderiv ℝ (fun w ↦ fderiv ℝ (g ∘ U) w (coordinateAxis i)) x
        (coordinateAxis j) := hright.symm
    _ = _ := by
      rw [hUT]
      rfl

#print axioms classicalJet_second_comp_centeredAffine

end SteklovLean.CenteredChartSecondDerivative
