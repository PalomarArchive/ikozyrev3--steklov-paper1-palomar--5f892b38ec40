module

public import SteklovLean.Palomar.Paper1.Bridge.Minimality
public import SteklovLean.BoundaryCauchyDifferential

@[expose] public section

/-! The actual tangent derivative of a scalar constant on the boundary vanishes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

theorem boundary_scalar_tangent_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hz : ∀ p ∈ I.boundary M, f p = 0) (p : M) (hp : p ∈ I.boundary M) :
    mfderiv I 𝓘(ℝ, ℝ) f p (planeBasis 1) = 0 := by
  let e := ContinuousLinearEquiv.refl ℝ Plane
  have hm := identity_halfSpace_model
  letI : IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M := by
    simpa only [e, hm] using (inferInstance : IsManifold I ∞ M)
  have hf' : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 f := by
    simpa only [e, hm] using hf
  have hz' : ∀ q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, f q = 0 := by
    simpa only [e, hm] using hz
  have hp' : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    simpa only [e, hm] using hp
  have ht := BoundaryCauchyDifferential.tangent_eq_zero e hf' hz' p hp'
  simp only [e, identity_halfSpace_model] at ht
  have ha : ImmersionChartConormal.axis (I := I)
      (FullChartAffineWeakJet.halfSpaceBasis e) p 1 p = planeBasis 1 := by
    unfold ImmersionChartConormal.axis
    rw [← SteklovLean.chartFrame_eq_symmL I
      (mem_chart_source (EuclideanHalfSpace 2) p)]
    change SteklovLean.chartFrame I p p _ = _
    rw [SteklovLean.chartFrame_center]
    simpa only [planeBasis, ContinuousLinearMap.id_apply, e, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] using FullChartAffineWeakJet.halfSpaceBasis_image e 1
  change mfderiv I 𝓘(ℝ, ℝ) f p
    (ImmersionChartConormal.axis (I := I) (FullChartAffineWeakJet.halfSpaceBasis e) p 1 p) = 0 at ht
  rw [ha] at ht
  exact ht

theorem position_orthogonal_boundary_tangent (S : Surface M) (p : M)
    (hp : p ∈ I.boundary M) :
    inner ℝ (S.position p) (positionDifferential S p (planeBasis 1)) = 0 := by
  let Q : Ambient → ℝ := fun x ↦ ‖x‖ ^ 2
  have hQ : ContMDiff 𝓘(ℝ, Ambient) 𝓘(ℝ, ℝ) 1 Q :=
    (contDiff_norm_sq ℝ).contMDiff
  have hF : ContMDiff I 𝓘(ℝ, Ambient) 1 S.position := S.smooth.of_le (by simp)
  have hq := hQ.comp hF
  have ht := boundary_scalar_tangent_zero (hq.sub contMDiff_const)
    (fun q hq ↦ by
      change ‖S.position q‖ ^ 2 - 1 = 0
      rw [(S.boundary_eq q).mp hq]
      norm_num) p hp
  change mfderiv I 𝓘(ℝ, ℝ) ((Q ∘ S.position) - (fun _ : M ↦ (1 : ℝ))) p
    (planeBasis 1) = 0 at ht
  rw [mfderiv_sub (hq.mdifferentiable (by simp) p) (mdifferentiableAt_const),
    mfderiv_const] at ht
  simp only [sub_zero] at ht
  have hd := mfderiv_comp_apply p (hQ.mdifferentiable (by simp) _) (hF.mdifferentiable (by simp) p) (planeBasis 1)
  change mfderiv I 𝓘(ℝ, ℝ) (Q ∘ S.position) p (planeBasis 1) = _ at hd
  have ht' := hd.symm.trans ht
  rw [mfderiv_eq_fderiv (𝕜 := ℝ)] at ht'
  change fderiv ℝ (fun x : Ambient ↦ ‖x‖ ^ 2) (S.position p)
    (positionDifferential S p (planeBasis 1)) = 0 at ht'
  rw [fderiv_norm_sq_apply] at ht'
  simp only [two_smul, add_apply, innerSL_apply_apply] at ht'
  linarith

end Palomar.Paper1.Bridge
