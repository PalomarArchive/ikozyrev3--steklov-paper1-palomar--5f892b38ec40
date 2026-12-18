module

public import SteklovLean.ConformalBoundaryParameterInverse
public import SteklovLean.ConformalCurveGaussForm

@[expose] public section

/-! # Smooth local inverse of the actual reparameterized normal collar

The inverse is constructed from the retained original Fermi inverse and
the proved inverse of the actual boundary parameter.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Bundle Manifold Set Filter
open scoped Topology ContDiff
namespace SteklovLean.ConformalCurveCollarInverse
open ConformalBoundaryReparameterization ConformalBoundaryParameterImmersion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

open ProductHalfPlaneC1Splice ConformalNormalPatchData ConformalIntrinsicFermiPatch
open CompactOneSidedCollar ConformalSmoothCurveCollar

/-- Near every regular seam parameter, the SAME global normal map has a smooth
two-sided inverse between an old half-rectangle and its original-manifold image.
Only the retained source patch germ, original smooth curve and nonzero physical
speed are supplied. No inverse for the reparameterized collar is assumed. -/
theorem exists_smooth_curve_inverse {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    (hv : ∀ t, mfderiv 𝓘(ℝ,ℝ) I (fun u => (γ u).val) t 1 ≠ 0)
    {s : ℝ} (hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s))
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)] patch e z c Q.F) :
    let C : Plane → M := fun q => F (curveLift e γ q)
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : M → Plane,
      ContMDiffOn I 𝓘(ℝ,Plane) ∞ J (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
      (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
      (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
        J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y) := by
  dsimp only
  let C : Plane → M := fun q => F (curveLift e γ q)
  obtain ⟨A, hsA, _, hA, _, hAi⟩ :=
    ConformalBoundaryParameterInverse.exists_parameter_inverse e z c Q.boundary γ hγ hv hs.1
  obtain ⟨r, hr, hm, he, _⟩ := ConformalCurveGaussForm.exists_rectangle_data e Q γ hγ hs hg
  obtain ⟨η, hη, hηA⟩ := Metric.mem_nhds_iff.mp (A.open_source.mem_nhds hsA)
  let δ := min r η
  have hδ : 0 < δ := lt_min hr hη
  let S : Set Plane := Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)
  have hsub : S ⊆ Ioc (-r) 0 ×ˢ Ioo (s-r) (s+r) := by
    intro q hq
    have hd := min_le_left r η
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,
      ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  have hangle {q : Plane} (hq : q ∈ S) : q.2 ∈ A.source := by
    apply hηA
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hd := min_le_right r η
    exact ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hG {q : Plane} (hq : q ∈ S) : Q.G (C q) = (q.1,A q.2) := by
    change Q.G (F (curveLift e γ q)) = _
    have heq := he (hsub hq)
    change F (curveLift e γ q) = Q.F (q.1,parameter e z c (γ q.2).val) at heq
    rw [heq, Q.left_inverse _ (hm (hsub hq)), hA]
  let J : M → Plane := fun y => ((Q.G y).1,A.symm (Q.G y).2)
  have hleft {q : Plane} (hq : q ∈ S) : J (C q) = q := by
    dsimp only [J]
    rw [hG hq]
    exact Prod.ext rfl (A.left_inv (hangle hq))
  have him : C '' S ⊆ Q.F '' (Ioc (-Q.s) 0 ×ˢ Ioo (-Q.s) Q.s) := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,hm (hsub hq),(he (hsub hq)).symm⟩
  refine ⟨δ,hδ,J,?_,fun q hq => hleft hq,?_⟩
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := hy
    have ht : (Q.G (C q)).2 ∈ A.target := by
      rw [hG hq]
      exact A.map_source (hangle hq)
    have hK : ContDiffAt ℝ ∞ (fun p : Plane => (p.1,A.symm p.2)) (Q.G (C q)) :=
      contDiffAt_fst.prodMk
        ((hAi.contDiffAt (A.open_target.mem_nhds ht)).comp _ contDiffAt_snd)
    exact hK.contMDiffAt.comp_contMDiffWithinAt (C q)
      ((Q.smooth_G.mono him) _ ⟨q,hq,rfl⟩)
  · rintro y ⟨q,hq,rfl⟩
    rw [hleft hq]
    exact ⟨hq,rfl⟩
end SteklovLean.ConformalCurveCollarInverse

/-- info: 'SteklovLean.ConformalCurveCollarInverse.exists_smooth_curve_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCurveCollarInverse.exists_smooth_curve_inverse
