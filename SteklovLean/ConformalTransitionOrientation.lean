module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# The local orientation of a smooth conformal plane map

Mathlib characterizes a conformal real differential on `ℂ` pointwise as
complex-linear or conjugate-linear, but deliberately does not choose one
orientation on a neighborhood.  For puncture-coordinate transitions we need
that local choice.  This file proves it from continuity of the real derivative:
the sign of its determinant cannot change while the differential remains
conformal and hence invertible.
-/

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace SteklovLean.ConformalTransitionOrientation

/-- If the same positive definite metric has Euclidean conformal readings in
two plane coordinates, the derivative of their transition is conformal.  The
statement isolates the exact linear algebra used in the chart-overlap proof. -/
theorem conformalAt_of_two_positive_pullback_inner
    {f : ℂ → ℂ} {z : ℂ} {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hmetric : ∀ u v : ℂ,
      μ * inner ℝ u v = ν * inner ℝ ((fderiv ℝ f z) u) ((fderiv ℝ f z) v)) :
    ConformalAt f z := by
  rw [conformalAt_iff']
  refine ⟨μ / ν, div_pos hμ hν, ?_⟩
  intro u v
  have h := hmetric u v
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hν.ne').2
  nlinarith

private theorem complexLinear_det_eq_apply_one (L : ℂ →L[ℂ] ℂ) :
    LinearMap.det L.toLinearMap = L 1 := by
  have hL : L = ContinuousLinearMap.toSpanSingleton ℂ (L 1) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] using
      L.map_smul x (1 : ℂ)
  calc
    LinearMap.det L.toLinearMap = ContinuousLinearMap.det L := rfl
    _ = ContinuousLinearMap.det (ContinuousLinearMap.toSpanSingleton ℂ (L 1)) :=
      congrArg _ hL
    _ = L 1 := ContinuousLinearMap.det_toSpanSingleton _

/-- The real Jacobian of a holomorphic branch of a conformal map is positive. -/
theorem det_fderiv_pos_of_differentiableAt_complex_of_conformalAt
    {f : ℂ → ℂ} {z : ℂ} (hhol : DifferentiableAt ℂ f z)
    (hconf : ConformalAt f z) : 0 < (fderiv ℝ f z).det := by
  have hreal_ne : fderiv ℝ f z ≠ 0 :=
    (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hconf).2
  have hc_ne : fderiv ℂ f z ≠ 0 := by
    intro hc
    apply hreal_ne
    rw [hhol.fderiv_restrictScalars ℝ, hc]
    rfl
  rw [hhol.fderiv_restrictScalars ℝ]
  change 0 < LinearMap.det ((fderiv ℂ f z).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    complexLinear_det_eq_apply_one]
  exact Complex.normSq_pos.mpr (by
    simpa only [ContinuousLinearMap.ext_ring_iff, Ne, zero_apply] using hc_ne)

/-- The real Jacobian of an antiholomorphic branch of a conformal map is
negative. -/
theorem det_fderiv_neg_of_differentiableAt_comp_conj_of_conformalAt
    {f : ℂ → ℂ} {z : ℂ}
    (hanti : DifferentiableAt ℂ (f ∘ conj) (conj z))
    (hconf : ConformalAt f z) : (fderiv ℝ f z).det < 0 := by
  have hreal_ne : fderiv ℝ f z ≠ 0 :=
    (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hconf).2
  have hconj_diff : DifferentiableAt ℝ conj (conj z) := conjCLE.differentiableAt
  have hfreal : DifferentiableAt ℝ f z := hconf.differentiableAt
  have hfreal' : DifferentiableAt ℝ f (conj (conj z)) := by simpa
  have hcderiv : fderiv ℝ conj (conj z) = (conjCLE : ℂ →L[ℝ] ℂ) := by
    change fderiv ℝ (conjCLE : ℂ → ℂ) (conj z) = (conjCLE : ℂ →L[ℝ] ℂ)
    exact conjCLE.fderiv
  have hcomp : fderiv ℝ (f ∘ conj) (conj z) =
      (fderiv ℝ f z).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [fderiv_comp (conj z) hfreal' hconj_diff, hcderiv]
    simp
  have hcomp_restrict : fderiv ℝ (f ∘ conj) (conj z) =
      (fderiv ℂ (f ∘ conj) (conj z)).restrictScalars ℝ :=
    hanti.fderiv_restrictScalars ℝ
  have hc_ne : fderiv ℂ (f ∘ conj) (conj z) ≠ 0 := by
    intro hc
    apply hreal_ne
    have hzcomp : fderiv ℝ (f ∘ conj) (conj z) = 0 := by
      rw [hcomp_restrict, hc]
      rfl
    rw [hcomp] at hzcomp
    ext x
    have hx := DFunLike.congr_fun hzcomp (conj x)
    simpa using hx
  have hdetcomp_pos : 0 < (fderiv ℝ (f ∘ conj) (conj z)).det := by
    rw [hcomp_restrict]
    change 0 < LinearMap.det
      ((fderiv ℂ (f ∘ conj) (conj z)).toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      complexLinear_det_eq_apply_one]
    exact Complex.normSq_pos.mpr (by
      simpa only [ContinuousLinearMap.ext_ring_iff, Ne, zero_apply] using hc_ne)
  rw [hcomp, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at hdetcomp_pos
  have hdetconj :
      LinearMap.det ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
    simpa using Complex.det_conjAe
  rw [hdetconj] at hdetcomp_pos
  linarith

/-- A `C¹` conformal map that is holomorphic at one point is holomorphic on a
possibly smaller neighborhood of that point. -/
theorem eventually_differentiableAt_complex_of_conformal
    {f : ℂ → ℂ} {z : ℂ} (hhol : DifferentiableAt ℂ f z)
    (hf : ContDiffAt ℝ 1 f z) (hconf0 : ConformalAt f z)
    (hconf : ∀ᶠ w in 𝓝 z, ConformalAt f w) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := by
  have hdet0 : 0 < (fderiv ℝ f z).det :=
    det_fderiv_pos_of_differentiableAt_complex_of_conformalAt hhol hconf0
  have hdet : ∀ᶠ w in 𝓝 z, 0 < (fderiv ℝ f w).det :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (hf.continuousAt_fderiv one_ne_zero)).eventually
        (isOpen_Ioi.mem_nhds hdet0))
  filter_upwards [hconf, hdet] with w hwconf hwdet
  rcases
      (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp
        hwconf).1 with hwhol | hwanti
  · exact hwhol
  · have hneg : (fderiv ℝ f w).det < 0 :=
      det_fderiv_neg_of_differentiableAt_comp_conj_of_conformalAt hwanti hwconf
    linarith

/-- A complex-differentiable branch of a conformal map has nonzero complex
derivative. -/
theorem deriv_ne_zero_of_differentiableAt_complex_of_conformalAt
    {f : ℂ → ℂ} {z : ℂ} (hdiff : DifferentiableAt ℂ f z)
    (hconf : ConformalAt f z) : deriv f z ≠ 0 := by
  have hreal_ne : fderiv ℝ f z ≠ 0 :=
    (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hconf).2
  intro hderiv
  apply hreal_ne
  rw [hdiff.fderiv_restrictScalars ℝ, ← toSpanSingleton_deriv, hderiv]
  simp

/-- A `C¹` map conformal on a neighborhood has one analytic orientation near
the base point.  In the reversing case, conjugating the source produces the
holomorphic branch. -/
theorem analyticAt_or_analyticAt_comp_conj_of_eventually_conformal
    {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 1 f z)
    (hconf0 : ConformalAt f z)
    (hconf : ∀ᶠ w in 𝓝 z, ConformalAt f w) :
    (AnalyticAt ℂ f z ∧ deriv f z ≠ 0) ∨
      (AnalyticAt ℂ (f ∘ conj) (conj z) ∧
        deriv (f ∘ conj) (conj z) ≠ 0) := by
  rcases
      (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp
        hconf0).1 with hhol | hanti
  · left
    refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_,
      deriv_ne_zero_of_differentiableAt_complex_of_conformalAt hhol hconf0⟩
    exact eventually_differentiableAt_complex_of_conformal hhol hf hconf0 hconf
  · right
    let g : ℂ → ℂ := f ∘ conj
    have hconjConf (w : ℂ) : ConformalAt conj w := by
      refine ⟨(conjCLE : ℂ →L[ℝ] ℂ), ?_, isConformalMap_conj⟩
      change HasFDerivAt (conjCLE : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) w
      exact conjCLE.hasFDerivAt
    have hconf0' : ConformalAt f (conj (conj z)) := by simpa using hconf0
    have hg0 : ConformalAt g (conj z) :=
      hconf0'.comp (conj z) (hconjConf (conj z))
    have hf' : ContDiffAt ℝ 1 f (conj (conj z)) := by simpa using hf
    have hg_smooth : ContDiffAt ℝ 1 g (conj z) :=
      hf'.comp (conj z) conjCLE.contDiff.contDiffAt
    have hconf_pull : ∀ᶠ w in 𝓝 (conj z), ConformalAt f (conj w) := by
      have ht : Tendsto conj (𝓝 (conj z)) (𝓝 z) := by
        simpa using Complex.continuous_conj.tendsto (conj z)
      exact ht.eventually hconf
    have hg : ∀ᶠ w in 𝓝 (conj z), ConformalAt g w := by
      filter_upwards [hconf_pull] with w hw
      exact hw.comp w (hconjConf w)
    have hevdiff : ∀ᶠ w in 𝓝 (conj z), DifferentiableAt ℂ g w :=
      eventually_differentiableAt_complex_of_conformal hanti hg_smooth hg0 hg
    exact ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr hevdiff,
      deriv_ne_zero_of_differentiableAt_complex_of_conformalAt hanti hg0⟩

/-- A differentiable local left inverse forces the real derivative to have
nonzero determinant.  This supplies the center nondegeneracy for a transition
between two smooth filled charts without referring to the possibly singular
end metric there. -/
theorem det_fderiv_ne_zero_of_eventually_leftInverse
    {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g (f 0))
    (hinv : g ∘ f =ᶠ[𝓝 (0 : ℂ)] id) :
    (fderiv ℝ f 0).det ≠ 0 := by
  have hchain : fderiv ℝ (g ∘ f) 0 =
      (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) :=
    fderiv_comp 0 hg hf
  have heq : fderiv ℝ (g ∘ f) 0 = ContinuousLinearMap.id ℝ ℂ := by
    rw [hinv.fderiv_eq]
    exact fderiv_id
  have hmaps : (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) =
      ContinuousLinearMap.id ℝ ℂ := hchain.symm.trans heq
  have hdets := congrArg ContinuousLinearMap.det hmaps
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at hdets
  intro hzero
  change LinearMap.det (fderiv ℝ f 0).toLinearMap = 0 at hzero
  rw [hzero, mul_zero] at hdets
  have hid : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by
    change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1
    exact LinearMap.det_id
  rw [hid] at hdets
  norm_num at hdets

theorem analyticAt_of_punctured_conformal_of_det_pos {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 1 f z)
    (hdet0 : 0 < (fderiv ℝ f z).det)
    (hconf : ∀ᶠ w in 𝓝[≠] z, ConformalAt f w) :
    AnalyticAt ℂ f z ∧ deriv f z ≠ 0 := by
  have hdetN : ∀ᶠ w in 𝓝 z, 0 < (fderiv ℝ f w).det :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (hf.continuousAt_fderiv one_ne_zero)).eventually
        (isOpen_Ioi.mem_nhds hdet0))
  have hdetP : ∀ᶠ w in 𝓝[≠] z, 0 < (fderiv ℝ f w).det :=
    hdetN.filter_mono inf_le_left
  have hdiffP : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w := by
    filter_upwards [hconf, hdetP] with w hwconf hwdet
    rcases (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp hwconf).1 with
        hwhol | hwanti
    · exact hwhol
    · have hneg :=
        det_fderiv_neg_of_differentiableAt_comp_conj_of_conformalAt hwanti hwconf
      linarith
  have han := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hdiffP hf.continuousAt
  refine ⟨han, ?_⟩
  intro hd
  have hczero : fderiv ℂ f z = 0 := by
    rw [← toSpanSingleton_deriv, hd]
    ext
    simp
  have hrzero : fderiv ℝ f z = 0 := by
    rw [han.differentiableAt.fderiv_restrictScalars ℝ, hczero]
    rfl
  rw [hrzero] at hdet0
  have hdetzero : (0 : ℂ →L[ℝ] ℂ).det = 0 := by
    change LinearMap.det (0 : ℂ →ₗ[ℝ] ℂ) = 0
    exact LinearMap.det_zero' Complex.basisOneI
  rw [hdetzero] at hdet0
  linarith

theorem analyticAt_or_analyticAt_comp_conj_of_punctured_conformal
    {f : ℂ → ℂ} (hf : ContDiffAt ℝ 1 f 0)
    (hdet0 : (fderiv ℝ f 0).det ≠ 0)
    (hconf : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ConformalAt f w) :
    (AnalyticAt ℂ f 0 ∧ deriv f 0 ≠ 0) ∨
      (AnalyticAt ℂ (f ∘ conj) 0 ∧ deriv (f ∘ conj) 0 ≠ 0) := by
  rcases lt_or_gt_of_ne hdet0 with hneg | hpos
  · right
    let g : ℂ → ℂ := f ∘ conj
    have hg_smooth : ContDiffAt ℝ 1 g 0 := by
      have hf' : ContDiffAt ℝ 1 f (conj (0 : ℂ)) := by simpa using hf
      exact hf'.comp 0 conjCLE.contDiff.contDiffAt
    have hcderiv : fderiv ℝ conj 0 = (conjCLE : ℂ →L[ℝ] ℂ) := by
      change fderiv ℝ (conjCLE : ℂ → ℂ) 0 = (conjCLE : ℂ →L[ℝ] ℂ)
      exact conjCLE.fderiv
    have hfdiff : DifferentiableAt ℝ f (conj (0 : ℂ)) := by
      simpa using hf.differentiableAt one_ne_zero
    have hconjdiff : DifferentiableAt ℝ conj (0 : ℂ) := by
      change DifferentiableAt ℝ (conjCLE : ℂ → ℂ) 0
      exact conjCLE.differentiableAt
    have hgderiv : fderiv ℝ g 0 =
        (fderiv ℝ f 0).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
      change fderiv ℝ (f ∘ conj) 0 = _
      rw [fderiv_comp 0 hfdiff hconjdiff, hcderiv]
      simp
    have hdetconj :
        LinearMap.det ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
      simpa using Complex.det_conjAe
    have hgdet : 0 < (fderiv ℝ g 0).det := by
      rw [hgderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, hdetconj]
      linarith
    have ht : Tendsto conj (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      change Tendsto conj (𝓝 (0 : ℂ) ⊓ 𝓟 ({0} : Set ℂ)ᶜ)
        (𝓝 (0 : ℂ) ⊓ 𝓟 ({0} : Set ℂ)ᶜ)
      apply Filter.Tendsto.inf
      · simpa using Complex.continuous_conj.tendsto (0 : ℂ)
      · apply Filter.tendsto_principal_principal.mpr
        intro w hw
        simpa using hw
    have hconf_pull : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ConformalAt f (conj w) :=
      ht.eventually hconf
    have hconjConf (w : ℂ) : ConformalAt conj w := by
      refine ⟨(conjCLE : ℂ →L[ℝ] ℂ), ?_, isConformalMap_conj⟩
      change HasFDerivAt (conjCLE : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) w
      exact conjCLE.hasFDerivAt
    have hgconf : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ConformalAt g w := by
      filter_upwards [hconf_pull] with w hw
      exact hw.comp w (hconjConf w)
    exact analyticAt_of_punctured_conformal_of_det_pos hg_smooth hgdet hgconf
  · left
    exact analyticAt_of_punctured_conformal_of_det_pos hf hpos hconf


end SteklovLean.ConformalTransitionOrientation

section AxiomCheck

open SteklovLean.ConformalTransitionOrientation

/-- info: 'SteklovLean.ConformalTransitionOrientation.analyticAt_or_analyticAt_comp_conj_of_eventually_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_or_analyticAt_comp_conj_of_eventually_conformal

/-- info: 'SteklovLean.ConformalTransitionOrientation.analyticAt_or_analyticAt_comp_conj_of_punctured_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_or_analyticAt_comp_conj_of_punctured_conformal

end AxiomCheck
