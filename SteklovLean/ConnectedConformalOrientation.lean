module

public import SteklovLean.OriginalConformalChartTransition

@[expose] public section

/-! A C1 conformal complex map has one orientation on each connected open domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.ConnectedConformalOrientation

/-- The two possible Cauchy-Riemann signs for a nondegenerate conformal
real differential, with nonzero first column derived from injectivity. -/
theorem linear_signs (D : ℂ →L[ℝ] ℂ) (hD : IsConformalMap D) :
    (D Complex.I = Complex.I * D 1 ∨ D Complex.I = -Complex.I * D 1) ∧ D 1 ≠ 0 := by
  refine ⟨?_,?_⟩
  · rcases hD.is_complex_or_conj_linear with ⟨A,hA⟩ | ⟨A,hA⟩
    · left
      rw [← hA]
      change A Complex.I = Complex.I * A 1
      simpa only [smul_eq_mul,mul_one] using A.map_smul Complex.I (1 : ℂ)
    · right
      have h1 : A 1 = D 1 := by
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hA
      have hI : A Complex.I = -D Complex.I := by
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) hA
      have hAI : A Complex.I = Complex.I * A 1 := by
        simpa only [smul_eq_mul,mul_one] using A.map_smul Complex.I (1 : ℂ)
      rw [h1,hI] at hAI
      simpa only [neg_mul] using (neg_eq_iff_eq_neg.mp hAI)
  · intro hz
    have hh : (1 : ℂ) = 0 := hD.injective (by simpa using hz)
    exact one_ne_zero hh

/-- A continuous family of conformal differentials has one Cauchy-Riemann
sign across a preconnected open parameter domain. -/
theorem family_sign (D : ℂ → ℂ →L[ℝ] ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hD : ContinuousOn D U) (hconf : ∀ z ∈ U, IsConformalMap (D z)) :
    (∀ z ∈ U, D z Complex.I = Complex.I * D z 1) ∨
      ∀ z ∈ U, D z Complex.I = -Complex.I * D z 1 := by
  let A := U ∩ {z | D z Complex.I + Complex.I * D z 1 ≠ 0}
  let B := U ∩ {z | D z Complex.I - Complex.I * D z 1 ≠ 0}
  have heval (v : ℂ) : ContinuousOn (fun z ↦ D z v) U :=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hD
  have hA : IsOpen A := ((heval Complex.I).add (continuousOn_const.mul (heval 1))).isOpen_inter_preimage
    hU isOpen_compl_singleton
  have hB : IsOpen B := ((heval Complex.I).sub (continuousOn_const.mul (heval 1))).isOpen_inter_preimage
    hU isOpen_compl_singleton
  have hdis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    rcases (linear_signs (D z) (hconf z hzA.1)).1 with hp | hm
    · exact hzB.2 (by rw [hp,sub_self])
    · exact hzA.2 (by rw [hm]; ring)
  have hcover : U ⊆ A ∪ B := by
    intro z hz
    have hs := linear_signs (D z) (hconf z hz)
    have hI : Complex.I * D z 1 ≠ 0 := mul_ne_zero Complex.I_ne_zero hs.2
    rcases hs.1 with hp | hm
    · left
      refine ⟨hz,?_⟩
      change D z Complex.I + Complex.I * D z 1 ≠ 0
      rw [hp]
      intro he
      have hh : Complex.I * D z 1 = 0 := by linear_combination (1/2 : ℂ)*he
      exact hI hh
    · right
      refine ⟨hz,?_⟩
      change D z Complex.I - Complex.I * D z 1 ≠ 0
      rw [hm]
      intro he
      have hh : Complex.I * D z 1 = 0 := by linear_combination (-1/2 : ℂ)*he
      exact hI hh
  rcases hc.subset_or_subset hA hB hdis hcover with hUA | hUB
  · left
    intro z hz
    rcases (linear_signs (D z) (hconf z hz)).1 with hp | hm
    · exact hp
    · exact False.elim ((hUA hz).2 (by rw [hm]; ring))
  · right
    intro z hz
    rcases (linear_signs (D z) (hconf z hz)).1 with hp | hm
    · exact False.elim ((hUB hz).2 (by rw [hp,sub_self]))
    · exact hm

/-- A C1 conformal function has one complex orientation on the entire
preconnected open domain, not merely a pointwise disjunction. -/
theorem uniform_differentiability (f : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : ContDiffOn ℝ 1 f U) (hconf : ∀ z ∈ U, ConformalAt f z) :
    (∀ z ∈ U, DifferentiableAt ℂ f z) ∨
      ∀ z ∈ U, DifferentiableAt ℂ (f ∘ starRingEnd ℂ) (starRingEnd ℂ z) := by
  have hD (z : ℂ) (hz : z ∈ U) : IsConformalMap (fderiv ℝ f z) :=
    conformalAt_iff_isConformalMap_fderiv.mp (hconf z hz)
  rcases family_sign (fderiv ℝ f) hU hc (hf.continuousOn_fderiv_of_isOpen hU (by simp)) hD with hp | hm
  · left
    intro z hz
    exact differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨(hconf z hz).differentiableAt,by simpa only [smul_eq_mul] using hp z hz⟩
  · right
    intro z hz
    rcases (conformalAt_iff_differentiableAt_or_differentiableAt_comp_conj.mp (hconf z hz)).1 with hp | hanti
    · have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hp).2
      simp only [smul_eq_mul] at hcr
      have hzero : Complex.I * fderiv ℝ f z 1 = 0 := by
        linear_combination (1/2 : ℂ)*(hm z hz) - (1/2 : ℂ)*hcr
      exact False.elim ((mul_ne_zero Complex.I_ne_zero (linear_signs _ (hD z hz)).2) hzero)
    · exact hanti

/-- Holomorphic or antiholomorphic on the whole connected open domain.
The conjugate-coordinate domain is stated explicitly. -/
theorem analytic_or_conjugate (f : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : ContDiffOn ℝ 1 f U) (hconf : ∀ z ∈ U, ConformalAt f z) :
    AnalyticOnNhd ℂ f U ∨
      AnalyticOnNhd ℂ (f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' U) := by
  rcases uniform_differentiability f hU hc hf hconf with hp | hm
  · left
    exact DifferentiableOn.analyticOnNhd (fun z hz ↦ (hp z hz).differentiableWithinAt) hU
  · right
    have hconj : Continuous (starRingEnd ℂ : ℂ → ℂ) := Complex.continuous_conj
    apply DifferentiableOn.analyticOnNhd _ (hU.preimage hconj)
    intro z hz
    have hh := hm (starRingEnd ℂ z) hz
    have hh' : DifferentiableAt ℂ (f ∘ starRingEnd ℂ) z := by
      simpa only [Complex.conj_conj] using hh
    exact hh'.differentiableWithinAt

/-- In the complex plane the actual connected components of an open domain
are open, so each entire component has one holomorphic orientation. -/
theorem analytic_or_conjugate_component (f : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hconf : ∀ z ∈ U, ConformalAt f z) (x : ℂ) :
    AnalyticOnNhd ℂ f (connectedComponentIn U x) ∨
      AnalyticOnNhd ℂ (f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' connectedComponentIn U x) := by
  exact analytic_or_conjugate f hU.connectedComponentIn isPreconnected_connectedComponentIn
    (hf.mono (connectedComponentIn_subset U x)) (fun z hz ↦ hconf z (connectedComponentIn_subset U x hz))

end SteklovLean.ConnectedConformalOrientation
/-- info: 'SteklovLean.ConnectedConformalOrientation.linear_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectedConformalOrientation.linear_signs
/-- info: 'SteklovLean.ConnectedConformalOrientation.family_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectedConformalOrientation.family_sign

/-- info: 'SteklovLean.ConnectedConformalOrientation.uniform_differentiability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectedConformalOrientation.uniform_differentiability
/-- info: 'SteklovLean.ConnectedConformalOrientation.analytic_or_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectedConformalOrientation.analytic_or_conjugate

/-- info: 'SteklovLean.ConnectedConformalOrientation.analytic_or_conjugate_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectedConformalOrientation.analytic_or_conjugate_component
