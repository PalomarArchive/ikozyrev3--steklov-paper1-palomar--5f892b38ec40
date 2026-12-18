module

public import SteklovLean.ConformalFermiUniformJetSeam

@[expose] public section

/-!
# One collar width for a finite family of full seam jets

For any prescribed finite set of derivative orders and tolerance, uniform
seam convergence gives one positive normal width on which every selected
jet difference is small throughout a compact angular set. This is the
finite-choice input for a later shrinking-collar diagonal construction.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiFiniteJetDiagonal

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiIteratedChain
open ConformalFermiFiniteCollarCn
open ConformalFermiUniformJetSeam

/-- Uniform seam convergence for finitely many full jets can be enforced
simultaneously on one normal collar. -/
theorem finite_jets_common_width
    {f g : Plane → ℝ} (N : ℕ)
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g)
    (heq : EqOn f g left)
    {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      ∀ j ≤ N, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j f (u, θ) -
          iteratedFDeriv ℝ j g (u, θ)‖ < ε := by
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.range (N + 1), ∀ θ : K,
        ‖iteratedFDeriv ℝ j f (u, θ.1) -
          iteratedFDeriv ℝ j g (u, θ.1)‖ < ε := by
    rw [Finset.eventually_all]
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_range] at hj
      omega
    have hf' : ContDiff ℝ j f := hf.of_le (by exact_mod_cast hjN)
    have hg' : ContDiff ℝ j g := hg.of_le (by exact_mod_cast hjN)
    have h := uniform_iteratedFDeriv_difference_of_eqOn_left j hf' hg' heq hK
    have hmetric := (Metric.tendstoUniformly_iff.mp h) ε hε
    filter_upwards [hmetric] with u hu θ
    simpa only [dist_zero_left] using hu θ
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro u hu j hj θ hθ
  have hdist : dist u (0 : ℝ) < δ := by simpa [Real.dist_eq] using hu
  exact hδprop hdist j (Finset.mem_range.mpr (by omega)) ⟨θ, hθ⟩

/-- One width controls all full jets through N of any two sufficiently
high finite Fermi reflections on a compact angular set. -/
theorem finite_reflections_common_width
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m N : ℕ) (hNn : N ≤ n) (hNm : N ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      ∀ j ≤ N, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (joinedProduct n φ) (u, θ) -
          iteratedFDeriv ℝ j (joinedProduct m φ) (u, θ)‖ < ε := by
  have hn : ContDiff ℝ N (joinedProduct n φ) :=
    (joinedProduct_contDiff_order n (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hNn)
  have hm : ContDiff ℝ N (joinedProduct m φ) :=
    (joinedProduct_contDiff_order m (hφ.of_le (by simp))).of_le
      (by exact_mod_cast hNm)
  apply finite_jets_common_width N hn hm ?_ hK hε
  intro p hp
  exact (joinedProduct_old n φ hp.1).trans
    (joinedProduct_old m φ hp.1).symm

/-- The positive flat-cap coefficients have the same simultaneous
finite-jet collar width. -/
theorem finite_cap_coefficients_common_width
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m N : ℕ) (hNn : N ≤ n) (hNm : N ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      ∀ j ≤ N, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (flatCapCoefficientN n φ ε c) (u, θ) -
          iteratedFDeriv ℝ j (flatCapCoefficientN m φ ε c) (u, θ)‖ < η := by
  have hn : ContDiff ℝ N (flatCapCoefficientN n φ ε c) :=
    (flatCapCoefficientN_contDiff n hε hφ hpos).of_le
      (by exact_mod_cast hNn)
  have hm : ContDiff ℝ N (flatCapCoefficientN m φ ε c) :=
    (flatCapCoefficientN_contDiff m hε hφ hpos).of_le
      (by exact_mod_cast hNm)
  apply finite_jets_common_width N hn hm ?_ hK hη
  intro p hp
  have hχ : Real.smoothTransition p.1 = 0 :=
    Real.smoothTransition.zero_of_nonpos hp.1
  simp [flatCapCoefficientN, SmoothFlatCapCoefficient.coefficient,
    hχ, positiveExtensionN, joinedProduct_old n _ hp.1,
    joinedProduct_old m _ hp.1]

end SteklovLean.ConformalFermiFiniteJetDiagonal

/-- info: 'SteklovLean.ConformalFermiFiniteJetDiagonal.finite_reflections_common_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteJetDiagonal.finite_reflections_common_width

/-- info: 'SteklovLean.ConformalFermiFiniteJetDiagonal.finite_cap_coefficients_common_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteJetDiagonal.finite_cap_coefficients_common_width
