module

public import SteklovLean.ConformalFermiNormalJetBound

@[expose] public section

/-!
# Shrinking a collar to absorb a prescribed jet weight

One extra Taylor power lets us choose a positive collar width on which a
fixed full-jet difference is smaller than an arbitrary multiple of a lower
power. The width may depend on the finite reflection orders, the jet order,
the angular compactum, and the tolerance. This is the quantitative scale
selection needed before differentiating cutoffs.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiWeightedJetScale

open ProductHalfPlaneC1Splice
open SmoothHalfLineReflectionMoments
open ConformalFermiIteratedChain
open ConformalFermiFiniteCollarCn
open ConformalFermiNormalJetBound

/-- Turn a `u^(Q+2)` bound into an arbitrarily small `u^(Q+1)` bound
on a sufficiently narrow positive collar. -/
theorem exists_weighted_width
    {A : ℝ → ℝ → ℝ} {C η : ℝ} {Q : ℕ} {K : Set ℝ}
    (hC : 0 ≤ C) (hη : 0 < η)
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ K,
      A u θ ≤ C * u ^ (Q + 2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ θ ∈ K,
        A u θ ≤ η * u ^ (Q + 1) := by
  let δ : ℝ := min 1 (η / (C + 1))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
  have hδone : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδpos, hδone, ?_⟩
  intro u hu θ hθ
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hδone⟩
  have hdiv : u ≤ η / (C + 1) := hu.2.trans (min_le_right _ _)
  have hCu : C * u ≤ η := by
    have h₁ : C * u ≤ (C + 1) * u := by nlinarith [hu.1]
    have h₂ : (C + 1) * u ≤ η := by
      calc
        (C + 1) * u ≤ (C + 1) * (η / (C + 1)) :=
          mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = η := by field_simp
    exact h₁.trans h₂
  calc
    A u θ ≤ C * u ^ (Q + 2) := hA u hu1 θ hθ
    _ = (C * u) * u ^ (Q + 1) := by rw [pow_succ]; ring
    _ ≤ η * u ^ (Q + 1) :=
      mul_le_mul_of_nonneg_right hCu (pow_nonneg hu.1 _)

/-- An arbitrary prescribed weighted tolerance for one full jet of two
finite reflections follows by taking one extra Taylor power and shrinking
the positive collar. -/
theorem finiteReflections_weighted_width
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m k Q : ℕ)
    (hkn : k + Q + 2 ≤ n) (hkm : k + Q + 2 ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ k (joinedProduct n φ) (u, θ) -
          iteratedFDeriv ℝ k (joinedProduct m φ) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
  have hn : k + (Q + 1) + 1 ≤ n := by omega
  have hm : k + (Q + 1) + 1 ≤ m := by omega
  obtain ⟨C, hC, hbound⟩ :=
    finiteReflections_uniform_highPower hφ n m k (Q + 1) hn hm hK
  let D : ℝ := C / (Nat.factorial (Q + 1) : ℝ)
  have hD : 0 ≤ D := div_nonneg hC (by positivity)
  apply exists_weighted_width (K := K) hD hη
  intro u hu θ hθ
  have h := hbound u hu θ hθ
  calc
    ‖iteratedFDeriv ℝ k (joinedProduct n φ) (u, θ) -
        iteratedFDeriv ℝ k (joinedProduct m φ) (u, θ)‖ ≤
        C * u ^ (Q + 1 + 1) / (Nat.factorial (Q + 1) : ℝ) := h
    _ = D * u ^ (Q + 2) := by
      dsimp [D]
      rw [show Q + 1 + 1 = Q + 2 by omega]
      ring

/-- A single positive width enforces the weighted estimate for every full
jet in a prescribed finite range. This removes the finite-jet quantifier
before selecting a diagonal sequence of shrinking supports. -/
theorem finiteReflections_weighted_common_width
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    (n m N Q : ℕ)
    (hNn : N + Q + 2 ≤ n) (hNm : N + Q + 2 ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ j ≤ N, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (joinedProduct n φ) (u, θ) -
          iteratedFDeriv ℝ j (joinedProduct m φ) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.range (N + 1), 0 ≤ u → ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (joinedProduct n φ) (u, θ) -
          iteratedFDeriv ℝ j (joinedProduct m φ) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
    rw [Finset.eventually_all]
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_range] at hj
      omega
    have hjNn : j + Q + 2 ≤ n := by omega
    have hjNm : j + Q + 2 ≤ m := by omega
    obtain ⟨δ, hδ, _, hbound⟩ :=
      finiteReflections_weighted_width hφ n m j Q hjNn hjNm hK hη
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨δ, hδ, ?_⟩
    intro u hu hu0 θ hθ
    have huδ : u ≤ δ := by
      have : |u| < δ := by simpa [Real.dist_eq] using hu
      exact (abs_of_nonneg hu0 ▸ this).le
    exact hbound u ⟨hu0, huδ⟩ θ hθ
  obtain ⟨δ₀, hδ₀, hδ₀bound⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro u hu j hj θ hθ
  have huδ₀ : dist u (0 : ℝ) < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    have hupper : u ≤ δ₀ / 2 := hu.2.trans (min_le_left _ _)
    linarith
  exact hδ₀bound huδ₀ j (Finset.mem_range.mpr (by omega)) hu.1 θ hθ

/-- The positive flat-cap coefficient differences satisfy the same
arbitrarily small weighted estimate for one selected full jet. -/
theorem finiteCapCoefficients_weighted_width
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m k Q : ℕ)
    (hkn : k + Q + 2 ≤ n) (hkm : k + Q + 2 ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ k (flatCapCoefficientN n φ ε c) (u, θ) -
          iteratedFDeriv ℝ k (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
  have hn : k + (Q + 1) + 1 ≤ n := by omega
  have hm : k + (Q + 1) + 1 ≤ m := by omega
  obtain ⟨C, hC, hbound⟩ :=
    finiteCapCoefficients_uniform_highPower hε hφ hpos n m k (Q + 1) hn hm hK
  let D : ℝ := C / (Nat.factorial (Q + 1) : ℝ)
  have hD : 0 ≤ D := div_nonneg hC (by positivity)
  apply exists_weighted_width (K := K) hD hη
  intro u hu θ hθ
  have h := hbound u hu θ hθ
  calc
    ‖iteratedFDeriv ℝ k (flatCapCoefficientN n φ ε c) (u, θ) -
        iteratedFDeriv ℝ k (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤
        C * u ^ (Q + 1 + 1) / (Nat.factorial (Q + 1) : ℝ) := h
    _ = D * u ^ (Q + 2) := by
      dsimp [D]
      rw [show Q + 1 + 1 = Q + 2 by omega]
      ring

/-- One collar width controls the weighted differences of all positive
flat-cap coefficient jets through the selected finite order. -/
theorem finiteCapCoefficients_weighted_common_width
    {φ : Plane → ℝ} {ε c : ℝ}
    (hε : 0 < ε)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (n m N Q : ℕ)
    (hNn : N + Q + 2 ≤ n) (hNm : N + Q + 2 ≤ m)
    {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) δ, ∀ j ≤ N, ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (flatCapCoefficientN n φ ε c) (u, θ) -
          iteratedFDeriv ℝ j (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.range (N + 1), 0 ≤ u → ∀ θ ∈ K,
        ‖iteratedFDeriv ℝ j (flatCapCoefficientN n φ ε c) (u, θ) -
          iteratedFDeriv ℝ j (flatCapCoefficientN m φ ε c) (u, θ)‖ ≤
          η * u ^ (Q + 1) := by
    rw [Finset.eventually_all]
    intro j hj
    have hjN : j ≤ N := by
      simp only [Finset.mem_range] at hj
      omega
    have hjNn : j + Q + 2 ≤ n := by omega
    have hjNm : j + Q + 2 ≤ m := by omega
    obtain ⟨δ, hδ, _, hbound⟩ :=
      finiteCapCoefficients_weighted_width hε hφ hpos n m j Q hjNn hjNm hK hη
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨δ, hδ, ?_⟩
    intro u hu hu0 θ hθ
    have huδ : u ≤ δ := by
      have : |u| < δ := by simpa [Real.dist_eq] using hu
      exact (abs_of_nonneg hu0 ▸ this).le
    exact hbound u ⟨hu0, huδ⟩ θ hθ
  obtain ⟨δ₀, hδ₀, hδ₀bound⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro u hu j hj θ hθ
  have huδ₀ : dist u (0 : ℝ) < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    have hupper : u ≤ δ₀ / 2 := hu.2.trans (min_le_left _ _)
    linarith
  exact hδ₀bound huδ₀ j (Finset.mem_range.mpr (by omega)) hu.1 θ hθ

end SteklovLean.ConformalFermiWeightedJetScale

/-- info: 'SteklovLean.ConformalFermiWeightedJetScale.finiteReflections_weighted_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiWeightedJetScale.finiteReflections_weighted_width

/-- info: 'SteklovLean.ConformalFermiWeightedJetScale.finiteReflections_weighted_common_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiWeightedJetScale.finiteReflections_weighted_common_width

/-- info: 'SteklovLean.ConformalFermiWeightedJetScale.finiteCapCoefficients_weighted_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiWeightedJetScale.finiteCapCoefficients_weighted_width

/-- info: 'SteklovLean.ConformalFermiWeightedJetScale.finiteCapCoefficients_weighted_common_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiWeightedJetScale.finiteCapCoefficients_weighted_common_width
