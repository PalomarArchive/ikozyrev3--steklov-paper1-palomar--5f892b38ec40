module

public import SteklovLean.PuncturedDiskPrimitive

@[expose] public section

/-! # Holomorphic branches of a purely imaginary harmonic remainder

A normalized primitive and its removable divided difference construct both
holomorphic functions on the whole disk, including the center. The formula
recovers the original remainder at every nonzero point.
-/
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ComplexConjugate
namespace SteklovLean.HarmonicPoleRemainder

/-- Factoring a holomorphic function vanishing at zero produces the two
holomorphic branches of its imaginary multiple of the real part. -/
theorem exists_branches {ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : AnalyticOnNhd ℂ ψ (ball 0 R)) (hzero : ψ 0 = 0) :
    ∃ h₁ h₂ : ℂ → ℂ, AnalyticOnNhd ℂ h₁ (ball 0 R) ∧ AnalyticOnNhd ℂ h₂ (ball 0 R) ∧
      ∀ z : ℂ, Complex.I * (ψ z).re = z * h₁ z + conj (z * h₂ z) := by
  have hd : DifferentiableOn ℂ (dslope ψ 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr hψ.differentiableOn
  have ha := hd.analyticOnNhd isOpen_ball
  let h₁ := fun z ↦ (Complex.I / 2) * dslope ψ 0 z
  let h₂ := fun z ↦ (-Complex.I / 2) * dslope ψ 0 z
  refine ⟨h₁, h₂, analyticOnNhd_const.mul ha, analyticOnNhd_const.mul ha, ?_⟩
  intro z
  have heq : z * dslope ψ 0 z = ψ z := by
    simpa only [sub_zero, hzero, smul_eq_mul] using sub_smul_dslope ψ 0 z
  have he₁ : z * h₁ z = (Complex.I / 2) * ψ z := by dsimp [h₁]; rw [← heq]; ring
  have he₂ : z * h₂ z = (-Complex.I / 2) * ψ z := by dsimp [h₂]; rw [← heq]; ring
  rw [he₁, he₂]
  have htwo : conj (2 : ℂ) = 2 := Complex.conj_ofReal 2
  rw [map_mul, map_div₀, map_neg, Complex.conj_I, htwo]
  apply Complex.ext <;> simp <;> ring

/-- A true purely imaginary remainder whose harmonic gradient extends
holomorphically has an exact two-branch form on the whole punctured disk. -/
theorem exists_normal_form {r g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hr : ∀ z ∈ ball 0 R \ {0}, DifferentiableAt ℝ r z)
    (hc : ContinuousAt (Function.update r 0 0) 0)
    (hpure : ∀ z ∈ ball 0 R \ {0}, (r z).re = 0)
    (hgrad : ∀ z ∈ ball 0 R \ {0},
      g z = (fderiv ℝ (fun w ↦ (r w).im) z 1 : ℂ) -
        Complex.I * (fderiv ℝ (fun w ↦ (r w).im) z Complex.I : ℂ)) :
    ∃ ψ h₁ h₂ : ℂ → ℂ, ψ 0 = 0 ∧ AnalyticOnNhd ℂ ψ (ball 0 R) ∧
      (∀ z ∈ ball 0 R, HasDerivAt ψ (g z) z) ∧
      AnalyticOnNhd ℂ h₁ (ball 0 R) ∧ AnalyticOnNhd ℂ h₂ (ball 0 R) ∧
      ∀ z ∈ ball 0 R \ {0}, (ψ z).re = (r z).im ∧ r z = z * h₁ z + conj (z * h₂ z) := by
  have hcim : ContinuousAt (Function.update (fun w ↦ (r w).im) 0 0) 0 := by
    have hh := Complex.continuous_im.continuousAt.comp hc
    have heq : (fun z ↦ (Function.update r 0 0 z).im) = Function.update (fun w ↦ (r w).im) 0 0 := by
      funext z
      by_cases hz : z = 0
      · subst z; simp
      · simp [Function.update_of_ne hz]
    change ContinuousAt (fun z ↦ (Function.update r 0 0 z).im) 0 at hh
    rwa [heq] at hh
  obtain ⟨ψ, hψ0, hψa, hψd, hψre⟩ := PuncturedDiskPrimitive.exists_normalized_primitive hg
    (fun z hz ↦ Complex.imCLM.differentiableAt.comp z (hr z hz)) hcim hgrad
  obtain ⟨h₁, h₂, h₁a, h₂a, heq⟩ := exists_branches hR hψa hψ0
  refine ⟨ψ, h₁, h₂, hψ0, hψa, hψd, h₁a, h₂a, ?_⟩
  intro z hz
  have hreal : (ψ z).re = (r z).im := by
    simpa only [Function.update_of_ne hz.2, Function.comp_apply, Complex.imCLM_apply] using hψre z hz.1
  refine ⟨hreal, ?_⟩
  rw [← heq, hreal]
  apply Complex.ext <;> simp [hpure z hz]

end SteklovLean.HarmonicPoleRemainder

/-- info: 'SteklovLean.HarmonicPoleRemainder.exists_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPoleRemainder.exists_branches

/-- info: 'SteklovLean.HarmonicPoleRemainder.exists_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HarmonicPoleRemainder.exists_normal_form
