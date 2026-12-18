module

public import SteklovLean.WeakDeriv
public import SteklovLean.ChartOverlap

@[expose] public section

/-!
# Complex smooth tests for compactly supported real weak derivatives

Real weak L² pairs admit complex tests by taking real and imaginary parts.
Compact support of the pair then permits arbitrary smooth tests, using a
cutoff equal to one on a neighbourhood of both supports.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.WeakLineComplexTest

open WeakDeriv

private theorem complex_compact_test {u v : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : HasWeakLineDerivAt volume u v 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ t, (u t : ℂ) * deriv φ t) = -(∫ t, (v t : ℂ) * φ t) := by
  have hdiff := hφ.differentiable (by simp)
  have hre : ContDiff ℝ ∞ (fun t ↦ (φ t).re) := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ ∞ (fun t ↦ (φ t).im) := Complex.imCLM.contDiff.comp hφ
  have hre' (t : ℝ) : deriv (fun t ↦ (φ t).re) t = (deriv φ t).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv
  have him' (t : ℝ) : deriv (fun t ↦ (φ t).im) t = (deriv φ t).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv
  have hrec : HasCompactSupport (fun t ↦ (φ t).re) := hφc.comp_left (by simp)
  have himc : HasCompactSupport (fun t ↦ (φ t).im) := hφc.comp_left (by simp)
  have hr := h _ hre hrec
  have hi := h _ him himc
  simp only [fderiv_apply_one_eq_deriv, hre', him'] at hr hi
  have hiu : Integrable (fun t ↦ (u t : ℂ) * deriv φ t) :=
    memLp_one_iff_integrable.mp
      (hu.ofReal.mul ((((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hφc.deriv) :
        MemLp (deriv φ) 2 volume)))
  have hiv : Integrable (fun t ↦ (v t : ℂ) * φ t) :=
    memLp_one_iff_integrable.mp
      (hv.ofReal.mul (hφ.continuous.memLp_of_hasCompactSupport hφc : MemLp φ 2 volume))
  apply Complex.ext
  · rw [Complex.neg_re]
    rw [← show (∫ t, ((u t : ℂ) * deriv φ t).re) = (∫ t, (u t : ℂ) * deriv φ t).re from integral_re hiu,
      ← show (∫ t, ((v t : ℂ) * φ t).re) = (∫ t, (v t : ℂ) * φ t).re from integral_re hiv]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hr
  · rw [Complex.neg_im]
    rw [← show (∫ t, ((u t : ℂ) * deriv φ t).im) = (∫ t, (u t : ℂ) * deriv φ t).im from integral_im hiu,
      ← show (∫ t, ((v t : ℂ) * φ t).im) = (∫ t, (v t : ℂ) * φ t).im from integral_im hiv]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hi

/-- An actual real weak L² pair with compact support satisfies integration
by parts against every complex smooth function. No integrability is assumed
for the test alone; the products are localized by the supports of the pair. -/
theorem complex_smooth_test {u v : ℝ → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : HasWeakLineDerivAt volume u v 1)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ t, (u t : ℂ) * deriv φ t) = -(∫ t, (v t : ℂ) * φ t) := by
  let K := tsupport u ∪ tsupport v
  obtain ⟨χ, hχ, hχc, _, hχnear, hχK⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open
      (huc.union hvc : IsCompact K) isOpen_univ (subset_univ K)
  let ψ : ℝ → ℂ := fun t ↦ (χ t : ℂ) * φ t
  have hψ : ContDiff ℝ ∞ ψ := ((@RCLike.ofRealCLM ℂ _).contDiff.comp hχ).mul hφ
  have hχcc : HasCompactSupport (fun t ↦ (χ t : ℂ)) :=
    hχc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)
  have hψc : HasCompactSupport ψ := hχcc.mul_right (f' := φ)
  have he (t : ℝ) (ht : t ∈ K) : ψ =ᶠ[𝓝 t] φ := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp hχnear t ht] with x hx
    simp only [ψ, hx, Complex.ofReal_one, one_mul]
  have hleft : (fun t ↦ (u t : ℂ) * deriv ψ t) = fun t ↦ (u t : ℂ) * deriv φ t := by
    funext t
    by_cases ht : t ∈ tsupport u
    · rw [(he t (Or.inl ht)).deriv_eq]
    · rw [image_eq_zero_of_notMem_tsupport ht, Complex.ofReal_zero, zero_mul, zero_mul]
  have hright : (fun t ↦ (v t : ℂ) * ψ t) = fun t ↦ (v t : ℂ) * φ t := by
    funext t
    by_cases ht : t ∈ tsupport v
    · rw [(he t (Or.inr ht)).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport ht, Complex.ofReal_zero, zero_mul, zero_mul]
  have H := complex_compact_test hu hv h hψ hψc
  rw [hleft, hright] at H
  exact H

end SteklovLean.WeakLineComplexTest

section AxiomCheck

/-- info: 'SteklovLean.WeakLineComplexTest.complex_smooth_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakLineComplexTest.complex_smooth_test

end AxiomCheck
