module

public import SteklovLean.PlaneSmoothDifferenceLimit
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.PlaneWeakDifferenceIdentification
open PlaneDifferenceIntegration

/-- A local weak L2 limit of differences satisfies the derivative test
identity. The global L1/L2 reading is suitable for a compactly localized
original field; no smoothness of that field or derivative identity is assumed. -/
theorem equation (V : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 volume) (hf1 : Integrable f volume)
    (hg : MemLp g 2 (volume.restrict V)) (v : ℝ × ℝ)
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0))
    (hw : ∀ φ : ℝ × ℝ → ℝ, MemLp φ 2 (volume.restrict V) →
      Tendsto (fun n ↦ ∫ x in V, quotient f v (s n) x*φ x) atTop (𝓝 (∫ x in V, g x*φ x)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ V) :
    IntegrableOn (fun x ↦ g x*φ x) V volume ∧
    IntegrableOn (fun x ↦ f x*fderiv ℝ φ x v) V volume ∧
    (∫ x in V, g x*φ x) = -(∫ x in V, f x*fderiv ℝ φ x v) := by
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdL : MemLp (fun x ↦ fderiv ℝ φ x v) 2 volume :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hleft := hw φ (hφL.restrict V)
  have hright := (PlaneSmoothDifferenceLimit.pairing volume f φ hf1 hφ hc v
    (fun n ↦ -(s n)) (fun n ↦ neg_ne_zero.mpr (hs n)) (by simpa only [neg_zero] using ht.neg)).neg
  have he (n : ℕ) : (∫ x in V, quotient f v (s n) x*φ x) =
      -(∫ x, f x*quotient φ v (-(s n)) x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsub hy)), mul_zero])]
    exact (integration_by_parts hf hφL v (s n)).2.2
  simp_rw [← he] at hright
  have hlim := tendsto_nhds_unique hleft hright
  have heD : (∫ x in V, f x*fderiv ℝ φ x v) = ∫ x, f x*fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hd : fderiv ℝ φ x v = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ φ y v)
      intro hy
      exact hx (hsub ((tsupport_fderiv_apply_subset ℝ v) hy))
    rw [hd, mul_zero]
  rw [← heD] at hlim
  exact ⟨hg.integrable_mul (hφL.restrict V), (hf.integrable_mul hdL).integrableOn, hlim⟩

end SteklovLean.PlaneWeakDifferenceIdentification

/-- info: 'SteklovLean.PlaneWeakDifferenceIdentification.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakDifferenceIdentification.equation
