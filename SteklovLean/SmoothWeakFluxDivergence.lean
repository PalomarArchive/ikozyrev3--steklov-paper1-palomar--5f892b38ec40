module

public import SteklovLean.C1WeakHarmonic

@[expose] public section

/-! Pointwise divergence of an actual smooth variable flux from compact tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.SmoothWeakFluxDivergence
open EuclideanClosable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The true derivative trace of a C1 flux vanishes pointwise on its original
open test domain. Axes are explicit and need not be an orthonormal basis. -/
theorem divergence_eq_zero (v : Fin 2 → E) {g : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hg : ∀ i, ContDiffOn ℝ 1 (g i) U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, g i x * fderiv ℝ φ x (v i)) = 0) :
    ∀ x ∈ U, (∑ i : Fin 2, fderiv ℝ (g i) x (v i)) = 0 := by
  have hq (i : Fin 2) : ContinuousOn (fun x ↦ fderiv ℝ (g i) x (v i)) U :=
    ((hg i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := v i))
  let q := fun x ↦ ∑ i, fderiv ℝ (g i) x (v i)
  have hqc : ContinuousOn q U := continuousOn_finsetSum _ (fun i _ ↦ hq i)
  have hscalar : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x • q x) = 0 := by
    intro φ hφ hφc hφU
    have hsum := hh φ (hφ.of_le (by simp)) hφc hφU
    have hdi (i : Fin 2) := integral_fderiv_mul_test (μ := (volume : Measure E)) (v i) hU
      (fun x hx ↦ ((hg i).differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx))
      (hg i).continuousOn (hq i) hφ hφc hφU
    have hi (i : Fin 2) : Integrable (fun x ↦ g i x * fderiv ℝ φ x (v i)) :=
      (continuous_mul_of_continuousOn hU (hg i).continuousOn
        (contDiff_fderiv_apply hφ (v i)).continuous
        ((tsupport_fderiv_apply_subset (v i)).trans hφU)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφc (v i)).mul_left
    have hqi (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ (g i) x (v i) * φ x) :=
      (continuous_mul_of_continuousOn hU (hq i) hφ.continuous hφU).integrable_of_hasCompactSupport hφc.mul_left
    have hI : (∫ x, q x * φ x) = 0 := by
      simp only [q, Fin.sum_univ_two, add_mul]
      rw [integral_add (hqi 0) (hqi 1), hdi 0, hdi 1]
      simp only [Fin.sum_univ_two] at hsum
      rw [integral_add (hi 0) (hi 1)] at hsum
      linarith
    simpa only [smul_eq_mul, mul_comm] using hI
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqc.locallyIntegrableOn hU.measurableSet) hscalar
  have har : q =ᵐ[volume.restrict U] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hae.filter_mono ae_restrict_le, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx hxU
  have hzero := Measure.eqOn_open_of_ae_eq har hU hqc continuousOn_const
  exact hzero
end SteklovLean.SmoothWeakFluxDivergence
/-- info: 'SteklovLean.SmoothWeakFluxDivergence.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothWeakFluxDivergence.divergence_eq_zero
