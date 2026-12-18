module

public import SteklovLean.Palomar.Paper1.Bridge.ChartTransition

@[expose] public section

/-! Filled actual chart transitions are smooth local inverses at the puncture. -/
noncomputable section
set_option autoImplicit false
open Manifold Set Metric Filter
open scoped ContDiff Manifold Topology ComplexConjugate
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P Q : Puncture S)

@[simp] theorem punctureChange_zero : punctureChange S P Q 0 = 0 := by
  simp [punctureChange]

theorem punctureChange_contDiffAt : ContDiffAt ℝ 1 (punctureChange S P Q) 0 := by
  rcases punctureChange_analytic_or_conjugate S P Q with h | h
  · exact h.contDiffAt.restrict_scalars ℝ
  · have hs : ContDiffAt ℝ 1 (fun z ↦ punctureChange S P Q (conj z)) 0 :=
      h.contDiffAt.restrict_scalars ℝ
    have hc : ContDiffAt ℝ 1 (fun z : ℂ ↦ conj z) 0 := Complex.conjCLE.contDiff.contDiffAt
    have hs' : ContDiffAt ℝ 1 (fun z ↦ punctureChange S P Q (conj z)) (conj 0) := by
      simpa using hs
    simpa only [Function.comp_def, starRingEnd_apply, star_star] using hs'.comp (0 : ℂ) hc

theorem punctureChange_eventually_leftInverse :
    punctureChange S Q P ∘ punctureChange S P Q =ᶠ[𝓝 (0 : ℂ)] id := by
  obtain ⟨r, hr, htail⟩ := puncture_charts_cofinal S P Q 1 (by norm_num)
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hr Q.radius_pos)] with z hz
  by_cases hz0 : z = 0
  · subst z
    simp [Function.comp_def]
  have hzr : z ∈ ball (0 : ℂ) r \ {0} :=
    ⟨ball_subset_ball (min_le_left _ _) hz, by simpa using hz0⟩
  have hzt : z ∈ Q.chart.target := by
    rw [Q.target_eq]
    exact ⟨ball_subset_ball (min_le_right _ _) hz, by simpa using hz0⟩
  have hs := (htail z hzr).1
  have hPt := P.chart.map_source hs
  rw [P.target_eq] at hPt
  have hp0 : P.chart (Q.chart.symm z) ≠ 0 := by simpa using hPt.2
  simp only [Function.comp_apply, punctureChange, Function.update_of_ne hz0,
    Function.update_of_ne hp0]
  rw [P.chart.left_inv hs, Q.chart.right_inv hzt]
  rfl

end Palomar.Paper1.Bridge
