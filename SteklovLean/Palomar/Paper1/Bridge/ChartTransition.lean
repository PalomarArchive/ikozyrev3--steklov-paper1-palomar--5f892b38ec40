module

public import SteklovLean.Palomar.Paper1.Bridge.ChartCofinality
public import SteklovLean.ConformalPunctureChartTransitionMetric
public import SteklovLean.CofinalConformalPunctureTransition

@[expose] public section

/-! The actual transition between arbitrary public punctures is removable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology ComplexConjugate
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

theorem puncture_inverse_metric {z : ℂ} (hz : z ∈ P.chart.target) (ξ η : ℂ) :
    (surfaceMetric S).inner (P.chart.symm z)
      (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z ξ)
      (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z η) =
      P.factor (P.chart.symm z) * inner ℝ ξ η := by
  rw [surfaceMetric_inner]
  have h := P.conformal (P.chart.symm z) (P.chart.map_target hz)
    (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z ξ)
    (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z η)
  have hξ := ConformalPunctureChartTransitionMetric.mfderiv_apply_mfderiv_symm P.chart
    (P.smooth.of_le (by simp)) (P.inverse_smooth.of_le (by simp)) hz ξ
  have hη := ConformalPunctureChartTransitionMetric.mfderiv_apply_mfderiv_symm P.chart
    (P.smooth.of_le (by simp)) (P.inverse_smooth.of_le (by simp)) hz η
  change mfderiv I 𝓘(ℝ, ℂ) P.chart (P.chart.symm z)
    (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z ξ) = ξ at hξ
  change mfderiv I 𝓘(ℝ, ℂ) P.chart (P.chart.symm z)
    (mfderiv 𝓘(ℝ, ℂ) I P.chart.symm z η) = η at hη
  simpa only [hξ, hη] using h

def punctureChange (Q : Puncture S) : ℂ → ℂ :=
  Function.update (P.chart ∘ Q.chart.symm) 0 0

theorem punctureChange_analytic_or_conjugate (Q : Puncture S) :
    AnalyticAt ℂ (punctureChange S P Q) 0 ∨
      AnalyticAt ℂ (fun z ↦ punctureChange S P Q (conj z)) 0 := by
  obtain ⟨ρ, hρ, han⟩ :=
    HuberH3H4PunctureCompatibility.exists_removable_transition_of_cofinal_actual_charts
      (surfaceMetric S) P.chart Q.chart
      (fun z ↦ P.factor (P.chart.symm z)) (fun z ↦ Q.factor (Q.chart.symm z))
      P.smooth P.inverse_smooth Q.inverse_smooth
      (fun z hz ↦ P.factor_pos _ (P.chart.map_target hz))
      (fun z hz ↦ Q.factor_pos _ (Q.chart.map_target hz))
      (fun z hz ↦ puncture_inverse_metric S P hz)
      (fun z hz ↦ puncture_inverse_metric S Q hz)
      Q.radius_pos Q.target_eq (puncture_charts_cofinal S P Q)
  rcases han with h | h
  · exact Or.inl h
  · apply Or.inr
    convert h using 1
    funext z
    by_cases hz : z = 0
    · subst z; simp [punctureChange]
    · simp [punctureChange, Function.update_of_ne hz, hz]

end Palomar.Paper1.Bridge
