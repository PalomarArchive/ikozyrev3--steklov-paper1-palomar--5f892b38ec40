module

public import SteklovLean.ConformalFermiLocalizedCorrection
public import SteklovLean.ConformalFermiFiniteCollarC3

@[expose] public section

/-!
# Angular periodicity of the single diagonal Fermi continuation

The radii and normal cutoffs are independent of angle. Each finite reflected
stage respects the source's old-side angular period, hence so does the
forward stage difference and its correction. The same fixed infinite sum
therefore has the original period, without replacing it by a separate
periodic extension.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.ConformalFermiDiagonalPeriodic

open ProductHalfPlaneC1Splice
open ConformalFermiStageNormalJet
open ConformalFermiStageCorrection
open ConformalFermiCorrectionSummability
open ConformalFermiFiniteCollarC3

theorem stageDifference_periodic_of_old (s : ℕ) (φ : Plane → ℝ)
    (T u θ : ℝ)
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    stageDifference s φ (u, θ + T) = stageDifference s φ (u, θ) := by
  unfold stageDifference
  simp only [Pi.sub_apply]
  rw [joinedProduct_periodic_of_old _ φ T u θ hper,
    joinedProduct_periodic_of_old _ φ T u θ hper]

theorem correction_periodic_of_old
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s : ℕ) (T u θ : ℝ)
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    correction hφ hK s (u, θ + T) = correction hφ hK s (u, θ) := by
  simp only [correction]
  rw [stageDifference_periodic_of_old s φ T u θ hper]

/-- The actual single diagonal extension keeps every angular period of
the old-side source, globally on the full product plane. -/
theorem diagonalExtension_periodic_of_old
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (T u θ : ℝ)
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    diagonalExtension hφ hK (u, θ + T) =
      diagonalExtension hφ hK (u, θ) := by
  unfold diagonalExtension
  rw [joinedProduct_periodic_of_old _ φ T u θ hper]
  congr 1
  apply tsum_congr
  intro s
  exact correction_periodic_of_old hφ hK s T u θ hper

end SteklovLean.ConformalFermiDiagonalPeriodic

/-- info: 'SteklovLean.ConformalFermiDiagonalPeriodic.diagonalExtension_periodic_of_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiDiagonalPeriodic.diagonalExtension_periodic_of_old
