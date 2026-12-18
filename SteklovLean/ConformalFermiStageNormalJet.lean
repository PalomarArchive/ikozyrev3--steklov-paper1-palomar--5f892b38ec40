module

public import SteklovLean.ConformalFermiAnnulusDerivative

@[expose] public section

/-!
# Normal-jet bounds for consecutive Fermi reflection stages

The previously established full Fréchet-jet estimate controls every normal
fiber derivative. This is the form needed by the one-variable Leibniz rule
when multiplying a stage difference by its annular cutoff.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiStageNormalJet

open ProductHalfPlaneC1Splice
open ConformalFermiShrinkingScales
open ConformalFermiIteratedChain
open ConformalFermiNormalJetBound
open SmoothHalfLineReflectionMoments

/-- The forward difference `F_(s+1) - F_s`. Its orientation is essential:
adding the cutoff corrections to `F_0` must telescope to `F_k` near the
seam. -/
def stageDifference (s : ℕ) (φ : Plane → ℝ) : Plane → ℝ :=
  joinedProduct (reflectionOrder (s + 1)) φ -
    joinedProduct (reflectionOrder s) φ

theorem stageDifference_contDiff
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left) (s : ℕ) :
    ContDiff ℝ s (stageDifference s φ) := by
  have h₁ : s ≤ reflectionOrder s := by unfold reflectionOrder; omega
  have h₂ : s ≤ reflectionOrder (s + 1) := by unfold reflectionOrder; omega
  have hf₁ : ContDiff ℝ s (joinedProduct (reflectionOrder s) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder s) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast h₁)
  have hf₂ : ContDiff ℝ s (joinedProduct (reflectionOrder (s + 1)) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder (s + 1)) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast h₂)
  unfold stageDifference
  exact hf₂.sub hf₁

theorem stageDifference_normalJet_bound
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) (s j : ℕ) (hj : j ≤ s)
    {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) (radius hφ hK s)) (hθ : θ ∈ K) :
    ‖iteratedDeriv j (fun v : ℝ => stageDifference s φ (v, θ)) u‖ ≤
      (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
  have h₁ : ContDiff ℝ s (joinedProduct (reflectionOrder s) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder s) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast (show s ≤ reflectionOrder s by
        unfold reflectionOrder; omega))
  have h₂ : ContDiff ℝ s (joinedProduct (reflectionOrder (s + 1)) φ) :=
    (joinedProduct_contDiff_order (reflectionOrder (s + 1)) (hφ.of_le (by simp))).of_le
      (by exact_mod_cast (show s ≤ reflectionOrder (s + 1) by
        unfold reflectionOrder; omega))
  calc
    ‖iteratedDeriv j (fun v : ℝ => stageDifference s φ (v, θ)) u‖ ≤
        ‖iteratedFDeriv ℝ j (stageDifference s φ) (u, θ)‖ :=
          norm_normalFiber_iteratedDeriv_le (stageDifference_contDiff hφ s) j hj θ u
    _ = ‖iteratedFDeriv ℝ j (joinedProduct (reflectionOrder (s + 1)) φ) (u, θ) -
          iteratedFDeriv ℝ j (joinedProduct (reflectionOrder s) φ) (u, θ)‖ := by
          rw [show stageDifference s φ = joinedProduct (reflectionOrder (s + 1)) φ -
            joinedProduct (reflectionOrder s) φ from rfl]
          rw [iteratedFDeriv_sub (h₂.of_le (by exact_mod_cast hj))
            (h₁.of_le (by exact_mod_cast hj))]
          rfl
    _ ≤ (1 / 2 : ℝ) ^ (s + 1) * u ^ (s + 1) := by
      rw [norm_sub_rev]
      exact radius_stage_bound hφ hK s u hu j hj θ hθ

end SteklovLean.ConformalFermiStageNormalJet

/-- info: 'SteklovLean.ConformalFermiStageNormalJet.stageDifference_normalJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiStageNormalJet.stageDifference_normalJet_bound
