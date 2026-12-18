module

public import SteklovLean.PlanarWeightedEnergyAbsorption

@[expose] public section

/-! # A Carleman norm estimate with only scalar errors

Ellipticity and weighted integration by parts eliminate the unfavorable gradient
term. The cubic potential and three favorable directional squares remain;
scalar errors are explicit and must still be absorbed by choosing parameters.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarCarlemanScalarErrors

open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open PlanarExponentialConjugation

/-- The constants are constructed before the parameters and test function.
This estimate no longer has an unfavorable derivative term. -/
theorem exists_scalar_error_estimate {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm)
    (hpos : ∀ x ∈ K, (A x).PosDef) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ Cv : ℝ, 1 ≤ Cv ∧
      ∀ κ : ℝ, 1 ≤ κ → ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K →
      ∀ τ : ℝ, 0 ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      3 * τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
        2 * τ ^ 3 * (∫ x, energy A (energy A φ φ) φ x * v x ^ 2) ≤
      (∫ x, (conjugated A φ v τ x) ^ 2) +
        2 * H * τ ^ 3 * κ ^ 3 * (∫ x, φ x ^ 3 * energy A ψ ψ x * v x ^ 2) +
        2 * H ^ 2 * τ ^ 2 * κ ^ 2 * (∫ x, φ x ^ 2 * v x ^ 2) +
        H ^ 2 * τ * κ ^ 2 * (∫ x, φ x * v x ^ 2) +
        2 * Cv * τ * κ ^ 5 * (∫ x, φ x * v x ^ 2) := by
  obtain ⟨Cg, hCg, Cv, hCv, hu⟩ :=
    PlanarCarlemanUnabsorbedEstimate.exists_unabsorbed_estimate hU hK hKU hA hψ hs
  obtain ⟨L, hL, he⟩ := PlanarWeightedEnergyAbsorption.exists_gradient_absorption hU hK hKU
    (fun i j ↦ (hA i j).of_le (by norm_num)) (hψ.of_le (by norm_num)) hpos
  refine ⟨Cg * L, ?_, Cv, hCv, ?_⟩
  · nlinarith
  intro κ hκ v hv hvK τ hτ
  have hu' := hu κ hκ v hv hvK τ hτ
  have he' := he Cg (by linarith) κ (by linarith) v hv hvK τ hτ
  dsimp only at hu' he' ⊢
  nlinarith only [hu', he']

end SteklovLean.PlanarCarlemanScalarErrors

/-- info: 'SteklovLean.PlanarCarlemanScalarErrors.exists_scalar_error_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanScalarErrors.exists_scalar_error_estimate
