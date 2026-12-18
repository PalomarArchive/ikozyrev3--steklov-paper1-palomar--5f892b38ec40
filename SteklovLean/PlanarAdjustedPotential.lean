module

public import SteklovLean.PlanarCarlemanScalarErrors

@[expose] public section

/-! # Convexification after the gradient error has been absorbed

Choose the exponential parameter only after the ellipticity error constant H.
The remaining cubic error H kappa^3 phi^3 energy(psi,psi) is subtracted before
constructing a strictly positive uniform potential.
-/

noncomputable section
open Set
open scoped ContDiff

namespace SteklovLean.PlanarAdjustedPotential

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarDivergenceProduct
open PlanarCarlemanPotential (contDiffOn_energy)

/-- Local continuity of the literal cubic coefficient. -/
theorem continuousOn_cubic {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (energy A (energy A f f) f) U := by
  have h := PlanarTransportIntegration.continuousOn_direction hU
    (fun i ↦ (contDiffOn_flux hU hA hf i).continuousOn)
    (contDiffOn_energy hU hA hf hf)
  have heq : PlanarTransportIntegration.direction (flux A f) (energy A f f) =
      energy A (energy A f f) f :=
    funext fun x ↦ PlanarCarlemanPotential.direction_flux A f _ x
  rwa [heq] at h

/-- The adjusted potential is uniformly positive for a constructed kappa >= 1.
H is fixed before kappa; the lower bound is chosen afterwards. -/
theorem exists_positive_adjusted_potential {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 2 ψ U) (hqpos : ∀ x ∈ K, 0 < energy A ψ ψ x) (H : ℝ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ c : ℝ, 0 < c ∧
      let φ := fun y ↦ Real.exp (κ * ψ y)
      ∀ x ∈ K, c ≤ energy A (energy A φ φ) φ x -
        H * κ ^ 3 * φ x ^ 3 * energy A ψ ψ x := by
  have hq := contDiffOn_energy hU hA hψ hψ
  obtain ⟨m, hm, hqm⟩ := hK.exists_forall_le' (hq.continuousOn.mono hKU) hqpos
  have hrem : ContinuousOn (fun x ↦ energy A (energy A ψ ψ) ψ x - H * energy A ψ ψ x) U :=
    (continuousOn_cubic hU hA hψ).sub (continuousOn_const.mul hq.continuousOn)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hrem.mono hKU)
  obtain ⟨κ, hκ⟩ := exists_gt (max 1 (B / (2 * m ^ 2)))
  have hκ1 : 1 ≤ κ := le_of_lt ((le_max_left _ _).trans_lt hκ)
  have hκpos : 0 < κ := by linarith
  have hlarge : B < 2 * κ * m ^ 2 := by
    have hd : 0 < 2 * m ^ 2 := by positivity
    have ht := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hκ)
    nlinarith only [ht]
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_const.mul hψ).exp
  have hadj : ContinuousOn (fun x ↦ energy A (energy A φ φ) φ x -
      H * κ ^ 3 * φ x ^ 3 * energy A ψ ψ x) U :=
    (continuousOn_cubic hU hA hφ).sub
      ((continuousOn_const.mul (hφ.continuousOn.pow 3)).mul hq.continuousOn)
  have hp : ∀ x ∈ K, 0 < energy A (energy A φ φ) φ x -
      H * κ ^ 3 * φ x ^ 3 * energy A ψ ψ x := by
    intro x hx
    have hb := hB x hx
    rw [Real.norm_eq_abs] at hb
    have hl := (abs_le.mp hb).1
    have hqlo := hqm x hx
    have hsq : m ^ 2 ≤ (energy A ψ ψ x) ^ 2 := by nlinarith
    have hbr : 0 < 2 * κ * (energy A ψ ψ x) ^ 2 +
        energy A (energy A ψ ψ) ψ x - H * energy A ψ ψ x := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * κ by positivity) (sub_nonneg.mpr hsq)]
    rw [PlanarWeightConvexification.energy_energy_exp hU hA hψ κ (hKU hx)]
    have ht := mul_pos (mul_pos (pow_pos hκpos 3) (pow_pos (Real.exp_pos (κ * ψ x)) 3)) hbr
    dsimp only [φ]
    nlinarith only [ht]
  obtain ⟨c, hc, hb⟩ := hK.exists_forall_le' (hadj.mono hKU) hp
  exact ⟨κ, hκ1, c, hc, hb⟩

end SteklovLean.PlanarAdjustedPotential

/-- info: 'SteklovLean.PlanarAdjustedPotential.exists_positive_adjusted_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarAdjustedPotential.exists_positive_adjusted_potential
