module

public import SteklovLean.PlanarCarlemanCrossLowerBound

@[expose] public section

/-! # The literal conjugated operator controls the estimated mixed term

The estimate retains unfavorable gradient and scalar terms. It is not yet a
positive Carleman coercivity inequality or a unique continuation theorem.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.PlanarCarlemanUnabsorbedEstimate

open PlanarFluxReflection (Plane)
open PlanarZeroExtensionEquation (divergence continuousOn_divergence divergence_eq_zero_of_zero_germ)
open PlanarDivergenceProduct (energy)
open PlanarRellichGradientBound (gradientSq)
open PlanarExponentialConjugation
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- The actual conjugated operator vanishes outside the original scalar support,
even if coefficients and weight have no regularity there. -/
theorem conjugated_eq_zero_off (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) {x : Plane} (hx : x ∉ tsupport v) :
    conjugated A φ v τ x = 0 := by
  have heq : (fun y ↦ Real.exp (-τ * φ y) * v y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [conjugated, divergence_eq_zero_of_zero_germ A heq, mul_zero]

/-- The second-order part has the same support property, by locality of L. -/
theorem secondOrder_eq_zero_off (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (τ : ℝ) {x : Plane} (hx : x ∉ tsupport v) :
    secondOrderPart A φ v τ x = 0 := by
  have heq : v =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [secondOrderPart, divergence_eq_zero_of_zero_germ A heq,
    image_eq_zero_of_notMem_tsupport hx, mul_zero, add_zero]

/-- Retain half of the second-order square for the later energy absorption,
using literal conjugation on the local
coefficient domain and zero germs off the test support. -/
theorem half_secondOrder_sq_add_cross_le {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    (∫ x, (secondOrderPart A φ v τ x) ^ 2) / 2 +
      2 * (∫ x, secondOrderPart A φ v τ x * transportPart A φ v τ x) ≤
      ∫ x, (conjugated A φ v τ x) ^ 2 := by
  have hE := PlanarConjugationAdjoints.continuousOn_energy hU hA hφ hv.contDiffOn
  have hS : ContinuousOn (secondOrderPart A φ v τ) U :=
    (continuousOn_divergence hU hA hv.contDiffOn).add
      ((continuousOn_const.mul (PlanarConjugationAdjoints.continuousOn_energy hU hA hφ hφ)).mul
        hv.continuous.continuousOn)
  have hK : ContinuousOn (transportPart A φ v τ) U :=
    (continuousOn_const.mul hE).sub
      ((continuousOn_const.mul (continuousOn_divergence hU hA hφ)).mul hv.continuous.continuousOn)
  have hiSK : Integrable (fun x ↦ secondOrderPart A φ v τ x * transportPart A φ v τ x) := by
    apply integrable_of_scalar_support hU hvc hvU (hS.mul hK)
    intro x hx
    simp [transportPart, energy, HalfSpaceDivergenceExpansion.flux,
      fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have hP : ContinuousOn (conjugated A φ v τ) U :=
    (contDiffOn_const.mul hφ).exp.continuousOn.mul
      (continuousOn_divergence hU hA (((contDiffOn_const.mul hφ).exp).mul hv.contDiffOn))
  have hiP : Integrable (fun x ↦ (conjugated A φ v τ x) ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU (hP.pow 2)
    intro x hx
    simp [conjugated_eq_zero_off A φ v τ hx]
  have hiS2 : Integrable (fun x ↦ (secondOrderPart A φ v τ x) ^ 2) := by
    apply integrable_of_scalar_support hU hvc hvU (hS.pow 2)
    intro x hx
    simp [secondOrder_eq_zero_off A φ v τ hx]
  have hp (x : Plane) : (secondOrderPart A φ v τ x) ^ 2 / 2 +
      2 * (secondOrderPart A φ v τ x * transportPart A φ v τ x) ≤ (conjugated A φ v τ x) ^ 2 := by
    by_cases hx : x ∈ U
    · rw [conjugated_eq_parts hU hA hφ hv.contDiffOn τ hx (hs x hx)]
      nlinarith [sq_nonneg (secondOrderPart A φ v τ x), sq_nonneg (transportPart A φ v τ x)]
    · have hxs : x ∉ tsupport v := fun h ↦ hx (hvU h)
      simp [secondOrder_eq_zero_off A φ v τ hxs, conjugated_eq_zero_off A φ v τ hxs]
  have h := integral_mono ((hiS2.div_const 2).add (hiSK.const_mul 2)) hiP hp
  simp only [Pi.add_apply] at h
  rw [integral_add (hiS2.div_const 2) (hiSK.const_mul 2), integral_div, integral_const_mul] at h
  exact h

/-- A norm estimate for the actual conjugated operator, with both remaining
errors displayed. Constants precede all choices of kappa, v and tau. -/
theorem exists_unabsorbed_estimate {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cv : ℝ, 1 ≤ Cv ∧
      ∀ κ : ℝ, 1 ≤ κ → ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K →
      ∀ τ : ℝ, 0 ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      (∫ x, (secondOrderPart A φ v τ x) ^ 2) / 2 +
        (4 * τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) +
        2 * τ ^ 3 * (∫ x, energy A (energy A φ φ) φ x * v x ^ 2) -
        2 * Cg * τ * κ * (∫ x, φ x * gradientSq v x) -
        2 * Cv * τ * κ ^ 5 * (∫ x, φ x * v x ^ 2)) ≤
      ∫ x, (conjugated A φ v τ x) ^ 2 := by
  obtain ⟨Cg, hCg, Cv, hCv, hb⟩ :=
    PlanarCarlemanCrossLowerBound.exists_cross_lower_bound hU hK hKU hA hψ hs
  refine ⟨Cg, hCg, Cv, hCv, ?_⟩
  intro κ hκ v hv hvK τ hτ
  exact (add_le_add le_rfl (hb κ hκ v hv hvK τ hτ)).trans
    (half_secondOrder_sq_add_cross_le hU (fun i j ↦ (hA i j).of_le (by norm_num)) hs
      ((contDiffOn_const.mul (hψ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))).exp)
      hv (hK.of_isClosed_subset (isClosed_tsupport v) hvK) (hvK.trans hKU) τ)

end SteklovLean.PlanarCarlemanUnabsorbedEstimate

/-- info: 'SteklovLean.PlanarCarlemanUnabsorbedEstimate.exists_unabsorbed_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanUnabsorbedEstimate.exists_unabsorbed_estimate
