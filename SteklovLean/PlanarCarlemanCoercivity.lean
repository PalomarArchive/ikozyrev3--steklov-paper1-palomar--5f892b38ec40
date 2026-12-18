module

public import SteklovLean.PlanarAdjustedPotential

@[expose] public section

/-! # Positive Carleman coercivity for an intrinsic variable-coefficient operator

For any noncritical C3 base phase, C2 symmetric coefficients positive definite
on the test compact set construct an exponential phase and constants c, tau0.
The literal conjugated divergence operator controls c tau^3 times the L2 square
of every compact C2 test. No target inequality is supplied as a hypothesis.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace SteklovLean.PlanarCarlemanCoercivity

open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open PlanarExponentialConjugation
open PlanarCarlemanSecondOrder (integrable_of_scalar_support)

/-- Compare continuous coefficients only on the support compact set. -/
theorem integral_coefficient_mono {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f g v : Plane → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hv : Continuous v) (hvK : tsupport v ⊆ K) (hfg : ∀ x ∈ K, f x ≤ g x) :
    (∫ x, f x * v x ^ 2) ≤ ∫ x, g x * v x ^ 2 := by
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hi {a : Plane → ℝ} (ha : ContinuousOn a U) : Integrable (fun x ↦ a x * v x ^ 2) := by
    apply integrable_of_scalar_support hU hvc (hvK.trans hKU) (ha.mul (hv.continuousOn.pow 2))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  apply integral_mono (hi hf) (hi hg)
  intro x
  by_cases hx : x ∈ K
  · exact mul_le_mul_of_nonneg_right (hfg x hx) (sq_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvK h))]

/-- Only scalar polynomial absorption remains once the parameters are fixed. -/
theorem absorb_scalar (c B τ X N : ℝ) (hc : 0 < c)
    (hlarge : B / c ≤ τ) (hX : 0 ≤ X)
    (h : 2 * c * τ ^ 3 * X ≤ N + B * τ ^ 2 * X) :
    c * τ ^ 3 * X ≤ N := by
  have hB : B ≤ τ * c := (div_le_iff₀ hc).mp hlarge
  have he := mul_le_mul_of_nonneg_right hB (mul_nonneg (sq_nonneg τ) hX)
  nlinarith only [h, he]

/-- Constructed positive coercivity for all compact C2 tests. Parameters are
chosen in the order H,Cv, then kappa,c, then tau0; none depends on v or tau. -/
theorem exists_coercive_estimate {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm)
    (hpos : ∀ x ∈ K, (A x).PosDef) (hqpos : ∀ x ∈ K, 0 < energy A ψ ψ x) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ c : ℝ, 0 < c ∧ ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧
      ∀ v : Plane → ℝ, ContDiff ℝ 2 v → tsupport v ⊆ K → ∀ τ : ℝ, τ₀ ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      c * τ ^ 3 * (∫ x, v x ^ 2) ≤ ∫ x, (conjugated A φ v τ x) ^ 2 := by
  have hA1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U := fun i j ↦ (hA i j).of_le (by norm_num)
  have hψ2 : ContDiffOn ℝ 2 ψ U := hψ.of_le (by norm_num)
  obtain ⟨H, hH, Cv, hCv, he⟩ :=
    PlanarCarlemanScalarErrors.exists_scalar_error_estimate hU hK hKU hA hψ hs hpos
  obtain ⟨κ, hκ, c, hc, hp⟩ :=
    PlanarAdjustedPotential.exists_positive_adjusted_potential hU hK hKU hA1 hψ2 hqpos H
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_const.mul hψ2).exp
  let a : ℝ := 2 * H ^ 2 * κ ^ 2
  let b : ℝ := H ^ 2 * κ ^ 2 + 2 * Cv * κ ^ 5
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hf : ContinuousOn (fun x ↦ a * φ x ^ 2 + b * φ x) U :=
    (continuousOn_const.mul (hφ.continuousOn.pow 2)).add (continuousOn_const.mul hφ.continuousOn)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  let τ₀ : ℝ := max 1 (B / c)
  refine ⟨κ, hκ, c, hc, τ₀, le_max_left _ _, ?_⟩
  intro v hv hvK τ hτ
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ0 : 0 ≤ τ := by linarith
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hi {f : Plane → ℝ} (hf : ContinuousOn f U) : Integrable (fun x ↦ f x * v x ^ 2) := by
    apply integrable_of_scalar_support hU hvc (hvK.trans hKU) (hf.mul (hv.continuous.continuousOn.pow 2))
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hiV1 := hi hφ.continuousOn
  have hiV2 : Integrable (fun x ↦ φ x ^ 2 * v x ^ 2) := hi (hφ.continuousOn.pow 2)
  have hq := (PlanarCarlemanPotential.contDiffOn_energy hU hA1 hψ2 hψ2).continuousOn
  have hR := PlanarAdjustedPotential.continuousOn_cubic hU hA1 hφ
  have hiR := hi hR
  have hiQ : Integrable (fun x ↦ φ x ^ 3 * energy A ψ ψ x * v x ^ 2) :=
    hi ((hφ.continuousOn.pow 3).mul hq)
  have hadj : ContinuousOn (fun x ↦ energy A (energy A φ φ) φ x -
      H * κ ^ 3 * φ x ^ 3 * energy A ψ ψ x) U :=
    hR.sub ((continuousOn_const.mul (hφ.continuousOn.pow 3)).mul hq)
  have hpot := integral_coefficient_mono hU hK hKU continuousOn_const hadj hv.continuous hvK hp
  have hpotread (x : Plane) :
      (energy A (energy A φ φ) φ x - H * κ ^ 3 * φ x ^ 3 * energy A ψ ψ x) * v x ^ 2 =
      energy A (energy A φ φ) φ x * v x ^ 2 -
        (H * κ ^ 3) * (φ x ^ 3 * energy A ψ ψ x * v x ^ 2) := by ring
  simp_rw [hpotread] at hpot
  rw [integral_sub hiR (hiQ.const_mul _), integral_const_mul, integral_const_mul] at hpot
  have herrcoef (x : Plane) (hx : x ∈ K) :
      a * τ ^ 2 * φ x ^ 2 + b * τ * φ x ≤ B * τ ^ 2 := by
    have hbound : a * φ x ^ 2 + b * φ x ≤ B :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
    have hpoly : τ ≤ τ ^ 2 := by nlinarith
    have ht := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hb (Real.exp_pos (κ * ψ x)).le)
    have hbound' := mul_le_mul_of_nonneg_right hbound (sq_nonneg τ)
    nlinarith only [ht, hbound']
  have hτf : ContinuousOn (fun x ↦ a * τ ^ 2 * φ x ^ 2 + b * τ * φ x) U :=
    (continuousOn_const.mul (hφ.continuousOn.pow 2)).add (continuousOn_const.mul hφ.continuousOn)
  have herr := integral_coefficient_mono hU hK hKU hτf
    (continuousOn_const (c := B * τ ^ 2)) hv.continuous hvK herrcoef
  have herrread (x : Plane) : (a * τ ^ 2 * φ x ^ 2 + b * τ * φ x) * v x ^ 2 =
      (a * τ ^ 2) * (φ x ^ 2 * v x ^ 2) + (b * τ) * (φ x * v x ^ 2) := by ring
  simp_rw [herrread] at herr
  rw [integral_add (hiV2.const_mul _) (hiV1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at herr
  have hu := he κ hκ v hv hvK τ hτ0
  have hdir : 0 ≤ 3 * τ * κ ^ 2 * (∫ x, φ x * (energy A ψ v x) ^ 2) := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hpot' := mul_le_mul_of_nonneg_left hpot (by positivity : 0 ≤ 2 * τ ^ 3)
  apply absorb_scalar c B τ (∫ x, v x ^ 2) _ hc
    ((le_max_right _ _).trans hτ) (integral_nonneg fun x ↦ sq_nonneg _)
  dsimp only at hu
  dsimp only [a, b] at herr
  change c * (∫ x, v x ^ 2) ≤ _ at hpot
  change _ ≤ (∫ x, (conjugated A φ v τ x) ^ 2) + B * τ ^ 2 * (∫ x, v x ^ 2)
  nlinarith only [hu, hdir, hpot', herr]

end SteklovLean.PlanarCarlemanCoercivity

/-- info: 'SteklovLean.PlanarCarlemanCoercivity.exists_coercive_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanCoercivity.exists_coercive_estimate
