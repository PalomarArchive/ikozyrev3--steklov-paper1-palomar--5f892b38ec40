module

public import SteklovLean.PlanarCarlemanCoercivity

@[expose] public section

/-! # Weighted Carleman estimates for locally C2 solutions and cutoffs

The exponential test glues to a global C2 compact test because its support lies
inside the open regularity domain. No smoothing or additional scalar regularity
is assumed. The cutoff error is the literal variable-coefficient divergence.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace SteklovLean.PlanarCarlemanLocalization

open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open PlanarZeroExtensionEquation (divergence)
open PlanarExponentialConjugation

/-- Local regularity of any order glues globally through the zero germ. -/
theorem contDiff_of_local {n : ℕ∞ω} {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ n f U) (hfU : tsupport f ⊆ U) :
    ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxs : x ∉ tsupport f := fun h ↦ hx (hfU h)
    have heq : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxs] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- Positive coercivity in the original weighted-divergence formulation.
Local C2 regularity of the compact scalar suffices. -/
theorem exists_weighted_estimate {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm)
    (hpos : ∀ x ∈ K, (A x).PosDef) (hqpos : ∀ x ∈ K, 0 < energy A ψ ψ x) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ c : ℝ, 0 < c ∧ ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧
      ∀ u : Plane → ℝ, ContDiffOn ℝ 2 u U → tsupport u ⊆ K → ∀ τ : ℝ, τ₀ ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * u x) ^ 2) ≤
        ∫ x, (Real.exp (τ * φ x) * divergence A u x) ^ 2 := by
  obtain ⟨κ, hκ, c, hc, τ₀, hτ₀, he⟩ :=
    PlanarCarlemanCoercivity.exists_coercive_estimate hU hK hKU hA hψ hs hpos hqpos
  refine ⟨κ, hκ, c, hc, τ₀, hτ₀, ?_⟩
  intro u hu huK τ hτ
  let φ : Plane → ℝ := fun y ↦ Real.exp (κ * ψ y)
  let v : Plane → ℝ := fun y ↦ Real.exp (τ * φ y) * u y
  have hφ : ContDiffOn ℝ 2 φ U := (contDiffOn_const.mul (hψ.of_le (by norm_num))).exp
  have hvU : ContDiffOn ℝ 2 v U := ((contDiffOn_const.mul hφ).exp).mul hu
  have hvK : tsupport v ⊆ K := tsupport_mul_subset_right.trans huK
  have hv : ContDiff ℝ 2 v := contDiff_of_local hU hvU (hvK.trans hKU)
  have h := he v hv hvK τ hτ
  dsimp only [v] at h
  change c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * u x) ^ 2) ≤
    ∫ x, (conjugated A φ (fun y ↦ Real.exp (τ * φ y) * u y) τ x) ^ 2 at h
  simp_rw [conjugated_exp_mul] at h
  exact h

/-- The same constructed constants apply to any local solution and C2 cutoff.
The right side contains only derivatives of the cutoff and the solution. -/
theorem exists_cutoff_estimate {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {ψ : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hψ : ContDiffOn ℝ 3 ψ U) (hs : ∀ x ∈ U, (A x).IsSymm)
    (hpos : ∀ x ∈ K, (A x).PosDef) (hqpos : ∀ x ∈ K, 0 < energy A ψ ψ x) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ c : ℝ, 0 < c ∧ ∃ τ₀ : ℝ, 1 ≤ τ₀ ∧
      ∀ χ w : Plane → ℝ, ContDiffOn ℝ 2 χ U → tsupport χ ⊆ K →
      ContDiffOn ℝ 2 w U → (∀ x ∈ U, divergence A w x = 0) →
      ∀ τ : ℝ, τ₀ ≤ τ →
      let φ := fun y ↦ Real.exp (κ * ψ y)
      c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * (χ x * w x)) ^ 2) ≤
        ∫ x, (Real.exp (τ * φ x) *
          (w x * divergence A χ x + 2 * energy A χ w x)) ^ 2 := by
  obtain ⟨κ, hκ, c, hc, τ₀, hτ₀, he⟩ :=
    exists_weighted_estimate hU hK hKU hA hψ hs hpos hqpos
  refine ⟨κ, hκ, c, hc, τ₀, hτ₀, ?_⟩
  intro χ w hχ hχK hw hwsol τ hτ
  have h := he (χ * w) (hχ.mul hw) (tsupport_mul_subset_left.trans hχK) τ hτ
  have hread (x : Plane) : divergence A (χ * w) x =
      w x * divergence A χ x + 2 * energy A χ w x := by
    by_cases hx : x ∈ U
    · rw [PlanarDivergenceProduct.divergence_mul hU
        (fun i j ↦ (hA i j).of_le (by norm_num)) hχ hw hx,
        hwsol x hx, PlanarDivergenceProduct.energy_symm A w χ x (hs x hx)]
      ring
    · have hxs : x ∉ tsupport χ := fun h ↦ hx (hKU (hχK h))
      have hz : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hprod : χ * w =ᶠ[𝓝 x] 0 := by
        filter_upwards [hz] with y hy
        simp [hy]
      rw [PlanarZeroExtensionEquation.divergence_eq_zero_of_zero_germ A hprod,
        PlanarZeroExtensionEquation.divergence_eq_zero_of_zero_germ A hz]
      simp [energy, fderiv_of_notMem_tsupport ℝ hxs]
  dsimp only at h ⊢
  simp_rw [hread] at h
  exact h

end SteklovLean.PlanarCarlemanLocalization

/-- info: 'SteklovLean.PlanarCarlemanLocalization.exists_cutoff_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanLocalization.exists_cutoff_estimate
