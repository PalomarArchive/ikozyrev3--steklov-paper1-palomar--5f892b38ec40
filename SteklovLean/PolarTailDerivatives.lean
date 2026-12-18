module

public import SteklovLean.PolarAnalyticDecay

@[expose] public section

/-! # Transferring actual mixed derivatives on a whole physical tail

Pointwise identities on an open radial tail identify all ordinary mixed
partial derivatives, independently of the total extensions outside that tail.
-/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace SteklovLean.PolarTailDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual mixed partial derivative of a curried physical polar function. -/
def mixedPartial (F : ℝ → ℝ → E) (k ℓ : ℕ) (r φ : ℝ) : E :=
  iteratedDeriv k (fun s ↦ iteratedDeriv ℓ (F s) φ) r

/-- Agreement on the whole open radial tail identifies every actual mixed
partial derivative at every point of that tail. -/
theorem mixedPartial_eq_of_tail {F G : ℝ → ℝ → E} {S r : ℝ}
    (h : ∀ s : ℝ, S < s → ∀ θ : ℝ, F s θ = G s θ) (hr : S < r) (k ℓ : ℕ) (φ : ℝ) :
    mixedPartial F k ℓ r φ = mixedPartial G k ℓ r φ := by
  have he : (fun s ↦ iteratedDeriv ℓ (F s) φ) =ᶠ[𝓝 r]
      (fun s ↦ iteratedDeriv ℓ (G s) φ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [show F s = G s from funext (h s hs)]
  exact he.iteratedDeriv_eq k

/-- A proved analytic zero-jet reading transfers all decay estimates to the
literal original physical function, uniformly in its full angular variable. -/
theorem exists_bound_of_reading {F : ℝ → ℝ → E} {f : ℂ → E} {R S : ℝ}
    (hR : 0 < R) (hS : 0 ≤ S) (hSR : 2 / R ≤ S)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0)
    (he : ∀ r : ℝ, S < r → ∀ φ : ℝ, F r φ = f (PolarReciprocalCoordinate.reciprocal r φ))
    (k ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, S < r → ∀ φ : ℝ,
      ‖mixedPartial F k ℓ r φ‖ ≤ C / r ^ (k + 2) := by
  obtain ⟨C, hC, hc⟩ := PolarAnalyticDecay.exists_mixed_bound hR hf hf0 hd k ℓ
  refine ⟨C, hC, fun r hr φ ↦ ?_⟩
  rw [mixedPartial_eq_of_tail he hr k ℓ φ]
  exact hc r (hS.trans_lt hr) (hSR.trans_lt hr) φ

end SteklovLean.PolarTailDerivatives

/-- info: 'SteklovLean.PolarTailDerivatives.mixedPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarTailDerivatives.mixedPartial

/-- info: 'SteklovLean.PolarTailDerivatives.mixedPartial_eq_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarTailDerivatives.mixedPartial_eq_of_tail

/-- info: 'SteklovLean.PolarTailDerivatives.exists_bound_of_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarTailDerivatives.exists_bound_of_reading
