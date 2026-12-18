module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SteklovLean.AdjointTraceCore
variable {R H B : Type*}
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  (β : R →L[ℝ] H) (a A : B →L[ℝ] H) (Z : B →L[ℝ] R)
  (htrace : ∀ v, β (Z v) = a v)
  (hsolution : ∀ v, Z v = β.adjoint (A v + a v))
include htrace hsolution

/-- The physical conormal form plus boundary mass is the actual energy form. -/
theorem energy_pairing (v u : B) :
    inner ℝ (A v) (a u) + inner ℝ (a v) (a u) = inner ℝ (Z v) (Z u) := by
  rw [← inner_add_left,hsolution v,ContinuousLinearMap.adjoint_inner_left,htrace]

/-- The conormal core is symmetric on the original boundary data. -/
theorem symmetric (v u : B) : inner ℝ (a v) (A u) = inner ℝ (A v) (a u) := by
  have h1 := energy_pairing β a A Z htrace hsolution v u
  have h2 := energy_pairing β a A Z htrace hsolution u v
  have he := real_inner_comm (Z u) (Z v)
  have ha := real_inner_comm (a u) (a v)
  have hA := real_inner_comm (A u) (a v)
  linarith

/-- For a contractive trace, subtracting boundary mass leaves a nonnegative
gradient form. This concerns the finite-energy core before normalization. -/
theorem nonnegative (hβ : ∀ w, ‖β w‖ ≤ ‖w‖) (v : B) : 0 ≤ inner ℝ (A v) (a v) := by
  have h := energy_pairing β a A Z htrace hsolution v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have hn := hβ (Z v)
  rw [htrace] at hn
  have hs := (sq_le_sq₀ (norm_nonneg (a v)) (norm_nonneg (Z v))).mpr hn
  linarith

end SteklovLean.AdjointTraceCore

/-- info: 'SteklovLean.AdjointTraceCore.energy_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceCore.energy_pairing

/-- info: 'SteklovLean.AdjointTraceCore.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceCore.symmetric

/-- info: 'SteklovLean.AdjointTraceCore.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AdjointTraceCore.nonnegative
