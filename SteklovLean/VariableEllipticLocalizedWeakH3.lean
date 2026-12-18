module

public import SteklovLean.VariableEllipticCutoffSource
public import SteklovLean.VariableEllipticWeakH3

@[expose] public section

/-!
# Local physical divergence equations imply the weak H³ gain

This module joins the noncircular cutoff-source calculation to the existing
variable-coefficient `H² → H³` theorem.  Its hypotheses expose only a local
physical equation and the already known global weak `W²,²` jet.  The global
source and its weak derivative are constructed internally.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticLocalizedWeakH3

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticCutoffSource

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A local physical equation with a weakly differentiable `L²` load gives
the exact third weak derivatives on every inner patch satisfying the usual
uniform ellipticity and difference-quotient bounds. -/
theorem exists_third_derivatives
    {U : Set (ℝ × ℝ)}
    (χ η : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {f r R : ℝ × ℝ → ℝ}
    (G : Fin 2 → ℝ × ℝ → ℝ) (H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ) (k : Fin 2)
    (hf : MemLp f 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j i, MemLp (H j i) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume (G j) (H j i) (w i))
    (hr : MemLp r 2 volume) (hR : MemLp R 2 volume)
    (hrweak : HasWeakLineDerivAt volume r R (w k))
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (horig : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ r x * φ x) volume ∧
      (∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i)) =
        ∫ x, r x * φ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D)
    (hδa : 0 < δa)
    (hrη : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (ha : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ coefficient χ a i j (x + h • w q)) K)
    (hb : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (quotient (coefficient χ a i j) (w q) h) K)
    (hell : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa →
      ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * coefficient χ a i j (x + h • w q) * ξ j)
    (haB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (coefficient χ a i j (x + h • w q)) ^ 2) ≤ C)
    (hbB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (quotient (coefficient χ a i j) (w q) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
      ∀ x ∈ V, x + h • w q ∈ K) :
    ∃ δ B₃ : ℝ, 0 < δ ∧ 0 ≤ B₃ ∧
      ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (J i q) 2 (volume.restrict V) ∧
        (∫ x in V, (J i q x) ^ 2) ≤ B₃ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (H i k) (J i q) (w q) V := by
  let ρ := source χ r a G w
  let dρ := derivative χ r R a G (fun j ↦ H j k) w k
  let A := coefficient χ a
  have hρ : MemLp ρ 2 volume :=
    source_memLp χ r a G w hχ hχc hac has hr hG
  have hdρ : MemLp dρ 2 volume :=
    derivative_memLp χ r R a G (fun j ↦ H j k) w k
      hχ hχc hac has hr hR hG (fun j ↦ hH j k)
  have hρweak : HasWeakLineDerivAt volume ρ dρ (w k) :=
    VariableEllipticCutoffSource.hasWeakLineDerivAt
      χ r R a G (fun j ↦ H j k) w k hχ hχc hac has hr hR hG
        (fun j ↦ hH j k) hrweak (fun j ↦ hsecond j k)
  have hAcompact : ∀ i j, HasCompactSupport (A i j) :=
    coefficient_hasCompactSupport a hχc
  have hAsmooth : ∀ i j, ContDiff ℝ ∞ (A i j) :=
    coefficient_contDiff a hχ has
  have hEq : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux A G i x) =
        ∫ x, φ x * ρ x := by
    intro φ hφ hφc
    exact VariableEllipticCutoffSource.equation χ r a G w hχ hχc hχU
      hac has hr hG horig φ hφ hφc
  exact VariableEllipticWeakH3.exists_third_derivatives
    η hη hK hηK hV hVK hone G H dρ w k hf hG hH hfirst hsecond
      hρ hdρ hρweak A hAcompact hAsmooth hEq
      κ C B D δa hκ hC hD0 hδa hrη ha hb hell haB hbB hdB
      δg hδg hinnerShift

end SteklovLean.VariableEllipticLocalizedWeakH3

/-- info: 'SteklovLean.VariableEllipticLocalizedWeakH3.exists_third_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticLocalizedWeakH3.exists_third_derivatives
