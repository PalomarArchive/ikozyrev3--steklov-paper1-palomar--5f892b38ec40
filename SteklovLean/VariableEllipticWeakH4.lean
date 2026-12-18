module

public import SteklovLean.VariableEllipticWeakH3
public import SteklovLean.VariableEllipticSecondDifferentiatedSource

@[expose] public section

/-!
# The local weak H³ to H⁴ gain for a variable elliptic equation

The first differentiated equation may itself be fed into the established
`H² → H³` bootstrap.  This file records that second cycle explicitly.  Its
new unknown is one first derivative of the original scalar; the known third
weak jet is its Hessian, and the weak derivative of the once-differentiated
source is the only additional source input.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticWeakH4

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation
open VariableEllipticSecondDifferentiatedSource

set_option autoImplicit false

/-- A global weak jet through order three, together with a weak derivative of
the source in the once-differentiated equation, gains the corresponding
ordered fourth derivatives on the inner patch.  This is a literal second
application of the noncircular variable-coefficient `H² → H³` theorem. -/
theorem exists_fourth_derivatives
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {f source₁ source₂ : ℝ × ℝ → ℝ}
    (G : Fin 2 → ℝ × ℝ → ℝ)
    (H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ) (k l : Fin 2)
    (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j i, MemLp (H j i) 2 volume)
    (hJ : ∀ j i q, MemLp (J j i q) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume (G j) (H j i) (w i))
    (hthird : ∀ j i q,
      HasWeakLineDerivAt volume (H j i) (J j i q) (w q))
    (hsource₁ : MemLp source₁ 2 volume)
    (hsource₂ : MemLp source₂ 2 volume)
    (hsourceWeak : HasWeakLineDerivAt volume source₁ source₂ (w l))
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hequation₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x) = ∫ x, φ x * source₁ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D)
    (hδa : 0 < δa)
    (hr : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (ha : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ a i j (x + h • w q)) K)
    (hb : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (quotient (a i j) (w q) h) K)
    (hell : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j (x + h • w q) * ξ j)
    (haB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w q)) ^ 2) ≤ C)
    (hbB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (quotient (a i j) (w q) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
      ∀ x ∈ V, x + h • w q ∈ K) :
    ∃ δ B₄ : ℝ, 0 < δ ∧ 0 ≤ B₄ ∧
      ∃ Q : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (Q i q) 2 (volume.restrict V) ∧
        (∫ x in V, (Q i q x) ^ 2) ≤ B₄ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q i q) (w q) V := by
  let G₁ : Fin 2 → ℝ × ℝ → ℝ := fun j ↦ H j k
  let H₁ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun j i ↦ J j k i
  have hG₁ (j : Fin 2) : MemLp (G₁ j) 2 volume := hH j k
  have hH₁ (j i : Fin 2) : MemLp (H₁ j i) 2 volume := hJ j k i
  have hfirst₁ (j : Fin 2) :
      HasWeakLineDerivAt volume (G k) (G₁ j) (w j) :=
    mixedDerivative w G H hfirst hsecond k j
  have hsecond₁ (j i : Fin 2) :
      HasWeakLineDerivAt volume (G₁ j) (H₁ j i) (w i) := hthird j k i
  exact VariableEllipticWeakH3.exists_third_derivatives
    η hη hK hηK hV hVK hone G₁ H₁ source₂ w l
      (hG k) hG₁ hH₁ hfirst₁ hsecond₁ hsource₁ hsource₂ hsourceWeak
      a hac has hequation₁ κ C B D δa hκ hC hD0 hδa hr
      ha hb hell haB hbB hdB δg hδg hinnerShift

/-- The explicit second bootstrap cycle starting from the original equation.
The two differentiated sources and the once-differentiated equation are
constructed internally, so the conclusion does not hide a fourth derivative
among its assumptions. -/
theorem exists_fourth_derivatives_of_equation
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {f ρ R S : ℝ × ℝ → ℝ}
    (G : Fin 2 → ℝ × ℝ → ℝ)
    (H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ) (k l : Fin 2)
    (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j i, MemLp (H j i) 2 volume)
    (hJ : ∀ j i q, MemLp (J j i q) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume (G j) (H j i) (w i))
    (hthird : ∀ j i q,
      HasWeakLineDerivAt volume (H j i) (J j i q) (w q))
    (hρ : MemLp ρ 2 volume) (hR : MemLp R 2 volume)
    (hS : MemLp S 2 volume)
    (hρweak : HasWeakLineDerivAt volume ρ R (w k))
    (hRweak : HasWeakLineDerivAt volume R S (w l))
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (horig : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x) =
        ∫ x, φ x * ρ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D)
    (hδa : 0 < δa)
    (hr : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (ha : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ a i j (x + h • w q)) K)
    (hb : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (quotient (a i j) (w q) h) K)
    (hell : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      ∀ ξ : Fin 2 → ℝ,
      κ * (∑ i : Fin 2, (ξ i) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * a i j (x + h • w q) * ξ j)
    (haB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w q)) ^ 2) ≤ C)
    (hbB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (quotient (a i j) (w q) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
      ∀ x ∈ V, x + h • w q ∈ K) :
    ∃ δ B₄ : ℝ, 0 < δ ∧ 0 ≤ B₄ ∧
      ∃ Q : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (Q i q) 2 (volume.restrict V) ∧
        (∫ x in V, (Q i q x) ^ 2) ≤ B₄ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q i q) (w q) V := by
  let source₁ := differentiatedSource w (w k) a G H R
  let source₂ := secondDifferentiatedSource w k l a G H J S
  have hsource₁ : MemLp source₁ 2 volume :=
    differentiatedSource_memLp w (w k) a G H R hac has hG hH hR
  have hsource₂ : MemLp source₂ 2 volume :=
    secondDifferentiatedSource_memLp w k l a G H J S hac has hG hH hJ hS
  have hsourceWeak : HasWeakLineDerivAt volume source₁ source₂ (w l) :=
    VariableEllipticSecondDifferentiatedSource.hasWeakLineDerivAt
      w k l a G H J R S hac has hG hH hJ hsecond hthird hR hS hRweak
  have hequation₁ : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x) = ∫ x, φ x * source₁ x := by
    intro φ hφ hφc
    exact equation_contDiff_one w k a G H ρ R hac has hG hH hsecond
      hρ hR hρweak horig φ (hφ.of_le (by norm_num)) hφc
  exact exists_fourth_derivatives η hη hK hηK hV hVK hone G H J w k l
    hG hH hJ hfirst hsecond hthird hsource₁ hsource₂ hsourceWeak
      a hac has hequation₁ κ C B D δa hκ hC hD0 hδa hr
      ha hb hell haB hbB hdB δg hδg hinnerShift

end SteklovLean.VariableEllipticWeakH4

/-- info: 'SteklovLean.VariableEllipticWeakH4.exists_fourth_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakH4.exists_fourth_derivatives

/-- info: 'SteklovLean.VariableEllipticWeakH4.exists_fourth_derivatives_of_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakH4.exists_fourth_derivatives_of_equation
