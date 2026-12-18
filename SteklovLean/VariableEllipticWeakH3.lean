module

public import SteklovLean.VariableEllipticDifferentiatedWeakEquation
public import SteklovLean.PlaneWeakDivergenceH2

@[expose] public section

/-!
# The local weak H² to H³ gain for a variable elliptic equation

This composes weak differentiation of the equation with the noncircular local
H² closure.  Applied to a first derivative, it constructs the third weak
derivatives of the original scalar.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticWeakH3

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false

/-- One column of an existing global weak Hessian gains all local weak first
derivatives from the differentiated uniformly elliptic equation.  Thus the
original scalar gains the corresponding third weak derivatives locally. -/
theorem exists_third_derivatives
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {f ρ : ℝ × ℝ → ℝ}
    (G : Fin 2 → ℝ × ℝ → ℝ) (H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (R : ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ) (k : Fin 2)
    (_hf : MemLp f 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j i, MemLp (H j i) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume (G j) (H j i) (w i))
    (hρ : MemLp ρ 2 volume) (hR : MemLp R 2 volume)
    (hρweak : HasWeakLineDerivAt volume ρ R (w k))
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (horig : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x) =
        ∫ x, φ x * ρ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D) (hδa : 0 < δa)
    (hr : ∀ x ∈ K, η x ^ 2 ≤ 1)
    (ha : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ a i j (x + h • w q)) K)
    (hb : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ i j,
      ContinuousOn (quotient (a i j) (w q) h) K)
    (hell : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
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
    ∃ δ B₃ : ℝ, 0 < δ ∧ 0 ≤ B₃ ∧
      ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (J i q) 2 (volume.restrict V) ∧
        (∫ x in V, (J i q x) ^ 2) ≤ B₃ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (H i k) (J i q) (w q) V := by
  let Gk : Fin 2 → ℝ × ℝ → ℝ := fun j ↦ H j k
  let sourcek : ℝ × ℝ → ℝ := differentiatedSource w (w k) a G H R
  let Ak : Fin 2 → ℝ × ℝ → ℝ := flux a Gk
  have hGk (j : Fin 2) : MemLp (Gk j) 2 volume := hH j k
  have hwk (j : Fin 2) : HasWeakLineDerivAt volume (G k) (Gk j) (w j) :=
    mixedDerivative w G H hfirst hsecond k j
  have hsourcek : MemLp sourcek 2 volume :=
    differentiatedSource_memLp w (w k) a G H R hac has hG hH hR
  have hAk (i : Fin 2) : MemLp (Ak i) 2 volume :=
    flux_memLp a Gk hac has hGk i
  have hEq : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * Ak i x) =
        ∫ x, φ x * sourcek x := by
    intro φ hφ hφc _
    exact equation_contDiff_one w k a G H ρ R hac has hG hH hsecond hρ hR hρweak
      horig φ (hφ.of_le (by norm_num)) hφc
  exact PlaneWeakDivergenceH2.exists_second_derivatives
    η hη hK hηK hV hVK hone (hG k) hGk w hwk
    isOpen_univ (fun x _ ↦ Set.mem_univ x)
    (fun S _ _ ↦ hsourcek.restrict S) Ak a
    (fun S _ _ i ↦ (hAk i).restrict S) hEq
    κ C B D δa hκ hC hD0 hδa hr
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    ha hb hell haB hbB hdB δg hδg hinnerShift

end SteklovLean.VariableEllipticWeakH3

/-- info: 'SteklovLean.VariableEllipticWeakH3.exists_third_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakH3.exists_third_derivatives
