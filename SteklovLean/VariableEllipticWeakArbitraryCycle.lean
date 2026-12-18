module

public import SteklovLean.VariableEllipticSourceExpression
public import SteklovLean.VariableEllipticWeakH3
public import SteklovLean.VariableEllipticWeakJetState

@[expose] public section

/-!
# One arbitrary-order variable elliptic bootstrap cycle

This module combines the order-independent differentiated-source recursion
with the established local `H² → H³` estimate.  The derivative order is a
finite direction word rather than a hard-coded tensor rank.

At a word `directions`, the scalar has gradient components
`gradientJet j directions` and Hessian components
`gradientJet j (i :: directions)`.  The recursively generated equation source
uses only load and gradient atoms through this finite order.  After selecting
one direction `k`, the theorem below differentiates that source and applies
`VariableEllipticWeakH3.exists_third_derivatives`; its output is every next
derivative of `gradientJet i (k :: directions)` on the inner patch.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticWeakArbitraryCycle

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticSourceExpression
open WeakSmoothLinearExpression
open VariableEllipticWeakJetState

set_option autoImplicit false

/-- A single local regularity gain at an arbitrary finite derivative word.
All source differentiation is constructed from finite-order load and gradient
jets; the only separately supplied facts about the two recursive source
functions are their global `L²` bounds, needed by the existing whole-plane
localized estimate. -/
theorem exists_next_gradient_derivatives
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {value : ℝ × ℝ → ℝ}
    (loadJet : List (Fin 2) → ℝ × ℝ → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → ℝ × ℝ → ℝ)
    (directions : List (Fin 2)) (w : Fin 2 → ℝ × ℝ) (k : Fin 2)
    (hf : MemLp value 2 volume)
    (hG : ∀ j, MemLp (gradientJet j directions) 2 volume)
    (hH : ∀ j i, MemLp (gradientJet j (i :: directions)) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume value
      (gradientJet i directions) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume
      (gradientJet j directions) (gradientJet j (i :: directions)) (w i))
    (hloadWeak : ∀ atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (k :: atomDirections)) (w k) Set.univ)
    (hgradientWeak : ∀ j atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (k :: atomDirections)) (w k) Set.univ)
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hsource : MemLp
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions)) 2 volume)
    (hsourceNext : MemLp
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k) (equationSource w a directions))) 2 volume)
    (hequation : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ gradientJet j directions) i x) =
      ∫ x, φ x * SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions) x)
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
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j (x + h • w q) * ξ j)
    (haB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w q)) ^ 2) ≤ C)
    (hbB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (quotient (a i j) (w q) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
      ∀ x ∈ V, x + h • w q ∈ K) :
    ∃ δ Bnext : ℝ, 0 < δ ∧ 0 ≤ Bnext ∧
      ∃ nextJet : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (nextJet i q) 2 (volume.restrict V) ∧
        (∫ x in V, (nextJet i q x) ^ 2) ≤ Bnext ∧
        HasWeakLineDerivAtOnLocallyL2 volume
          (gradientJet i (k :: directions)) (nextJet i q) (w q) V := by
  let sourceCurrent : ℝ × ℝ → ℝ :=
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (equationSource w a directions)
  let sourceNext : ℝ × ℝ → ℝ :=
    SmoothLinearExpr.eval (atomValue loadJet gradientJet)
      (SmoothLinearExpr.directionalDerivative
        (SourceAtom.next k) (w k) (equationSource w a directions))
  have hsourceLocal : HasWeakLineDerivAtOnLocallyL2 volume
      sourceCurrent sourceNext (w k) Set.univ := by
    exact hasWeakLineDerivAtOnLocallyL2_equationSource_of_order
      w a has loadJet gradientJet directions k hloadWeak hgradientWeak
  have hsourceWeak : HasWeakLineDerivAt volume sourceCurrent sourceNext (w k) := by
    intro φ hφ hφc
    exact hsourceLocal.1 φ hφ hφc (fun x _ ↦ Set.mem_univ x)
  exact VariableEllipticWeakH3.exists_third_derivatives
    η hη hK hηK hV hVK hone
      (fun j ↦ gradientJet j directions)
      (fun j i ↦ gradientJet j (i :: directions))
      sourceNext w k hf hG hH hfirst hsecond hsource hsourceNext hsourceWeak
      a hac has hequation κ C B D δa hκ hC hD0 hδa hr
      ha hb hell haB hbB hdB δg hδg hinnerShift

/-- State-valued form of the arbitrary-order gain.  The two slice equalities
connect the recursive source jet to the current global H² state; the result is
the exact local column consumed by `relocalizeAdvance`. -/
theorem exists_localThirdColumn
    (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    (loadJet : List (Fin 2) → ℝ × ℝ → ℝ)
    (gradientJet : Fin 2 → List (Fin 2) → ℝ × ℝ → ℝ)
    (directions : List (Fin 2)) (w : Fin 2 → ℝ × ℝ) (k : Fin 2)
    (state : GlobalWeakH2State volume w)
    (hGstate : ∀ j, gradientJet j directions = state.gradient j)
    (hHstate : ∀ j i,
      gradientJet j (i :: directions) = state.hessian j i)
    (hloadWeak : ∀ atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (loadJet atomDirections) (loadJet (k :: atomDirections)) (w k) Set.univ)
    (hgradientWeak : ∀ j atomDirections,
      atomDirections.length ≤ directions.length →
      HasWeakLineDerivAtOnLocallyL2 volume
        (gradientJet j atomDirections)
        (gradientJet j (k :: atomDirections)) (w k) Set.univ)
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hsource : MemLp
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions)) 2 volume)
    (hsourceNext : MemLp
      (SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (SmoothLinearExpr.directionalDerivative
          (SourceAtom.next k) (w k) (equationSource w a directions))) 2 volume)
    (hequation : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ gradientJet j directions) i x) =
      ∫ x, φ x * SmoothLinearExpr.eval (atomValue loadJet gradientJet)
        (equationSource w a directions) x)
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
        ∑ i : Fin 2, ∑ j : Fin 2,
          ξ i * a i j (x + h • w q) * ξ j)
    (haB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x + h • w q)) ^ 2) ≤ C)
    (hbB : ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2,
        (quotient (a i j) (w q) h x) ^ 2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i)) ^ 2) ≤ D)
    (δg : ℝ) (hδg : 0 < δg)
    (hinnerShift : ∀ (q : Fin 2) (h : ℝ), 0 < h → ‖h • w q‖ < δg →
      ∀ x ∈ V, x + h • w q ∈ K) :
    ∃ δ Bnext : ℝ, 0 < δ ∧ 0 ≤ Bnext ∧
      ∃ data : GlobalWeakH2State.LocalThirdColumn volume w state k V,
        ∀ i q, MemLp (data.third i q) 2 (volume.restrict V) ∧
          (∫ x in V, (data.third i q x) ^ 2) ≤ Bnext := by
  have hG : ∀ j, MemLp (gradientJet j directions) 2 volume := by
    intro j
    rw [hGstate j]
    exact state.gradient_memLp j
  have hH : ∀ j i, MemLp (gradientJet j (i :: directions)) 2 volume := by
    intro j i
    rw [hHstate j i]
    exact state.hessian_memLp j i
  have hfirst : ∀ i, HasWeakLineDerivAt volume state.value
      (gradientJet i directions) (w i) := by
    intro i
    rw [hGstate i]
    exact state.first i
  have hsecond : ∀ j i, HasWeakLineDerivAt volume
      (gradientJet j directions) (gradientJet j (i :: directions)) (w i) := by
    intro j i
    rw [hGstate j, hHstate j i]
    exact state.second j i
  obtain ⟨δ, Bnext, hδ, hBnext, nextJet, hnext⟩ :=
    exists_next_gradient_derivatives η hη hK hηK hV hVK hone
      loadJet gradientJet directions w k state.value_memLp hG hH hfirst hsecond
      hloadWeak hgradientWeak a hac has hsource hsourceNext hequation
      κ C B D δa hκ hC hD0 hδa hr ha hb hell haB hbB hdB
      δg hδg hinnerShift
  let data : GlobalWeakH2State.LocalThirdColumn volume w state k V :=
    { third := nextJet
      weak := fun j i ↦ (hnext j i).2.2.congr_on
        (fun x _hx ↦ congrFun (hHstate j k) x) (fun _x _hx ↦ rfl) }
  exact ⟨δ, Bnext, hδ, hBnext, data, fun i q ↦
    ⟨(hnext i q).1, (hnext i q).2.1⟩⟩

end SteklovLean.VariableEllipticWeakArbitraryCycle

/-- info: 'SteklovLean.VariableEllipticWeakArbitraryCycle.exists_next_gradient_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakArbitraryCycle.exists_next_gradient_derivatives

/-- info: 'SteklovLean.VariableEllipticWeakArbitraryCycle.exists_localThirdColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticWeakArbitraryCycle.exists_localThirdColumn
