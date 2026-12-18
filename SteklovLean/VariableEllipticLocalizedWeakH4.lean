module

public import SteklovLean.VariableEllipticCutoffSecondDerivative
public import SteklovLean.VariableEllipticWeakH4
public import SteklovLean.WeakThirdOrderCutoffPlateauEquation

@[expose] public section

/-!
# Local physical divergence equations imply the weak H⁴ gain

This module performs the second localized bootstrap cycle.  It constructs the
cutoff equation, both required derivatives of its source, and then invokes the
global variable-coefficient `H³ → H⁴` theorem.  The hypotheses contain only a
third weak jet of the unknown and two weak derivatives of the original load.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticLocalizedWeakH4

open WeakDeriv PlaneDifferenceIntegration VariableEllipticWeakDivergence
open VariableEllipticCutoffSource
open VariableEllipticCutoffSecondDerivative
open WeakThirdOrderCutoff WeakThirdOrderCutoffPlateauEquation

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A local physical equation whose load has the two required weak
derivatives gains the corresponding ordered fourth derivatives on the inner
patch.  Every localized source in the conclusion is constructed internally. -/
theorem exists_fourth_derivatives
    {U : Set (ℝ × ℝ)}
    (χ η : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    {f r Rk Rl Skl : ℝ × ℝ → ℝ}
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
    (hr : MemLp r 2 volume) (hRk : MemLp Rk 2 volume)
    (hRl : MemLp Rl 2 volume) (hSkl : MemLp Skl 2 volume)
    (hrweakK : HasWeakLineDerivAt volume r Rk (w k))
    (hrweakL : HasWeakLineDerivAt volume r Rl (w l))
    (hRkweakL : HasWeakLineDerivAt volume Rk Skl (w l))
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
    ∃ δ B₄ : ℝ, 0 < δ ∧ 0 ≤ B₄ ∧
      ∃ Q : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (Q i q) 2 (volume.restrict V) ∧
        (∫ x in V, (Q i q x) ^ 2) ≤ B₄ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q i q) (w q) V := by
  let ρ := source χ r a G w
  let R := derivative χ r Rk a G (fun j ↦ H j k) w k
  let S := secondDerivative χ r Rk Rl Skl a G
    (fun j ↦ H j k) (fun j ↦ H j l) (fun j ↦ J j k l) w k l
  let A := coefficient χ a
  have hρ : MemLp ρ 2 volume :=
    source_memLp χ r a G w hχ hχc hac has hr hG
  have hR : MemLp R 2 volume :=
    derivative_memLp χ r Rk a G (fun j ↦ H j k) w k
      hχ hχc hac has hr hRk hG (fun j ↦ hH j k)
  have hS : MemLp S 2 volume :=
    secondDerivative_memLp χ r Rk Rl Skl a G
      (fun j ↦ H j k) (fun j ↦ H j l) (fun j ↦ J j k l) w k l
      hχ hχc hac has hr hRk hRl hSkl hG
      (fun j ↦ hH j k) (fun j ↦ hH j l) (fun j ↦ hJ j k l)
  have hρweak : HasWeakLineDerivAt volume ρ R (w k) :=
    VariableEllipticCutoffSource.hasWeakLineDerivAt
      χ r Rk a G (fun j ↦ H j k) w k hχ hχc hac has hr hRk hG
        (fun j ↦ hH j k) hrweakK (fun j ↦ hsecond j k)
  have hRweak : HasWeakLineDerivAt volume R S (w l) :=
    derivative_hasWeakLineDerivAt χ r Rk Rl Skl a G
      (fun j ↦ H j k) (fun j ↦ H j l) (fun j ↦ J j k l) w k l
      hχ hχc hac has hr hRk hRl hSkl hG
      (fun j ↦ hH j k) (fun j ↦ hH j l) (fun j ↦ hJ j k l)
      hrweakL hRkweakL (fun j ↦ hsecond j l) (fun j ↦ hthird j k l)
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
  exact VariableEllipticWeakH4.exists_fourth_derivatives_of_equation
    η hη hK hηK hV hVK hone G H J w k l hG hH hJ
      hfirst hsecond hthird hρ hR hS hρweak hRweak A hAcompact hAsmooth hEq
      κ C B D δa hκ hC hD0 hδa hrη ha hb hell haB hbB hdB
      δg hδg hinnerShift

/-- The fully local form of the second bootstrap cycle.  A compact-local
third jet is globalized by `ψ`; the local physical equation is transferred on
the plateau of `ψ`, localized by `χ`, and the resulting fourth derivative is
identified again with the original third representative on `V`. -/
theorem exists_fourth_derivatives_of_local_third
    {Ujet Ueq : Set (ℝ × ℝ)}
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ Ujet)
    (hψeq : ∀ x ∈ Ueq, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (χ η : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ Ueq)
    (hη : ContDiff ℝ ∞ η)
    {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hone : ∀ x ∈ V, η x = 1)
    (hψV : ∀ x ∈ V, ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    {f r Rk Rl Skl : ℝ × ℝ → ℝ}
    (G : Fin 2 → ℝ × ℝ → ℝ)
    (H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (w : Fin 2 → ℝ × ℝ) (k l : Fin 2)
    (hf : MemLp f 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume)
    (hH : ∀ j i, MemLp (H j i) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt volume (G j) (H j i) (w i))
    (hthird : ∀ j i q,
      HasWeakLineDerivAtOnLocallyL2 volume (H j i) (J j i q) (w q) Ujet)
    (hr : MemLp r 2 volume) (hRk : MemLp Rk 2 volume)
    (hRl : MemLp Rl 2 volume) (hSkl : MemLp Skl 2 volume)
    (hrweakK : HasWeakLineDerivAt volume r Rk (w k))
    (hrweakL : HasWeakLineDerivAt volume r Rl (w l))
    (hRkweakL : HasWeakLineDerivAt volume Rk Skl (w l))
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (horig : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ueq →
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
    ∃ δ B₄ : ℝ, 0 < δ ∧ 0 ≤ B₄ ∧
      ∃ Q₄ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (Q₄ i q) 2 (volume.restrict V) ∧
        (∫ x in V, (Q₄ i q x) ^ 2) ≤ B₄ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q₄ i q) (w q) V := by
  let F := value ψ f
  let P : Fin 2 → ℝ × ℝ → ℝ := fun j ↦ first ψ f G w j
  let Q : Fin 2 → Fin 2 → ℝ × ℝ → ℝ :=
    fun j i ↦ second ψ f G H w j i
  let T : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ :=
    fun j i q ↦ third ψ f G H J w j i q
  obtain ⟨hF, hP, hQ, hT⟩ := WeakThirdOrderCutoff.exists_global_jet
    ψ hψ hψc hψU G H J w hf hG hH hfirst hsecond hthird
  have horigP : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ Ueq →
      Integrable (fun x ↦ ∑ i, flux a P i x * fderiv ℝ φ x (w i)) volume ∧
      Integrable (fun x ↦ r x * φ x) volume ∧
      (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i)) =
        ∫ x, r x * φ x := by
    simpa only [P] using
      WeakThirdOrderCutoffPlateauEquation.equation_on
        ψ f G w a r hψeq horig
  obtain ⟨δ, B₄, hδ, hB₄, Q₄, hQ₄⟩ :=
    exists_fourth_derivatives (U := Ueq) χ η hχ hχc hχU hη
      hK hηK hV hVK hone P Q T w k l
      (fun j ↦ (hP j).1) (fun j i ↦ (hQ j i).1)
      (fun j i q ↦ (hT j i q).1)
      (fun j ↦ (hP j).2) (fun j i ↦ (hQ j i).2)
      (fun j i q ↦ (hT j i q).2)
      hr hRk hRl hSkl hrweakK hrweakL hRkweakL a hac has horigP
      κ C B D δa hκ hC hD0 hδa hrη ha hb hell haB hbB hdB
      δg hδg hinnerShift
  refine ⟨δ, B₄, hδ, hB₄, Q₄, ?_⟩
  intro i q
  refine ⟨(hQ₄ i q).1, (hQ₄ i q).2.1, ?_⟩
  exact WeakThirdOrderCutoffPlateauEquation.third_derivative_on_plateau
    ψ f G H J (Q₄ i q) w i k l q hψV (hQ₄ i q).2.2

end SteklovLean.VariableEllipticLocalizedWeakH4

/-- info: 'SteklovLean.VariableEllipticLocalizedWeakH4.exists_fourth_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticLocalizedWeakH4.exists_fourth_derivatives

/-- info: 'SteklovLean.VariableEllipticLocalizedWeakH4.exists_fourth_derivatives_of_local_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticLocalizedWeakH4.exists_fourth_derivatives_of_local_third
