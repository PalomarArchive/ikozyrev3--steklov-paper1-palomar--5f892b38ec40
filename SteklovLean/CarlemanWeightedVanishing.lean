module

public import SteklovLean.PlanarCarlemanLocalization
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! # Vanishing above the weight of the error

A family of positive weighted estimates forces vanishing in the open superlevel
set above the error weight. The argument cancels the common exponential and
uses arbitrarily large cubic parameters; no limit interchange is needed.
-/

noncomputable section
open Set MeasureTheory

namespace SteklovLean.CarlemanWeightedVanishing
open PlanarFluxReflection (Plane)

/-- A nonnegative mass with uniformly bounded cubic growth must be zero. -/
theorem mass_eq_zero {c X Y T : ℝ} (hc : 0 < c) (hX : 0 ≤ X)
    (h : ∀ τ : ℝ, T ≤ τ → 1 ≤ τ → c * τ ^ 3 * X ≤ Y) : X = 0 := by
  by_contra hn
  have hXp : 0 < X := lt_of_le_of_ne hX (Ne.symm hn)
  have hcX : 0 < c * X := mul_pos hc hXp
  obtain ⟨τ, hτ⟩ := exists_gt (max T (max 1 (Y / (c * X))))
  have hT : T ≤ τ := (le_max_left _ _).trans hτ.le
  have h1 : 1 ≤ τ := ((le_max_left _ _).trans (le_max_right _ _)).trans hτ.le
  have hdiv : Y / (c * X) < τ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hτ
  have hY := (div_lt_iff₀ hcX).mp hdiv
  have hpow : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg (τ - 1)]
  have hmul := mul_le_mul_of_nonneg_right hpow hcX.le
  have hbound := h τ hT h1
  nlinarith only [hY, hmul, hbound]

/-- Weight comparison, allowing arbitrary signs of the scalar being squared. -/
theorem weighted_sq_mono {a b τ : ℝ} (hab : a ≤ b) (hτ : 0 ≤ τ) (z : ℝ) :
    (Real.exp (τ * a) * z) ^ 2 ≤ (Real.exp (τ * b) * z) ^ 2 := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hτ)
  have hs : (Real.exp (τ * a)) ^ 2 ≤ (Real.exp (τ * b)) ^ 2 := by
    nlinarith [Real.exp_pos (τ * a), Real.exp_pos (τ * b)]
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

/-- A proved Carleman family annihilates the scalar on the open region where
its weight exceeds every nonzero error value. This analytic lemma takes the
family as input; the planar PDE endpoint constructs it separately. -/
theorem eq_zero_on_superlevel {f g φ : Plane → ℝ} {c T β : ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hφ : Continuous φ) (hc : 0 < c)
    (herr : ∀ x, g x ≠ 0 → φ x ≤ β)
    (hestimate : ∀ τ : ℝ, T ≤ τ →
      c * τ ^ 3 * (∫ x, (Real.exp (τ * φ x) * f x) ^ 2) ≤
        ∫ x, (Real.exp (τ * φ x) * g x) ^ 2) :
    EqOn f 0 {x | β < φ x} := by
  let S : Set Plane := {x | β < φ x}
  have hS : IsOpen S := isOpen_lt continuous_const hφ
  have hi {u : Plane → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
      Integrable (fun x ↦ u x ^ 2) := by
    have hcont : Continuous (fun x ↦ u x ^ 2) := hu.pow 2
    have hcomp : HasCompactSupport (fun x ↦ u x ^ 2) := by
      simpa only [pow_two] using (show HasCompactSupport (fun x ↦ u x * u x) from huc.mul_right)
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hif := hi hf hfc
  have hig := hi hg hgc
  have hiW (τ : ℝ) {u : Plane → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
      Integrable (fun x ↦ (Real.exp (τ * φ x) * u x) ^ 2) :=
    hi ((Real.continuous_exp.comp (continuous_const.mul hφ)).mul hu) huc.mul_left
  have hiS := hif.indicator hS.measurableSet
  have hmass : ∀ τ : ℝ, T ≤ τ → 1 ≤ τ →
      c * τ ^ 3 * (∫ x, S.indicator (fun y ↦ f y ^ 2) x) ≤ ∫ x, g x ^ 2 := by
    intro τ hT h1
    have hτ : 0 ≤ τ := by linarith
    let E : ℝ := (Real.exp (τ * β)) ^ 2
    have hE : 0 < E := sq_pos_of_pos (Real.exp_pos _)
    have hlowpoint (x : Plane) : E * S.indicator (fun y ↦ f y ^ 2) x ≤
        (Real.exp (τ * φ x) * f x) ^ 2 := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hb : β ≤ φ x := le_of_lt hx
        have hw := weighted_sq_mono hb hτ (f x)
        dsimp only [E]
        nlinarith only [hw]
      · rw [indicator_of_notMem hx, mul_zero]
        exact sq_nonneg _
    have huppoint (x : Plane) : (Real.exp (τ * φ x) * g x) ^ 2 ≤ E * g x ^ 2 := by
      by_cases hx : g x = 0
      · simp [hx]
      · have hw := weighted_sq_mono (herr x hx) hτ (g x)
        dsimp only [E]
        nlinarith only [hw]
    have hlo := integral_mono (hiS.const_mul E) (hiW τ hf hfc) hlowpoint
    have hup := integral_mono (hiW τ hg hgc) (hig.const_mul E) huppoint
    rw [integral_const_mul] at hlo hup
    have he := hestimate τ hT
    have hlow := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ c * τ ^ 3)
    have hall := hlow.trans (he.trans hup)
    apply (mul_le_mul_iff_right₀ hE).mp
    nlinarith only [hall]
  have hzero := mass_eq_zero hc
    (integral_nonneg fun x ↦ indicator_nonneg (fun y _ ↦ sq_nonneg (f y)) x) hmass
  rw [integral_indicator hS.measurableSet] at hzero
  have hae : (fun x ↦ f x ^ 2) =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hif.integrableOn).mp hzero
  have heq : EqOn (fun x ↦ f x ^ 2) 0 S :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae hS (hf.pow 2).continuousOn continuousOn_const
  intro x hx
  have hz := heq hx
  change f x ^ 2 = 0 at hz
  exact (sq_eq_zero_iff.mp hz)

end SteklovLean.CarlemanWeightedVanishing

/-- info: 'SteklovLean.CarlemanWeightedVanishing.eq_zero_on_superlevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CarlemanWeightedVanishing.eq_zero_on_superlevel
