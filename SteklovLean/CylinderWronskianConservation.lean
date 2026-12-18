module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.FlatCylinderGreen2D

@[expose] public section

/-!
# Conservation of the angular Wronskian on a flat cylinder

This file proves the general, non-separated form of the conservation law used
by the conformal-end Green argument.  If two `C²` scalar fields solve
`Uₜₜ + Uθθ = 0` and `Vₜₜ + Vθθ = 0` and are periodic in the angular variable,
then

`∫ (V Uₜ - U Vₜ) dθ`

has the same value on every two cylinder cuts.  The proof is the ordinary
second Green identity on a rectangle: one-dimensional FTC in the longitudinal
direction, Fubini on the compact rectangle, and periodic integration by parts
in the angular direction.
-/

open MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace SteklovLean.CylinderWronskianConservation

open SteklovLean.FlatCylinderGreenIdentity
open SteklovLean.FlatCylinderGreen2D

/-- Local rectangle form of Wronskian conservation.  This is the form needed
for puncture charts, whose cylinder readings are smooth only for
`t > -log R`.  Every derivative and continuity hypothesis is required only
on the compact rectangle joining the two cuts. -/
theorem integral_wronskian_eq_of_local
    (U Ut Utt Uθ Uθθ V Vt Vtt Vθ Vθθ : ℝ → ℝ → ℝ)
    (T a b : ℝ)
    (hU_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ U s θ) (Ut t θ) t)
    (hUt_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ Ut s θ) (Utt t θ) t)
    (hV_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ V s θ) (Vt t θ) t)
    (hVt_t : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ Vt s θ) (Vtt t θ) t)
    (hU_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun φ ↦ U t φ) (Uθ t θ) θ)
    (hUθ_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun φ ↦ Uθ t φ) (Uθθ t θ) θ)
    (hV_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun φ ↦ V t φ) (Vθ t θ) θ)
    (hVθ_θ : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun φ ↦ Vθ t φ) (Vθθ t θ) θ)
    (hcU : ContinuousOn (fun x : ℝ × ℝ ↦ U x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcUt : ContinuousOn (fun x : ℝ × ℝ ↦ Ut x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcUtt : ContinuousOn (fun x : ℝ × ℝ ↦ Utt x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcUθθ : ContinuousOn (fun x : ℝ × ℝ ↦ Uθθ x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcV : ContinuousOn (fun x : ℝ × ℝ ↦ V x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcVt : ContinuousOn (fun x : ℝ × ℝ ↦ Vt x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcVtt : ContinuousOn (fun x : ℝ × ℝ ↦ Vtt x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hcVθθ : ContinuousOn (fun x : ℝ × ℝ ↦ Vθθ x.1 x.2)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T))
    (hUper : ∀ t ∈ Set.uIcc a b, U t 0 = U t T)
    (hUθper : ∀ t ∈ Set.uIcc a b, Uθ t 0 = Uθ t T)
    (hVper : ∀ t ∈ Set.uIcc a b, V t 0 = V t T)
    (hVθper : ∀ t ∈ Set.uIcc a b, Vθ t 0 = Vθ t T)
    (hUpde : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      Utt t θ + Uθθ t θ = 0)
    (hVpde : ∀ t ∈ Set.uIcc a b, ∀ θ ∈ Set.uIcc (0 : ℝ) T,
      Vtt t θ + Vθθ t θ = 0) :
    (∫ θ in (0 : ℝ)..T, (V b θ * Ut b θ - U b θ * Vt b θ)) =
      ∫ θ in (0 : ℝ)..T, (V a θ * Ut a θ - U a θ * Vt a θ) := by
  let K : Set (ℝ × ℝ) := Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T
  let F : ℝ → ℝ → ℝ := fun t θ ↦ V t θ * Utt t θ - U t θ * Vtt t θ
  let A : ℝ → ℝ → ℝ := fun t θ ↦ U t θ * Vθθ t θ - V t θ * Uθθ t θ
  have hcF : ContinuousOn (Function.uncurry F) K := by
    dsimp only [F, K, Function.uncurry_apply_pair]
    exact (hcV.mul hcUtt).sub (hcU.mul hcVtt)
  have hcA : ContinuousOn (Function.uncurry A) K := by
    dsimp only [A, K, Function.uncurry_apply_pair]
    exact (hcU.mul hcVθθ).sub (hcV.mul hcUθθ)
  have hFint : IntegrableOn (Function.uncurry F)
      (Set.uIoc a b ×ˢ Set.uIoc (0 : ℝ) T) := by
    have hclosed : IntegrableOn (Function.uncurry F) K :=
      hcF.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    exact hclosed.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hradial (θ : ℝ) (hθ : θ ∈ Set.uIcc (0 : ℝ) T) :
      (∫ t in a..b, F t θ) =
        (V b θ * Ut b θ - U b θ * Vt b θ) -
          (V a θ * Ut a θ - U a θ * Vt a θ) := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s ↦ V s θ * Ut s θ - U s θ * Vt s θ) (F t θ) t := by
      intro t ht
      have h := ((hV_t t ht θ hθ).mul (hUt_t t ht θ hθ)).sub
        ((hU_t t ht θ hθ).mul (hVt_t t ht θ hθ))
      exact h.congr_deriv (by dsimp only [F]; ring)
    have hcSlice : ContinuousOn (fun t ↦ F t θ) (Set.uIcc a b) := by
      apply hcF.comp (continuousOn_id.prodMk continuousOn_const)
      intro t ht
      exact ⟨ht, hθ⟩
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderiv hcSlice.intervalIntegrable
  have hang (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      (∫ θ in (0 : ℝ)..T, A t θ) = 0 := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun φ ↦ U t φ * Vθ t φ - V t φ * Uθ t φ) (A t θ) θ := by
      intro θ hθ
      have h := ((hU_θ t ht θ hθ).mul (hVθ_θ t ht θ hθ)).sub
        ((hV_θ t ht θ hθ).mul (hUθ_θ t ht θ hθ))
      exact h.congr_deriv (by dsimp only [A]; ring)
    have hcSlice : ContinuousOn (fun θ ↦ A t θ) (Set.uIcc (0 : ℝ) T) := by
      apply hcA.comp (continuousOn_const.prodMk continuousOn_id)
      intro θ hθ
      exact ⟨ht, hθ⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcSlice.intervalIntegrable]
    rw [hUper t ht, hUθper t ht, hVper t ht, hVθper t ht]
    ring
  have hFA (t : ℝ) (ht : t ∈ Set.uIcc a b) (θ : ℝ)
      (hθ : θ ∈ Set.uIcc (0 : ℝ) T) : F t θ = A t θ := by
    dsimp only [F, A]
    have hUeq : Utt t θ = -Uθθ t θ := by linarith [hUpde t ht θ hθ]
    have hVeq : Vtt t θ = -Vθθ t θ := by linarith [hVpde t ht θ hθ]
    rw [hUeq, hVeq]
    ring
  have hzero :
      (∫ θ in (0 : ℝ)..T,
        ((V b θ * Ut b θ - U b θ * Vt b θ) -
          (V a θ * Ut a θ - U a θ * Vt a θ))) = 0 := by
    calc
      _ = ∫ θ in (0 : ℝ)..T, ∫ t in a..b, F t θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact (hradial θ hθ).symm
      _ = ∫ t in a..b, ∫ θ in (0 : ℝ)..T, F t θ := by
        exact (intervalIntegral_intervalIntegral_swap hFint).symm
      _ = ∫ t in a..b, ∫ θ in (0 : ℝ)..T, A t θ := by
        apply intervalIntegral.integral_congr
        intro t ht
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hFA t ht θ hθ
      _ = 0 := by
        rw [intervalIntegral.integral_congr (fun t ht ↦ hang t ht)]
        simp
  have hb : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have ha : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hIb : IntervalIntegrable
      (fun θ ↦ V b θ * Ut b θ - U b θ * Vt b θ) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    exact ((hcV.comp (continuousOn_const.prodMk continuousOn_id)
      (fun θ hθ ↦ ⟨hb, hθ⟩)).mul
        (hcUt.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ ↦ ⟨hb, hθ⟩))).sub
      ((hcU.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ ↦ ⟨hb, hθ⟩)).mul
        (hcVt.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ ↦ ⟨hb, hθ⟩)))
  have hIa : IntervalIntegrable
      (fun θ ↦ V a θ * Ut a θ - U a θ * Vt a θ) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    exact ((hcV.comp (continuousOn_const.prodMk continuousOn_id)
      (fun θ hθ ↦ ⟨ha, hθ⟩)).mul
        (hcUt.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ ↦ ⟨ha, hθ⟩))).sub
      ((hcU.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ ↦ ⟨ha, hθ⟩)).mul
        (hcVt.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ ↦ ⟨ha, hθ⟩)))
  rw [intervalIntegral.integral_sub hIb hIa] at hzero
  linarith

/-- The angular Wronskian integral of two classical periodic solutions of the
flat cylinder equation is independent of the longitudinal cut.  Derivative
fields are named explicitly so the theorem can be applied both to ordinary
partial derivatives and to chart readings expressed with `fderiv`. -/
theorem integral_wronskian_eq
    (U Ut Utt Uθ Uθθ V Vt Vtt Vθ Vθθ : ℝ → ℝ → ℝ)
    (T a b : ℝ)
    (hU_t : ∀ t θ, HasDerivAt (fun s ↦ U s θ) (Ut t θ) t)
    (hUt_t : ∀ t θ, HasDerivAt (fun s ↦ Ut s θ) (Utt t θ) t)
    (hV_t : ∀ t θ, HasDerivAt (fun s ↦ V s θ) (Vt t θ) t)
    (hVt_t : ∀ t θ, HasDerivAt (fun s ↦ Vt s θ) (Vtt t θ) t)
    (hU_θ : ∀ t θ, HasDerivAt (fun φ ↦ U t φ) (Uθ t θ) θ)
    (hUθ_θ : ∀ t θ, HasDerivAt (fun φ ↦ Uθ t φ) (Uθθ t θ) θ)
    (hV_θ : ∀ t θ, HasDerivAt (fun φ ↦ V t φ) (Vθ t θ) θ)
    (hVθ_θ : ∀ t θ, HasDerivAt (fun φ ↦ Vθ t φ) (Vθθ t θ) θ)
    (hcU : Continuous (fun x : ℝ × ℝ ↦ U x.1 x.2))
    (hcUt : Continuous (fun x : ℝ × ℝ ↦ Ut x.1 x.2))
    (hcUtt : Continuous (fun x : ℝ × ℝ ↦ Utt x.1 x.2))
    (hcUθθ : Continuous (fun x : ℝ × ℝ ↦ Uθθ x.1 x.2))
    (hcV : Continuous (fun x : ℝ × ℝ ↦ V x.1 x.2))
    (hcVt : Continuous (fun x : ℝ × ℝ ↦ Vt x.1 x.2))
    (hcVtt : Continuous (fun x : ℝ × ℝ ↦ Vtt x.1 x.2))
    (hcVθθ : Continuous (fun x : ℝ × ℝ ↦ Vθθ x.1 x.2))
    (hUper : ∀ t, U t 0 = U t T)
    (hUθper : ∀ t, Uθ t 0 = Uθ t T)
    (hVper : ∀ t, V t 0 = V t T)
    (hVθper : ∀ t, Vθ t 0 = Vθ t T)
    (hUpde : ∀ t θ, Utt t θ + Uθθ t θ = 0)
    (hVpde : ∀ t θ, Vtt t θ + Vθθ t θ = 0) :
    (∫ θ in (0 : ℝ)..T, (V b θ * Ut b θ - U b θ * Vt b θ)) =
      ∫ θ in (0 : ℝ)..T, (V a θ * Ut a θ - U a θ * Vt a θ) := by
  let F : ℝ → ℝ → ℝ := fun t θ ↦ V t θ * Utt t θ - U t θ * Vtt t θ
  have hFcont : Continuous (Function.uncurry F) := by
    dsimp only [F, Function.uncurry_apply_pair]
    exact (hcV.mul hcUtt).sub (hcU.mul hcVtt)
  have hFintClosed : IntegrableOn (Function.uncurry F)
      (Set.uIcc a b ×ˢ Set.uIcc (0 : ℝ) T) :=
    hFcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have hFint : IntegrableOn (Function.uncurry F)
      (Set.uIoc a b ×ˢ Set.uIoc (0 : ℝ) T) :=
    hFintClosed.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hradial (θ : ℝ) :
      (∫ t in a..b, F t θ) =
        (V b θ * Ut b θ - U b θ * Vt b θ) -
          (V a θ * Ut a θ - U a θ * Vt a θ) := by
    simpa only [F] using
      flatCylinder_radialGreenSecond
        (fun t ↦ V t θ) (fun t ↦ Vt t θ) (fun t ↦ Vtt t θ)
        (fun t ↦ U t θ) (fun t ↦ Ut t θ) (fun t ↦ Utt t θ)
        (fun t ↦ hV_t t θ) (fun t ↦ hVt_t t θ)
        (fun t ↦ hU_t t θ) (fun t ↦ hUt_t t θ)
        (hcV.comp (continuous_id.prodMk continuous_const))
        (hcVtt.comp (continuous_id.prodMk continuous_const))
        (hcU.comp (continuous_id.prodMk continuous_const))
        (hcUtt.comp (continuous_id.prodMk continuous_const))
  have hang (t : ℝ) : (∫ θ in (0 : ℝ)..T, F t θ) = 0 := by
    have hpde : ∀ θ, F t θ = U t θ * Vθθ t θ - V t θ * Uθθ t θ := by
      intro θ
      dsimp only [F]
      have hUeq : Utt t θ = -Uθθ t θ := by linarith [hUpde t θ]
      have hVeq : Vtt t θ = -Vθθ t θ := by linarith [hVpde t θ]
      rw [hUeq, hVeq]
      ring
    rw [intervalIntegral.integral_congr (fun θ _ ↦ hpde θ)]
    exact flatCylinder_angularGreenSecond_periodic_eq_zero
      T (fun θ ↦ U t θ) (fun θ ↦ Uθ t θ) (fun θ ↦ Uθθ t θ)
        (fun θ ↦ V t θ) (fun θ ↦ Vθ t θ) (fun θ ↦ Vθθ t θ)
        (hU_θ t) (hUθ_θ t) (hV_θ t) (hVθ_θ t)
        (hcU.comp (continuous_const.prodMk continuous_id))
        (hcUθθ.comp (continuous_const.prodMk continuous_id))
        (hcV.comp (continuous_const.prodMk continuous_id))
        (hcVθθ.comp (continuous_const.prodMk continuous_id))
        (hUper t) (hUθper t) (hVper t) (hVθper t)
  have hzero :
      (∫ θ in (0 : ℝ)..T,
        ((V b θ * Ut b θ - U b θ * Vt b θ) -
          (V a θ * Ut a θ - U a θ * Vt a θ))) = 0 := by
    calc
      _ = ∫ θ in (0 : ℝ)..T, ∫ t in a..b, F t θ := by
        apply intervalIntegral.integral_congr
        intro θ _
        exact (hradial θ).symm
      _ = ∫ t in a..b, ∫ θ in (0 : ℝ)..T, F t θ := by
        exact (intervalIntegral_intervalIntegral_swap hFint).symm
      _ = 0 := by
        rw [intervalIntegral.integral_congr (fun t _ ↦ hang t)]
        simp
  have hIb : IntervalIntegrable
      (fun θ ↦ V b θ * Ut b θ - U b θ * Vt b θ) volume 0 T := by
    apply Continuous.intervalIntegrable
    exact ((hcV.comp (continuous_const.prodMk continuous_id)).mul
      (hcUt.comp (continuous_const.prodMk continuous_id))).sub
      ((hcU.comp (continuous_const.prodMk continuous_id)).mul
        (hcVt.comp (continuous_const.prodMk continuous_id)))
  have hIa : IntervalIntegrable
      (fun θ ↦ V a θ * Ut a θ - U a θ * Vt a θ) volume 0 T := by
    apply Continuous.intervalIntegrable
    exact ((hcV.comp (continuous_const.prodMk continuous_id)).mul
      (hcUt.comp (continuous_const.prodMk continuous_id))).sub
      ((hcU.comp (continuous_const.prodMk continuous_id)).mul
        (hcVt.comp (continuous_const.prodMk continuous_id)))
  rw [intervalIntegral.integral_sub hIb hIa] at hzero
  linarith

end SteklovLean.CylinderWronskianConservation

/-! Axiom audit. -/

/-- info: 'SteklovLean.CylinderWronskianConservation.integral_wronskian_eq_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWronskianConservation.integral_wronskian_eq_of_local

/-- info: 'SteklovLean.CylinderWronskianConservation.integral_wronskian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CylinderWronskianConservation.integral_wronskian_eq
