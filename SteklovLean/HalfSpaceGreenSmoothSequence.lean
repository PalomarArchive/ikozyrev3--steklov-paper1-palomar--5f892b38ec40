module

public import SteklovLean.OddSmoothApproximation
public import SteklovLean.HalfSpaceW22LpExtensionOperator

@[expose] public section

/-!
# Smooth sequences for compact half-plane Green data with arbitrary trace

The existing three-scale extension and whole-plane Meyers--Serrin theorem
supply a single smooth compact sequence for all seven weak jet slots.
No vanishing boundary trace is assumed. This file only assembles these
existing constructions; it does not introduce a new density hypothesis.
-/

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal

namespace SteklovLean.HalfSpaceGreenSmoothSequence

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceW22LpExtensionOperator OddSmoothApproximation

private theorem normalRescale_quasiMeasurePreserving {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (normalRescale r) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional (normalRescale r)).measurable, ?_⟩
  rw [map_normalRescale_volume hr]
  exact Measure.smul_absolutelyContinuous

/-- The three-scale extension preserves a common essential compact support,
without requiring the original representatives to be ambient `L²`. -/
theorem reflectedJetExtension_zero_ae_outside (order : ℕ) {S : Set CoordinatePlane} (f : CoordinatePlane → ℝ)
    (hz : ∀ᵐ x ∂volume, x ∉ S → f x = 0) :
    ∀ᵐ x ∂volume, x ∉ reflectedSupport S →
      reflectedJetExtension order f x = 0 := by
  have h1 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 1) (by norm_num)) hz
  have h2 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 2) (by norm_num)) hz
  have h3 := Measure.QuasiMeasurePreserving.ae (normalRescale_quasiMeasurePreserving (r := 3) (by norm_num)) hz
  filter_upwards [hz, h1, h2, h3]
    with x hx hx1 hx2 hx3 hnot
  have hnot0 : x ∉ S := fun hs ↦ hnot (Or.inl (Or.inl (Or.inl hs)))
  have hnot1 : normalRescale 1 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inl; apply Or.inl; apply Or.inr
    refine ⟨normalRescale 1 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm_apply_apply x
  have hnot2 : normalRescale 2 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inl; apply Or.inr
    refine ⟨normalRescale 2 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 2 (by norm_num)).symm_apply_apply x
  have hnot3 : normalRescale 3 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inr
    refine ⟨normalRescale 3 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 3 (by norm_num)).symm_apply_apply x
  have hz0 := hx hnot0
  have hz1 := hx1 hnot1
  have hz2 := hx2 hnot2
  have hz3 := hx3 hnot3
  by_cases hxu : 0 ≤ x 0
  · simp [reflectedJetExtension, hxu, hz0]
  · simp [reflectedJetExtension, reflectedLowerJet, hxu, hz1, hz2, hz3]

/-- A genuine compact upper-half Green jet, with arbitrary boundary values,
admits one smooth compact sequence converging in all seven interior slots. -/
theorem exists_smooth_sequence
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f g h) {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i j, h i j x = 0) :
    ∃ v : ℕ → CoordinatePlane → ℝ,
      (∀ n, ContDiff ℝ ∞ (v n)) ∧ (∀ n, HasCompactSupport (v n)) ∧
      Tendsto (fun n ↦ (eLpNorm (v n - f) 2
        (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ (eLpNorm
        ((fun x ↦ fderiv ℝ (v n) x (coordinateAxis i)) - g i) 2
          (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n ↦ (eLpNorm
        ((fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (v n) y (coordinateAxis i))
          x (coordinateAxis j)) - h i j) 2
            (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  classical
  let W := G.toWholePlaneWeakW22
  have hz₀ := reflectedJetExtension_zero_ae_outside 0 f
    (hz.mono fun x hx hnot ↦ (hx hnot).1)
  have hz₁ (i : Fin 2) := reflectedJetExtension_zero_ae_outside
    (normalMultiplicity₁ i) (g i) (hz.mono fun x hx hnot ↦ (hx hnot).2.1 i)
  have hz₂ (i j : Fin 2) := reflectedJetExtension_zero_ae_outside
    (normalMultiplicity₂ i j) (h i j)
      (hz.mono fun x hx hnot ↦ (hx hnot).2.2 i j)
  have hs : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ reflectedSupport K →
      W.value x = 0 ∧ (∀ i, W.first i x = 0) ∧ ∀ i j, W.second i j x = 0 := by
    filter_upwards [hz₀, ae_all_iff.mpr hz₁,
      ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hz₂ i))] with x h₀ h₁ h₂ hnot
    exact ⟨h₀ hnot, fun i ↦ h₁ i hnot, fun i j ↦ h₂ i j hnot⟩
  have hrate (n : ℕ) : 0 < (1 / (n + 1 : ℝ)) := by positivity
  choose v hv hc hv₀ hv₁ hv₂ using fun n ↦
    exists_smooth_compact_sevenSlot_approx W (reflectedSupport_compact hK) hs (hrate n)
  have hconv {s : ℕ → CoordinatePlane → ℝ} {q qe : CoordinatePlane → ℝ}
      (heq : ∀ x ∈ upperHalfPlane, qe x = q x)
      (ha : ∀ n, eLpNorm (s n - qe) 2 volume < ENNReal.ofReal (1 / (n + 1 : ℝ))) :
      Tendsto (fun n ↦ (eLpNorm (s n - q) 2
        (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    · intro n
      have he : eLpNorm (s n - q) 2 (volume.restrict upperHalfPlane) =
          eLpNorm (s n - qe) 2 (volume.restrict upperHalfPlane) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        simp only [Pi.sub_apply, heq x hx]
      have hle : eLpNorm (s n - q) 2 (volume.restrict upperHalfPlane) ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
        rw [he]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (ha n).le
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      simpa only [ENNReal.toReal_ofReal (hrate n).le] using hr
    · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨v, hv, hc, ?_, ?_, ?_⟩
  · exact hconv (fun x hx ↦ extendValueJet_eq_on_upper f hx) hv₀
  · intro i
    exact hconv (fun x hx ↦ extendFirstJet_eq_on_upper g i hx) (fun n ↦ hv₁ n i)
  · intro i j
    exact hconv (fun x hx ↦ extendSecondJet_eq_on_upper h i j hx) (fun n ↦ hv₂ n i j)

end SteklovLean.HalfSpaceGreenSmoothSequence

/-- info: 'SteklovLean.HalfSpaceGreenSmoothSequence.reflectedJetExtension_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenSmoothSequence.reflectedJetExtension_zero_ae_outside

/-- info: 'SteklovLean.HalfSpaceGreenSmoothSequence.exists_smooth_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenSmoothSequence.exists_smooth_sequence

