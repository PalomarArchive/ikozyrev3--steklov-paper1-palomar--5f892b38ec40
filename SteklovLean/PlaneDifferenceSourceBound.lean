module

public import SteklovLean.PlaneWeakDifferenceBound
public import SteklovLean.PlaneCutoffApproximation
public import SteklovLean.PlaneDifferenceCommonSupport

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.PlaneDifferenceSourceBound
open PlaneDifferenceIntegration

/-- Young's inequality for a genuine L2 pairing, with an arbitrary positive
energy weight and explicit reciprocal load constant. -/
theorem pairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f ρ : X → ℝ} (hf : MemLp f 2 μ) (hρ : MemLp ρ 2 μ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x ↦ f x * ρ x) μ ∧
    |∫ x, f x * ρ x ∂μ| ≤ ε*(∫ x, (f x)^2 ∂μ) + (4*ε)⁻¹*(∫ x, (ρ x)^2 ∂μ) := by
  have hp (a b : ℝ) : |a*b| ≤ ε*a^2 + (4*ε)⁻¹*b^2 := by
    have hi : (4*ε)*(4*ε)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have he := congrArg (fun t : ℝ ↦ t*b^2) hi
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (2*ε*a-b), sq_nonneg (2*ε*a+b)]
  have hleft := (hf.integrable_mul hρ).norm
  have h1 : Integrable (fun x ↦ ε*(f x)^2) μ := hf.integrable_sq.const_mul ε
  have h2 : Integrable (fun x ↦ (4*ε)⁻¹*(ρ x)^2) μ := hρ.integrable_sq.const_mul _
  have hright : Integrable (fun x ↦ ε*(f x)^2+(4*ε)⁻¹*(ρ x)^2) μ := h1.add h2
  have hh := integral_mono_ae hleft hright (Filter.Eventually.of_forall (fun x ↦ by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using hp (f x) (ρ x)))
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x * ρ x)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hh
  exact ⟨hf.integrable_mul hρ, by simpa only [Real.norm_eq_abs] using hn.trans hh⟩

/-- A source pairs with a difference test at arbitrarily small energy cost,
using only the true first-order approximation limit and L2 of the source. -/
theorem difference {u : ℕ → ℝ × ℝ → ℝ} {f G ρ : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (v : ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n, MemLp (fun x ↦ fderiv ℝ (u n) x v) 2 volume) (hG : MemLp G 2 volume)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x v-G x) 2 volume).toReal)
      atTop (𝓝 0)) (hρ : MemLp ρ 2 volume) (h ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x ↦ quotient f v h x * ρ x) volume ∧
    |∫ x, quotient f v h x * ρ x| ≤ ε*(∫ x, (G x)^2) + (4*ε)⁻¹*(∫ x, (ρ x)^2) := by
  obtain ⟨hq, hb⟩ := PlaneWeakDifferenceBound.integral_sq hu v huL hf hv hD hG hd h
  obtain ⟨hi, he⟩ := pairing volume hq hρ ε hε
  exact ⟨hi, he.trans (add_le_add (mul_le_mul_of_nonneg_left hb hε.le) le_rfl)⟩

/-- Apply source control to the actual nested difference energy test. The
first limit is the full Leibniz expression of the inner cutoff difference;
no derivative of the source or second derivative of the limit is assumed. -/
theorem energy_test (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {u : ℕ → ℝ × ℝ → ℝ} {f ρ : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (w : Fin 2 → ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i)-G i x)
      2 volume).toReal) atTop (𝓝 0))
    (hρ : MemLp ρ 2 volume) (k : Fin 2) (h ε : ℝ) (hε : 0 < ε) :
    let W := fun x ↦ ψ x * quotient f (w k) h x
    let J := fun x ↦ ψ x * quotient (G k) (w k) h x +
      fderiv ℝ ψ x (w k) * quotient f (w k) h x
    Integrable (fun x ↦ quotient W (w k) (-h) x * ρ x) volume ∧
    |∫ x, quotient W (w k) (-h) x * ρ x| ≤
      ε*(∫ x, (J x)^2) + (4*ε)⁻¹*(∫ x, (ρ x)^2) := by
  intro W J
  obtain ⟨hV, hW, hVL, ht, hJ⟩ :=
    PlaneCutoffApproximation.difference ψ hψ hc hu w huL hf hv hD hG hd (w k) h
  exact difference (fun n ↦ (hV n).1.of_le (by norm_num)) (w k) hVL hW ht
    (hJ k).2.1 (hJ k).1 (hJ k).2.2 hρ (-h) ε hε

/-- Compact-local source data suffice for all small nested difference tests;
one buffer is constructed and the load cutoff is removed exactly. -/
theorem local_energy_test (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {u : ℕ → ℝ × ℝ → ℝ} {f ρ : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (w : Fin 2 → ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i)-G i x)
      2 volume).toReal) atTop (𝓝 0))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hψU : tsupport ψ ⊆ U)
    (hρ : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → MemLp ρ 2 (volume.restrict C)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set (ℝ × ℝ), IsCompact C ∧ C ⊆ U ∧
      ∀ (k : Fin 2) (h ε : ℝ), ‖h • w k‖ < δ → 0 < ε →
        let W := fun x ↦ ψ x * quotient f (w k) h x
        let J := fun x ↦ ψ x * quotient (G k) (w k) h x +
          fderiv ℝ ψ x (w k) * quotient f (w k) h x
        Integrable (fun x ↦ quotient W (w k) (-h) x * ρ x) volume ∧
        |∫ x, quotient W (w k) (-h) x * ρ x| ≤
          ε*(∫ x, (J x)^2) + (4*ε)⁻¹*(∫ x in C, (ρ x)^2) := by
  obtain ⟨δ, hδ, C, hC, hCU, hb⟩ := PlaneDifferenceCommonSupport.buffer hc hU hψU
  have hρL : MemLp (C.indicator ρ) 2 volume :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).mpr (hρ C hC hCU)
  refine ⟨δ, hδ, C, hC, hCU, ?_⟩
  intro k h ε hh hε W J
  obtain ⟨hi, he⟩ := energy_test ψ hψ hc hu w huL hf hv hD hG hd hρL k h ε hε
  have hsW : tsupport W ⊆ tsupport ψ := tsupport_mul_subset_left
  have hh' : ‖(-h) • w k‖ < δ := by simpa only [neg_smul, norm_neg] using hh
  have hsub := hb W hsW (w k) (-h) hh'
  have hpair : (fun x ↦ quotient W (w k) (-h) x * C.indicator ρ x) =
      (fun x ↦ quotient W (w k) (-h) x * ρ x) := by
    funext x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
    · have hz : quotient W (w k) (-h) x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (hsub ht))
      simp [hz]
  have hsq : (fun x ↦ (C.indicator ρ x)^2) = C.indicator (fun x ↦ (ρ x)^2) := by
    funext x
    by_cases hx : x ∈ C <;> simp [hx]
  change Integrable (fun x ↦ quotient W (w k) (-h) x * C.indicator ρ x) volume at hi
  change |∫ x, quotient W (w k) (-h) x * C.indicator ρ x| ≤
    ε*(∫ x, (J x)^2)+(4*ε)⁻¹*(∫ x, (C.indicator ρ x)^2) at he
  rw [hpair] at hi he
  rw [hsq, integral_indicator hC.measurableSet] at he
  exact ⟨hi, he⟩

end SteklovLean.PlaneDifferenceSourceBound

/-- info: 'SteklovLean.PlaneDifferenceSourceBound.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSourceBound.pairing

/-- info: 'SteklovLean.PlaneDifferenceSourceBound.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSourceBound.difference

/-- info: 'SteklovLean.PlaneDifferenceSourceBound.energy_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSourceBound.energy_test

/-- info: 'SteklovLean.PlaneDifferenceSourceBound.local_energy_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceSourceBound.local_energy_test
