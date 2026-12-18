module

public import SteklovLean.CutoffSourceAbsorption

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.PlaneCutoffSourceEnergy
open PlaneDifferenceIntegration

/-- The full squared-cutoff derivative expression vanishes off the cutoff
support, even when the scalar readings have no pointwise regularity. -/
theorem off_support (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (v : ℝ × ℝ) (ξ s : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∉ tsupport η) :
    η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x = 0 := by
  rw [CutoffSourceAbsorption.derivative_square η (hη.differentiable (by norm_num))]
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The whole-plane squared derivative integral equals its compact integral.
Its integrability and bound come from compact-local L2, not an undefined
integral convention. -/
theorem whole_integral (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (v : ℝ × ℝ) (ξ s : ℝ × ℝ → ℝ)
    (hξ : MemLp ξ 2 (volume.restrict K)) (hs : MemLp s 2 (volume.restrict K))
    (D : ℝ) (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x v)^2 ≤ D) :
    let J := fun x ↦ η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x
    Integrable (fun x ↦ (J x)^2) volume ∧
    (∫ x, (J x)^2) = (∫ x in K, (J x)^2) ∧
    (∫ x, (J x)^2) ≤ 2*(∫ x in K, η x^2*ξ x^2)+8*D*(∫ x in K, s x^2) := by
  intro J
  have hz (x : ℝ × ℝ) (hx : x ∉ K) : (J x)^2 = 0 := by
    have hn : x ∉ tsupport η := fun h ↦ hx (hηK h)
    simp only [J, off_support η hη v ξ s hn, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨hi, hb⟩ := CutoffSourceAbsorption.derivative_integral_bound volume hK η hη v ξ s hξ hs D hr hD
  have he : (∫ x in K, (J x)^2) = ∫ x, (J x)^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  exact ⟨hi.integrable_of_forall_notMem_eq_zero hz, he.symm, he ▸ hb⟩

/-- For actual H1 approximation data, the whole-plane derivative square of
an inner energy test is controlled by a compact gradient difference energy
and the original first derivative. The latter bound is uniform in the step. -/
theorem difference_bound (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    {u : ℕ → ℝ × ℝ → ℝ} {f G : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (v : ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 volume).toReal) atTop (𝓝 0))
    (hDu : ∀ n, MemLp (fun x ↦ fderiv ℝ (u n) x v) 2 volume) (hG : MemLp G 2 volume)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x v-G x) 2 volume).toReal)
      atTop (𝓝 0)) (h D : ℝ) (hD0 : 0 ≤ D)
    (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x v)^2 ≤ D) :
    let J := fun x ↦ η x^2*quotient G v h x+
      fderiv ℝ (fun z ↦ η z^2) x v*quotient f v h x
    Integrable (fun x ↦ (J x)^2) volume ∧
    (∫ x, (J x)^2) ≤ 2*(∫ x in K, η x^2*(quotient G v h x)^2)+8*D*(∫ x, (G x)^2) := by
  intro J
  obtain ⟨hs, hb⟩ := PlaneWeakDifferenceBound.integral_sq hu v huL hf hv hDu hG hd h
  obtain ⟨hi, _, he⟩ := whole_integral η hη hK hηK v (quotient G v h) (quotient f v h)
    ((PlaneDifferenceIntegration.memLp hG v h).restrict K) (hs.restrict K) D hr hD
  have hlocal : (∫ x in K, (quotient f v h x)^2) ≤ ∫ x, (G x)^2 :=
    (setIntegral_le_integral hs.integrable_sq (Eventually.of_forall (fun x ↦ sq_nonneg _))).trans hb
  exact ⟨hi, he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlocal (by positivity)))⟩

/-- Compact-local loads acting on the actual nested energy test are bounded
by an arbitrarily small multiple of the principal directional energy plus
only first-derivative and load masses. One buffer works for every small step. -/
theorem local_source (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    {u : ℕ → ℝ × ℝ → ℝ} {f ρ : ℝ × ℝ → ℝ} {G : Fin 2 → ℝ × ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n)) (w : Fin 2 → ℝ × ℝ)
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 volume).toReal) atTop (𝓝 0))
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i)-G i x)
      2 volume).toReal) atTop (𝓝 0))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hKU : K ⊆ U)
    (hρ : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → MemLp ρ 2 (volume.restrict C))
    (hr : ∀ x ∈ K, η x^2 ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set (ℝ × ℝ), IsCompact C ∧ C ⊆ U ∧
      ∀ (k : Fin 2) (h ε : ℝ), ‖h • w k‖ < δ → 0 < ε →
        let W := fun x ↦ η x^2 * quotient f (w k) h x
        Integrable (fun x ↦ quotient W (w k) (-h) x * ρ x) volume ∧
        |∫ x, quotient W (w k) (-h) x * ρ x| ≤
          2*ε*(∫ x in K, η x^2*(quotient (G k) (w k) h x)^2) +
          8*ε*D*(∫ x, (G k x)^2) + (4*ε)⁻¹*(∫ x in C, (ρ x)^2) := by
  have hdcont (k : Fin 2) : Continuous (fun x ↦ (fderiv ℝ η x (w k))^2) :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((hdcont 0).add (hdcont 1)).continuousOn
  let D := max B 1
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDb (k : Fin 2) (x : ℝ × ℝ) (hx : x ∈ K) : (fderiv ℝ η x (w k))^2 ≤ D := by
    have hb := (hB x hx).trans (le_max_left B 1)
    rw [Real.norm_eq_abs] at hb
    have he := (le_abs_self ((fderiv ℝ η x (w 0))^2+(fderiv ℝ η x (w 1))^2)).trans hb
    fin_cases k
    · change (fderiv ℝ η x (w 0))^2 ≤ max B 1
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
    · change (fderiv ℝ η x (w 1))^2 ≤ max B 1
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans he
  let ψ := fun x ↦ η x^2
  have hψ : ContDiff ℝ ∞ ψ := hη.pow 2
  have hs : tsupport ψ ⊆ tsupport η := by
    have he : ψ = η*η := by funext x; simp [ψ, pow_two]
    rw [he]
    exact tsupport_mul_subset_left
  have hc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) (hs.trans hηK)
  obtain ⟨δ, hδ, C, hC, hCU, hb⟩ := PlaneDifferenceSourceBound.local_energy_test
    ψ hψ hc hu w huL hf hv hD hG hd hU (hs.trans (hηK.trans hKU)) hρ
  refine ⟨D, hDpos, δ, hδ, C, hC, hCU, ?_⟩
  intro k h ε hh hε W
  obtain ⟨hi, he⟩ := hb k h ε hh hε
  have hj := (difference_bound η hη hK hηK (fun n ↦ (hu n).of_le (by norm_num))
    (w k) huL hf hv (fun n ↦ hD n k) (hG k) (hd k) h D hDpos.le hr (hDb k)).2
  have hj' := mul_le_mul_of_nonneg_left hj hε.le
  refine ⟨hi, ?_⟩
  dsimp only [ψ] at he
  dsimp only at hj'
  change |∫ x, quotient (fun x ↦ η x^2*quotient f (w k) h x) (w k) (-h) x*ρ x| ≤ _
  nlinarith [he, hj']

end SteklovLean.PlaneCutoffSourceEnergy

/-- info: 'SteklovLean.PlaneCutoffSourceEnergy.off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffSourceEnergy.off_support

/-- info: 'SteklovLean.PlaneCutoffSourceEnergy.whole_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffSourceEnergy.whole_integral

/-- info: 'SteklovLean.PlaneCutoffSourceEnergy.difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffSourceEnergy.difference_bound

/-- info: 'SteklovLean.PlaneCutoffSourceEnergy.local_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneCutoffSourceEnergy.local_source
