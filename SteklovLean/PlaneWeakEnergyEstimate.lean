module

public import SteklovLean.PlaneMatrixEnergyBridge
public import SteklovLean.PlaneRawEnergyFlux

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace SteklovLean.PlaneWeakEnergyEstimate
open PlaneDifferenceIntegration

/-- A genuine local weak equation and its H1 approximation imply uniform
compact gradient-difference energy control. Coefficient hypotheses are
pointwise local bounds, not a target energy or second-derivative assumption. -/
theorem bound (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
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
    (A : Fin 2 → ℝ × ℝ → ℝ) (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hA : ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ U → ∀ i, MemLp (A i) 2 (volume.restrict C))
    (H : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i)*A i x) = ∫ x, φ x*ρ x)
    (κ C B D δa : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C) (hD0 : 0 ≤ D) (hδa : 0 < δa)
    (hr : ∀ x ∈ K, η x^2 ≤ 1)
    (hflux : ∀ x ∈ tsupport η, ∀ i, A i x = ∑ j : Fin 2, a i j x*G j x)
    (hshift : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ x ∈ tsupport η, ∀ i,
      A i (x+h•w k) = ∑ j : Fin 2, a i j (x+h•w k)*G j (x+h•w k))
    (ha : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ i j,
      ContinuousOn (fun x ↦ a i j (x+h•w k)) K)
    (hb : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ i j,
      ContinuousOn (quotient (a i j) (w k) h) K)
    (hell : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ x ∈ K, ∀ ξ : Fin 2 → ℝ,
      κ*(∑ i : Fin 2, (ξ i)^2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, ξ i*a i j (x+h•w k)*ξ j)
    (haB : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x+h•w k))^2) ≤ C)
    (hbB : ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δa → ∀ x ∈ K,
      (∑ i : Fin 2, ∑ j : Fin 2, (quotient (a i j) (w k) h x)^2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i))^2) ≤ D) :
    ∃ Ds : ℝ, 0 < Ds ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ S : Set (ℝ × ℝ), IsCompact S ∧ S ⊆ U ∧
      ∀ (k : Fin 2) (h : ℝ), ‖h•w k‖ < δ →
        IntegrableOn (fun x ↦ η x^2*∑ i : Fin 2, (quotient (G i) (w k) h x)^2) K volume ∧
        κ^2/2*(∫ x in K, η x^2*∑ i : Fin 2, (quotient (G i) (w k) h x)^2) ≤
          (2+κ)*B*(∫ x in K, ∑ i : Fin 2, (G i x)^2)+
            ((2*C+κ)*4*D+2*κ^2*Ds)*(∫ x, (G k x)^2)+4*(∫ x in S, (ρ x)^2) := by
  obtain ⟨Ds, hDs, δs, hδs, S, hS, hSU, hsource⟩ := PlaneCutoffSourceEnergy.local_source
    η hη hK hηK hu w huL hf hv hD hG hd hU hKU hρ hr
  let ψ := fun x ↦ η x^2
  have hψ : ContDiff ℝ ∞ ψ := hη.pow 2
  have hψs : tsupport ψ ⊆ tsupport η := by
    have he : ψ = η*η := by funext x; simp [ψ, pow_two]
    rw [he]
    exact tsupport_mul_subset_left
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans hηK)
  obtain ⟨δr, hδr, R, _, _, _, _, hraw⟩ := PlaneRawEnergyFlux.equation hU ψ hψ hψc
    (hψs.trans (hηK.trans hKU)) A ρ w hA hρ H hu huL hf hv hD hG hd
  refine ⟨Ds, hDs, min δa (min δs δr), lt_min hδa (lt_min hδs hδr), S, hS, hSU, ?_⟩
  intro k h hh
  have hha := lt_of_lt_of_le hh (min_le_left _ _)
  have hhs := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
  have hhr := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hi, _, heq⟩ := hraw (w k) h hhr
  let L := ∫ x, quotient (fun y ↦ η y^2*quotient f (w k) h y) (w k) (-h) x*ρ x
  have he := PlaneMatrixEnergyBridge.energy_bound η hη hK hηK a G A f w (w k) h
    hflux (hshift k h hha) hi L heq (ha k h hha) (hb k h hha) hG hf κ C B D hκ hC hr
    (fun x hx ↦ hell k h hha x hx (fun i ↦ quotient (G i) (w k) h x))
    (haB k h hha) (hbB k h hha) hdB
  obtain ⟨hiE, hkE⟩ := PlaneMatrixEnergyBridge.directional η hK hη.continuous.continuousOn
    (fun i ↦ quotient (G i) (w k) h) (fun i ↦ (PlaneDifferenceIntegration.memLp (hG i) (w k) h).restrict K) k
  have hs := (hsource k h (κ/8) hhs (by positivity)).2
  have hsE := mul_le_mul_of_nonneg_left hkE (show 0 ≤ 2*(κ/8) by positivity)
  obtain ⟨hsL, hsB⟩ := PlaneWeakDifferenceBound.integral_sq
    (fun n ↦ (hu n).of_le (by norm_num)) (w k) huL hf hv (fun n ↦ hD n k) (hG k) (hd k) h
  have hsK : (∫ x in K, (quotient f (w k) h x)^2) ≤ ∫ x, (G k x)^2 :=
    (setIntegral_le_integral hsL.integrable_sq (Eventually.of_forall (fun _ ↦ sq_nonneg _))).trans hsB
  have hsErr := mul_le_mul_of_nonneg_left hsK (show 0 ≤ (2*C+κ)*4*D by positivity)
  have hinv : (4*(κ/8))*(4*(κ/8))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hinvR := congrArg (fun t : ℝ ↦ t*(∫ x in S, (ρ x)^2)) hinv
  have hsMul := mul_le_mul_of_nonneg_left (hs.trans (add_le_add
    (add_le_add hsE le_rfl) le_rfl)) (show 0 ≤ 2*κ by positivity)
  refine ⟨hiE, ?_⟩
  change κ^2*_ ≤ 2*κ*|L|+_+_ at he
  change 2*κ*|L| ≤ _ at hsMul
  nlinarith [he, hsErr, hsMul, hinvR]

/-- On a smaller measurable region where the cutoff is one, the weighted
estimate controls the ordinary sum of squared readings. No boundary trace
or differentiability of those readings is required. -/
theorem interior (η : ℝ × ℝ → ℝ) {K V : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hη : ContinuousOn η K) (hV : MeasurableSet V) (hVK : V ⊆ K)
    (hone : ∀ x ∈ V, η x = 1) (ξ : Fin 2 → ℝ × ℝ → ℝ)
    (hξ : ∀ i, MemLp (ξ i) 2 (volume.restrict K)) :
    IntegrableOn (fun x ↦ ∑ i : Fin 2, (ξ i x)^2) V volume ∧
    (∫ x in V, ∑ i : Fin 2, (ξ i x)^2) ≤
      ∫ x in K, η x^2*∑ i : Fin 2, (ξ i x)^2 := by
  have hi : IntegrableOn (fun x ↦ ∑ i : Fin 2, (ξ i x)^2) K volume := by
    apply ((hξ 0).integrable_sq.add (hξ 1).integrable_sq).congr
    filter_upwards [] with x
    simp only [Fin.sum_univ_two, Pi.add_apply]
  have hp := (PlaneMatrixEnergyBridge.directional η hK hη ξ hξ 0).1
  have hm := setIntegral_mono_set hp
    (Eventually.of_forall (fun x ↦ show 0 ≤ η x^2*∑ i : Fin 2, (ξ i x)^2 by positivity))
    (Eventually.of_forall hVK)
  have he : (∫ x in V, η x^2*∑ i : Fin 2, (ξ i x)^2) =
      ∫ x in V, ∑ i : Fin 2, (ξ i x)^2 := by
    apply setIntegral_congr_fun hV
    intro x hx
    simp only [hone x hx, one_pow, one_mul]
  exact ⟨hi.mono_set hVK, he ▸ hm⟩

end SteklovLean.PlaneWeakEnergyEstimate

/-- info: 'SteklovLean.PlaneWeakEnergyEstimate.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakEnergyEstimate.bound

/-- info: 'SteklovLean.PlaneWeakEnergyEstimate.interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneWeakEnergyEstimate.interior
