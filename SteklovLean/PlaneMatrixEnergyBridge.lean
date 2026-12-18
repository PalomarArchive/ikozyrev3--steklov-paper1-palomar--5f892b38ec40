module

public import SteklovLean.PlaneCutoffSourceEnergy
public import SteklovLean.PlaneFluxDifferenceExpansion
public import SteklovLean.CompactMatrixEnergyIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
namespace SteklovLean.PlaneMatrixEnergyBridge
open PlaneDifferenceIntegration

/-- Every directional weighted square is bounded by the full energy, with
both integrals justified by compact continuous multiplication of L2 readings. -/
theorem directional (η : ℝ × ℝ → ℝ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hη : ContinuousOn η K) (ξ : Fin 2 → ℝ × ℝ → ℝ)
    (hξ : ∀ i, MemLp (ξ i) 2 (volume.restrict K)) (k : Fin 2) :
    IntegrableOn (fun x ↦ η x^2*∑ i : Fin 2, (ξ i x)^2) K volume ∧
    (∫ x in K, η x^2*(ξ k x)^2) ≤ ∫ x in K, η x^2*∑ i : Fin 2, (ξ i x)^2 := by
  have hp (i : Fin 2) : IntegrableOn (fun x ↦ η x^2*(ξ i x)^2) K volume := by
    apply (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hξ i) hK hη).integrable_sq.congr
    filter_upwards [] with x
    ring
  have hsum : IntegrableOn (fun x ↦ η x^2*∑ i : Fin 2, (ξ i x)^2) K volume := by
    apply ((hp 0).add (hp 1)).congr
    filter_upwards [] with x
    simp only [Pi.add_apply, Fin.sum_univ_two]
    ring
  refine ⟨hsum, integral_mono_ae (hp k) hsum (Eventually.of_forall (fun x ↦ ?_))⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i x)) (Finset.mem_univ k)

/-- On a compact containing the cutoff support, the expanded matrix energy
has the same integral as the original raw flux pairing. Only the values of
the flux at both endpoints on the support are required; no global equality
of a localized gradient and the original gradient is imposed. -/
theorem flux_integral (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hηK : tsupport η ⊆ K)
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (G A : Fin 2 → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ) (v : ℝ × ℝ) (h : ℝ)
    (hflux : ∀ x ∈ tsupport η, ∀ i,
      A i x = ∑ j : Fin 2, a i j x*G j x)
    (hshift : ∀ x ∈ tsupport η, ∀ i,
      A i (x+h•v) = ∑ j : Fin 2, a i j (x+h•v)*G j (x+h•v))
    (hi : ∀ i, Integrable (fun x ↦
      (η x^2*quotient (G i) v h x+fderiv ℝ (fun z ↦ η z^2) x (w i)*quotient f v h x)*
        quotient (A i) v h x) volume) :
    let Q := fun x ↦ ∑ i : Fin 2,
      (η x^2*quotient (G i) v h x+2*η x*fderiv ℝ η x (w i)*quotient f v h x)*
      ((∑ j : Fin 2, a i j (x+h•v)*quotient (G j) v h x)+
        (∑ j : Fin 2, quotient (a i j) v h x*G j x))
    Integrable Q volume ∧ (∫ x in K, Q x) =
      ∑ i : Fin 2, ∫ x,
        (η x^2*quotient (G i) v h x+fderiv ℝ (fun z ↦ η z^2) x (w i)*quotient f v h x)*
          quotient (A i) v h x := by
  intro Q
  let P := fun i x ↦
    (η x^2*quotient (G i) v h x+fderiv ℝ (fun z ↦ η z^2) x (w i)*quotient f v h x)*
      quotient (A i) v h x
  have he : Q = fun x ↦ ∑ i : Fin 2, P i x := by
    funext x
    by_cases hx : x ∈ tsupport η
    · have hq (i : Fin 2) : quotient (A i) v h x =
          quotient (fun y ↦ ∑ j : Fin 2, a i j y*G j y) v h x := by
        simp only [quotient, hflux x hx i, hshift x hx i]
      simp only [Q, P, CutoffSourceAbsorption.derivative_square η (hη.differentiable (by norm_num)), hq,
        PlaneFluxDifferenceExpansion.flux, Finset.sum_add_distrib]
    · have hz := image_eq_zero_of_notMem_tsupport hx
      simp only [Q, P, CutoffSourceAbsorption.derivative_square η (hη.differentiable (by norm_num)), hz,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  have hQ : Integrable Q volume := by
    rw [he]
    exact integrable_finsetSum _ (fun i _ ↦ hi i)
  have hz (x : ℝ × ℝ) (hx : x ∉ K) : Q x = 0 := by
    have ht : x ∉ tsupport η := fun hh ↦ hx (hηK hh)
    simp [Q, image_eq_zero_of_notMem_tsupport ht]
  refine ⟨hQ, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, he,
    integral_finsetSum _ (fun i _ ↦ hi i)]

/-- The compact elliptic estimate is transferred to the raw source pairing
using the actual flux endpoint readings and the signed energy identity.
This is an energy estimate, not a premise asserting regularity of the limit. -/
theorem energy_bound (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (a : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (G A : Fin 2 → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (w : Fin 2 → ℝ × ℝ) (v : ℝ × ℝ) (h : ℝ)
    (hflux : ∀ x ∈ tsupport η, ∀ i, A i x = ∑ j : Fin 2, a i j x*G j x)
    (hshift : ∀ x ∈ tsupport η, ∀ i,
      A i (x+h•v) = ∑ j : Fin 2, a i j (x+h•v)*G j (x+h•v))
    (hi : ∀ i, Integrable (fun x ↦
      (η x^2*quotient (G i) v h x+fderiv ℝ (fun z ↦ η z^2) x (w i)*quotient f v h x)*
        quotient (A i) v h x) volume)
    (L : ℝ) (heq : (∑ i : Fin 2, ∫ x,
      (η x^2*quotient (G i) v h x+fderiv ℝ (fun z ↦ η z^2) x (w i)*quotient f v h x)*
        quotient (A i) v h x) = -L)
    (ha : ∀ i j, ContinuousOn (fun x ↦ a i j (x+h•v)) K)
    (hb : ∀ i j, ContinuousOn (quotient (a i j) v h) K)
    (hG : ∀ i, MemLp (G i) 2 volume) (hf : MemLp f 2 volume)
    (κ C B D : ℝ) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hr : ∀ x ∈ K, η x^2 ≤ 1)
    (hell : ∀ x ∈ K, κ*(∑ i : Fin 2, (quotient (G i) v h x)^2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2, quotient (G i) v h x*a i j (x+h•v)*quotient (G j) v h x)
    (haB : ∀ x ∈ K, (∑ i : Fin 2, ∑ j : Fin 2, (a i j (x+h•v))^2) ≤ C)
    (hbB : ∀ x ∈ K, (∑ i : Fin 2, ∑ j : Fin 2, (quotient (a i j) v h x)^2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (fderiv ℝ η x (w i))^2) ≤ D) :
    κ^2*(∫ x in K, η x^2*∑ i : Fin 2, (quotient (G i) v h x)^2) ≤
      2*κ*|L|+(2+κ)*B*(∫ x in K, ∑ i : Fin 2, (G i x)^2)+
        (2*C+κ)*4*D*(∫ x in K, (quotient f v h x)^2) := by
  have he := CompactMatrixEnergyIntegral.bound volume hK
    (fun i j x ↦ a i j (x+h•v)) (fun i j ↦ quotient (a i j) v h)
    η (fun i x ↦ fderiv ℝ η x (w i)) (fun i ↦ quotient (G i) v h) G (quotient f v h)
    ha hb hη.continuous.continuousOn
    (fun i ↦ ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn)
    (fun i ↦ (PlaneDifferenceIntegration.memLp (hG i) v h).restrict K)
    (fun i ↦ (hG i).restrict K) ((PlaneDifferenceIntegration.memLp hf v h).restrict K)
    κ C B D hκ hC hr hell haB hbB hdB
  have heflux := (flux_integral η hη hηK a G A f w v h hflux hshift hi).2
  rw [heflux, heq] at he
  have hab := mul_le_mul_of_nonneg_left (neg_le_abs L) (show 0 ≤ 2*κ by positivity)
  linarith

end SteklovLean.PlaneMatrixEnergyBridge

/-- info: 'SteklovLean.PlaneMatrixEnergyBridge.directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneMatrixEnergyBridge.directional

/-- info: 'SteklovLean.PlaneMatrixEnergyBridge.flux_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneMatrixEnergyBridge.flux_integral

/-- info: 'SteklovLean.PlaneMatrixEnergyBridge.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneMatrixEnergyBridge.energy_bound
