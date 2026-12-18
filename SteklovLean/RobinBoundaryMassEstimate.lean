module

public import SteklovLean.BoundaryLineDifference
public import SteklovLean.PlaneDifferenceSourceBound

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace SteklovLean.RobinBoundaryMassEstimate
open BoundaryLineDifference

private theorem scalar_lower {κ L b e : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hb : κ ≤ b) (he : |e| ≤ L) (u v : ℝ) :
    κ / 2 * v^2 ≤ (b * v + e * u) * v + (L^2 / (2 * κ)) * u^2 := by
  have he2 : e^2 ≤ L^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg e) hL).mpr he
  have hb2 : 0 ≤ 2 * κ * ((b - κ) * v^2) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))
  have he2u := mul_le_mul_of_nonneg_right he2 (sq_nonneg u)
  have hscaled : κ^2 * v^2 ≤ 2 * κ * ((b * v + e * u) * v) + L^2 * u^2 := by
    nlinarith [sq_nonneg (κ * v + e * u)]
  have hden : (2 * κ) * (L^2 / (2 * κ)) = L^2 :=
    mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * κ))
  have hdenu := congrArg (fun r : ℝ ↦ r * u^2) hden
  have hh : 2 * κ * (κ / 2 * v^2) ≤
      2 * κ * ((b * v + e * u) * v + (L^2 / (2 * κ)) * u^2) := by
    nlinarith only [hscaled, hdenu]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * κ)).mp hh

/-- The positive Robin mass controls a cutoff tangential difference of an
arbitrary L2 trace. The coefficient is only read at the two relevant points;
the commutator costs lower-order L2 energy, uniformly in the step. -/
theorem lower_bound (m u b η : ℝ → ℝ)
    (hm : MemLp m 2 volume) (hu : MemLp u 2 volume) (hη : MemLp η ⊤ volume)
    (κ L a : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hread : ∀ t, η t ≠ 0 → m t = b t * u t ∧ m (t + a) = b (t + a) * u (t + a))
    (hpos : ∀ t, η t ≠ 0 → κ ≤ b (t + a))
    (hcomm : ∀ t, η t ≠ 0 → |difference b a t| ≤ L) :
    let W := fun t ↦ (η t)^2 * difference u a t
    Integrable (fun t ↦ m t * difference W (-a) t) volume ∧
    κ / 2 * (∫ t, (η t * difference u a t)^2) ≤
      -(∫ t, m t * difference W (-a) t) +
        (L^2 / (2 * κ)) * (∫ t, (η t * u t)^2) := by
  intro W
  have hv : MemLp (fun t ↦ η t * difference u a t) 2 volume := hη.fun_mul (memLp hu a)
  have huη : MemLp (fun t ↦ η t * u t) 2 volume := hη.fun_mul hu
  have hW : MemLp W 2 volume := by
    have hw0 : MemLp (fun t ↦ η t * (η t * difference u a t)) 2 volume := hη.fun_mul hv
    convert hw0 using 1
    funext t
    dsimp only [W]
    ring
  have hp := integration_by_parts hm hW a
  have hpoint (t : ℝ) : κ / 2 * (η t * difference u a t)^2 ≤
      difference m a t * W t + (L^2 / (2 * κ)) * (η t * u t)^2 := by
    by_cases ht : η t = 0
    · simp only [ht, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, W, add_zero, le_refl]
    · have hdiff : difference m a t = b (t + a) * difference u a t + difference b a t * u t := by
        rw [difference, (hread t ht).1, (hread t ht).2]
        exact product_rule b u a t
      have h := scalar_lower hκ hL (hpos t ht) (hcomm t ht)
        (η t * u t) (η t * difference u a t)
      rw [hdiff]
      convert h using 1
      dsimp only [W]
      ring
  have hi := integral_mono (hv.integrable_sq.const_mul (κ / 2))
    (hp.1.add (huη.integrable_sq.const_mul (L^2 / (2 * κ)))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hp.1 (huη.integrable_sq.const_mul _),
    integral_const_mul, hp.2.2] at hi
  exact ⟨hp.2.1, hi⟩

/-- In a Robin difference balance the load absorbs only half the positive
boundary control. The unknown trace still needs only L2 regularity. The
remaining load difference can later be bounded by the H1 load norm. -/
theorem energy_bound (m u b η r : ℝ → ℝ)
    (hm : MemLp m 2 volume) (hu : MemLp u 2 volume) (hη : MemLp η ⊤ volume)
    (hr : MemLp r 2 volume) (κ L a B : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hread : ∀ t, η t ≠ 0 → m t = b t * u t ∧ m (t + a) = b (t + a) * u (t + a))
    (hpos : ∀ t, η t ≠ 0 → κ ≤ b (t + a))
    (hcomm : ∀ t, η t ≠ 0 → |difference b a t| ≤ L)
    (hbalance : B + (∫ t, difference m a t * ((η t)^2 * difference u a t)) =
      ∫ t, difference r a t * ((η t)^2 * difference u a t)) :
    B + κ / 4 * (∫ t, (η t * difference u a t)^2) ≤
      (L^2 / (2 * κ)) * (∫ t, (η t * u t)^2) +
        κ⁻¹ * (∫ t, (η t * difference r a t)^2) := by
  have hv : MemLp (fun t ↦ η t * difference u a t) 2 volume := hη.fun_mul (memLp hu a)
  have hR : MemLp (fun t ↦ η t * difference r a t) 2 volume := hη.fun_mul (memLp hr a)
  have hW : MemLp (fun t ↦ (η t)^2 * difference u a t) 2 volume := by
    have hw0 : MemLp (fun t ↦ η t * (η t * difference u a t)) 2 volume := hη.fun_mul hv
    convert hw0 using 1
    funext t
    ring
  have hmest := (lower_bound m u b η hm hu hη κ L a hκ hL hread hpos hcomm).2
  rw [← (integration_by_parts hm hW a).2.2] at hmest
  have hload := (PlaneDifferenceSourceBound.pairing volume hv hR (κ / 4) (by positivity)).2
  have he : (∫ t, difference r a t * ((η t)^2 * difference u a t)) =
      ∫ t, (η t * difference u a t) * (η t * difference r a t) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ ↦ by ring)
  rw [← he, show 4 * (κ / 4) = κ by ring] at hload
  have hupper := (le_abs_self _).trans hload
  linarith

end SteklovLean.RobinBoundaryMassEstimate

/-- info: 'SteklovLean.RobinBoundaryMassEstimate.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryMassEstimate.lower_bound

/-- info: 'SteklovLean.RobinBoundaryMassEstimate.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryMassEstimate.energy_bound
