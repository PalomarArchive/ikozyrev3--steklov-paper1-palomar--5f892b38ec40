module

public import SteklovLean.RegularEndAsymptoticJetBounds
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace SteklovLean.AsymptoticRadialUniqueness

variable {α : Type*} {l : Filter α} {r : α → ℝ}

/-- A quantitative inverse-power remainder tends to zero along the actual radius. -/
theorem tendsto_zero_of_decay (hr : Tendsto r l atTop) (K : ℝ) (n : ℕ) (hn : 0 < n)
    {f : α → ℝ} (h : ∀ᶠ x in l, |f x| ≤ K / r x ^ n) : Tendsto f l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (Nat.ne_of_gt hn)).comp hr))

/-- Multiplying a remainder by the positive physical radius lowers its decay order by one. -/
theorem scale_decay {t K v : ℝ} (ht : 0 < t) (n : ℕ)
    (h : |v| ≤ K / t ^ (n + 1)) : |t * v| ≤ K / t ^ n := by
  have he : t * (K / t ^ (n + 1)) = K / t ^ n := by
    rw [pow_succ]
    field_simp
  calc
    |t * v| = t * |v| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ t * (K / t ^ (n + 1)) := mul_le_mul_of_nonneg_left h ht.le
    _ = _ := he

/-- The three successive radial coefficients are determined by a cubic inverse-power error. -/
theorem coefficients_zero_of_decay [NeBot l] (hr : Tendsto r l atTop)
    (a b c K : ℝ)
    (h : ∀ᶠ x in l, |a + b / r x + c / r x ^ 2| ≤ K / r x ^ 3) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hr2 : Tendsto (fun x ↦ r x ^ 2) l atTop := (tendsto_pow_atTop (by norm_num)).comp hr
  have hlim : Tendsto (fun x ↦ a + b / r x + c / r x ^ 2) l (𝓝 a) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hr)).add
      (tendsto_const_nhds.div_atTop hr2)
  have ha : a = 0 := tendsto_nhds_unique hlim (tendsto_zero_of_decay hr K 3 (by norm_num) h)
  have hpos := hr.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ x in l, |b + c / r x| ≤ K / r x ^ 2 := by
    filter_upwards [h, hpos] with x hx hpx
    have H := scale_decay hpx 2 hx
    have he : r x * (a + b / r x + c / r x ^ 2) = b + c / r x := by
      rw [ha]
      field_simp
      ring
    rwa [he] at H
  have hlimb : Tendsto (fun x ↦ b + c / r x) l (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hr)
  have hb0 : b = 0 := tendsto_nhds_unique hlimb (tendsto_zero_of_decay hr K 2 (by norm_num) hb)
  have hc : ∀ᶠ x in l, |c| ≤ K / r x := by
    filter_upwards [hb, hpos] with x hx hpx
    have H := scale_decay hpx 1 hx
    have he : r x * (b + c / r x) = c := by
      rw [hb0, zero_add]
      exact mul_div_cancel₀ c hpx.ne'
    simpa only [he, pow_one] using H
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_zero_of_decay hr K 1 (by norm_num) (by simpa only [pow_one] using hc))
  exact ⟨ha, hb0, hc0⟩
end SteklovLean.AsymptoticRadialUniqueness

/-- info: 'SteklovLean.AsymptoticRadialUniqueness.tendsto_zero_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AsymptoticRadialUniqueness.tendsto_zero_of_decay

/-- info: 'SteklovLean.AsymptoticRadialUniqueness.scale_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AsymptoticRadialUniqueness.scale_decay

/-- info: 'SteklovLean.AsymptoticRadialUniqueness.coefficients_zero_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AsymptoticRadialUniqueness.coefficients_zero_of_decay
