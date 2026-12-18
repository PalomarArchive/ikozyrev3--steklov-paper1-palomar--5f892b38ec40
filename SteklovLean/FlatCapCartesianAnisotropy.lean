module

public import SteklovLean.FlatCapFullWarping

@[expose] public section

/-!
# Smooth Cartesian anisotropy of the whole intrinsic cap

The ratio of the interpolated angular coefficient to the radius is smooth
away from the center by periodic polar descent. It equals one on the whole
flat central disk, so the value one extends smoothly through the center.
This is a scalar needed to build the actual Cartesian metric tensor.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.FlatCapCartesianAnisotropy

open PolarCoverGeometry RegularEndGraph FlatCapFullWarping

def polarDescend (v : ℝ × ℝ → ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  v (polarLift x)

theorem polarDescend_polarMap {v : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : 0 < z.1)
    (hp : Function.Periodic (fun θ => v (z.1, θ)) (2 * Real.pi)) :
    polarDescend v (polarMap z) = v z := by
  apply periodic_eq_of_polarMap_eq (z := polarLift (polarMap z)) (w := z)
    (by change 0 < ‖polarMap z‖; unfold polarMap; rw [norm_polarBase z.1 z.2 hz]; exact hz)
    hz (polarMap_polarLift _)
  change Function.Periodic (fun θ => v (‖polarMap z‖, θ)) (2 * Real.pi)
  unfold polarMap
  rwa [norm_polarBase z.1 z.2 hz]

/-- A periodic `C∞` scalar on the positive-radius real polar cover descends
to a `C∞` scalar on the entire punctured Cartesian plane. -/
theorem contDiffOn_polarDescend {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v {z | 0 < z.1})
    (hp : ∀ r, 0 < r → Function.Periodic (fun θ => v (r, θ))
      (2 * Real.pi)) :
    ContDiffOn ℝ ∞ (polarDescend v) {x | 0 < ‖x‖} := by
  have hU : IsOpen {z : ℝ × ℝ | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  intro x hx
  let z := polarLift x
  have hz : 0 < z.1 := hx
  obtain ⟨e, hze, hsub, he, _, hci⟩ :=
    exists_smooth_local_inverse_on hU (fun _ hy => hy) hz
  have hxe : x ∈ e.target := by
    have h := e.map_source hze
    rw [he z, polarMap_polarLift] at h
    exact h
  have heq : polarDescend v =ᶠ[𝓝 x] (v ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hxe] with y hy
    have hPy : polarMap (e.symm y) = y :=
      (he _).symm.trans (e.right_inv hy)
    simpa only [Function.comp_apply, hPy] using
      polarDescend_polarMap (hsub (e.map_target hy))
        (hp _ (hsub (e.map_target hy)))
  exact (((hv.contDiffAt (hU.mem_nhds (hsub (e.map_target hxe)))).comp x
    (hci.contDiffAt (e.open_target.mem_nhds hxe))).congr_of_eventuallyEq
      heq).contDiffWithinAt

/-- The ratio between the actual angular warping and the Euclidean polar
coefficient on the real cover. -/
def ratioCover (φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialCoefficient φ c p / p.1

theorem ratioCover_contDiffOn (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (ratioCover φ c) {p | 0 < p.1} := by
  exact (smooth_radialCoefficient φ c hφ).contDiffOn.div
    contDiffOn_fst (fun p hp => ne_of_gt hp)

theorem ratioCover_periodic (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ))
    (r : ℝ) : Function.Periodic (fun θ => ratioCover φ c (r, θ))
      (2 * Real.pi) := by
  intro θ
  simp only [ratioCover]
  rw [radialCoefficient_periodic φ c r θ (hper _ θ)]

def cartesianAnisotropy (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  if x = 0 then 1 else polarDescend (ratioCover φ c) x

theorem cartesianAnisotropy_eq_one_of_norm_lt
    (φ : ℝ × ℝ → ℝ) (c : ℝ) (x : WithLp 2 (ℝ × ℝ))
    (hx : ‖x‖ < c) : cartesianAnisotropy φ c x = 1 := by
  by_cases hx0 : x = 0
  · simp [cartesianAnisotropy, hx0]
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hflat := radialCoefficient_flat φ c ‖x‖ (polarLift x).2
      ⟨norm_nonneg _, hx.le⟩
    simp only [cartesianAnisotropy, hx0, polarDescend,
      ratioCover, polarLift] at hflat ⊢
    rw [hflat]
    exact div_self hnorm

/-- The cap anisotropy is globally `C∞` in Cartesian coordinates: periodic
descent handles all angular cuts off the origin; flatness handles the origin. -/
theorem contDiff_cartesianAnisotropy (φ : ℝ × ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u, θ + 2 * Real.pi) = φ (u, θ)) :
    ContDiff ℝ ∞ (cartesianAnisotropy φ c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have heq : cartesianAnisotropy φ c =ᶠ[𝓝 (0 : WithLp 2 (ℝ × ℝ))]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × ℝ)) hc]
        with y hy
      apply cartesianAnisotropy_eq_one_of_norm_lt
      simpa [Metric.mem_ball] using hy
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hnorm : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm
      (norm_ne_zero_iff.mpr hx))
    have hU : IsOpen {y : WithLp 2 (ℝ × ℝ) | 0 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hdesc := contDiffOn_polarDescend
      (ratioCover_contDiffOn φ c hφ)
      (fun r _ => ratioCover_periodic φ c hper r)
    have heq : cartesianAnisotropy φ c =ᶠ[𝓝 x]
        polarDescend (ratioCover φ c) := by
      filter_upwards [hU.mem_nhds hnorm] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp hy
      simp [cartesianAnisotropy, hy0]
    exact (hdesc.contDiffAt (hU.mem_nhds hnorm)).congr_of_eventuallyEq
      heq

/-- The Cartesian anisotropy is positive on the whole open cap. -/
theorem cartesianAnisotropy_pos_on_cap {φ : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u, θ))
    {x : WithLp 2 (ℝ × ℝ)} (hx : ‖x‖ < outerRadius c) :
    0 < cartesianAnisotropy φ c x := by
  by_cases hx0 : x = 0
  · simp [cartesianAnisotropy, hx0]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have ha : 0 < radialCoefficient φ c (‖x‖, (polarLift x).2) :=
      radialCoefficient_pos hc hn hx
        (fun u hu => hφ u hu (polarLift x).2)
    simp only [cartesianAnisotropy, hx0, polarDescend,
      ratioCover, polarLift]
    exact div_pos ha hn

end SteklovLean.FlatCapCartesianAnisotropy

/-- info: 'SteklovLean.FlatCapCartesianAnisotropy.contDiffOn_polarDescend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianAnisotropy.contDiffOn_polarDescend

/-- info: 'SteklovLean.FlatCapCartesianAnisotropy.contDiff_cartesianAnisotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianAnisotropy.contDiff_cartesianAnisotropy

/-- info: 'SteklovLean.FlatCapCartesianAnisotropy.cartesianAnisotropy_pos_on_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapCartesianAnisotropy.cartesianAnisotropy_pos_on_cap
