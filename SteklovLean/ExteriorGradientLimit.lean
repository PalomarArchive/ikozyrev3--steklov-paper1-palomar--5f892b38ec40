module

public import SteklovLean.HorizontalConjugateError

@[expose] public section

/-! # A common limit from quadratic exterior gradient decay

A literal derivative bound on a whole Euclidean exterior region gives one
limiting constant, uniformly in all directions. Radial upper and lower barriers
construct the constant; the angular mean value bound identifies all directions.
-/
noncomputable section
open Set
open scoped Topology
namespace SteklovLean.ExteriorGradientLimit
open RegularEndGraph PolarCoverGeometry

/-- A scalar derivative bounded by C/r² has a limiting constant with the sharp
C/r value error on the same positive ray. No limit is an input. -/
theorem exists_radial_constant {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {f f' : ℝ → ℝ} (hf : ∀ r, R < r → HasDerivAt f (f' r) r)
    (hb : ∀ r, R < r → |f' r| ≤ C / r ^ 2) :
    ∃ c : ℝ, ∀ r, R < r → |f r - c| ≤ C / r := by
  have hrec (r : ℝ) (hr : R < r) : HasDerivAt (fun t : ℝ ↦ C / t) (-C / r ^ 2) r := by
    have h := ((hasDerivAt_id r).inv (ne_of_gt (hR.trans hr))).const_mul C
    convert! h using 1
    simp [div_eq_mul_inv]
  have hupper (r : ℝ) (hr : R < r) :
      HasDerivAt (fun t ↦ f t + C / t) (f' r - C / r ^ 2) r := by
    convert! (hf r hr).add (hrec r hr) using 1
    ring
  have hlower (r : ℝ) (hr : R < r) :
      HasDerivAt (fun t ↦ f t - C / t) (f' r + C / r ^ 2) r := by
    convert! (hf r hr).sub (hrec r hr) using 1
    ring
  have hu : AntitoneOn (fun r ↦ f r + C / r) (Ioi R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R)
    · intro r hr; exact (hupper r hr).continuousAt.continuousWithinAt
    · intro r hr; exact (hupper r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hupper r (interior_subset hr)).deriv]
      linarith [(abs_le.mp (hb r (interior_subset hr))).2]
  have hl : MonotoneOn (fun r ↦ f r - C / r) (Ioi R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · intro r hr; exact (hlower r hr).continuousAt.continuousWithinAt
    · intro r hr; exact (hlower r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hlower r (interior_subset hr)).deriv]
      linarith [(abs_le.mp (hb r (interior_subset hr))).1]
  have hcross (r t : ℝ) (hr : R < r) (ht : R < t) : f r - C / r ≤ f t + C / t := by
    have hcr : 0 ≤ C / r := div_nonneg hC (hR.trans hr).le
    have hct : 0 ≤ C / t := div_nonneg hC (hR.trans ht).le
    rcases le_total r t with hrt | htr
    · have h := hl hr ht hrt; linarith
    · have h := hu ht hr htr; linarith
  let S := (fun r ↦ f r + C / r) '' Ioi R
  have hnonempty : S.Nonempty := ⟨_, R + 1, by simp, rfl⟩
  have hbounded : BddBelow S := by
    refine ⟨f (R + 1) - C / (R + 1), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hcross (R + 1) t (by linarith) ht
  refine ⟨sInf S, ?_⟩
  intro r hr
  have hlo : f r - C / r ≤ sInf S := by
    apply le_csInf hnonempty
    rintro _ ⟨t, ht, rfl⟩
    exact hcross r t hr ht
  have hhi : sInf S ≤ f r + C / r := csInf_le hbounded ⟨r, hr, rfl⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A quadratic bound on the actual derivative over an entire exterior plane
constructs one constant with a uniform O(1/r) value error in every direction. -/
theorem exists_exterior_constant {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} {W : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ∀ x, R < ‖x‖ → HasFDerivAt f (W x) x)
    (hb : ∀ x, R < ‖x‖ → ‖W x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ c : ℝ, ∀ x, R < ‖x‖ → |f x - c| ≤ (1 + Real.pi) * C / ‖x‖ := by
  have hpoint (r θ : ℝ) (hr : R < r) : R < ‖polarBase r θ‖ := by
    rw [norm_polarBase r θ (hR.trans hr)]; exact hr
  have hrad (r : ℝ) (hr : R < r) :
      HasDerivAt (fun t ↦ f (polarBase t 0)) (W (polarBase r 0) (polarRadial 0)) r :=
    hasDerivAt_polarHeight_radial (hf _ (hpoint r 0 hr))
  have hradBound (r : ℝ) (hr : R < r) : |W (polarBase r 0) (polarRadial 0)| ≤ C / r ^ 2 := by
    calc
      _ = ‖W (polarBase r 0) (polarRadial 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖W (polarBase r 0)‖ * ‖polarRadial 0‖ := (W _).le_opNorm _
      _ ≤ C / r ^ 2 := by
        rw [norm_polarRadial, mul_one]
        simpa only [norm_polarBase r 0 (hR.trans hr)] using hb _ (hpoint r 0 hr)
  obtain ⟨c, hc⟩ := exists_radial_constant hR hC hrad hradBound
  have hang (r θ : ℝ) (hr : R < r) :
      HasDerivAt (fun t ↦ f (polarBase r t)) (W (polarBase r θ) (polarAngular r θ)) θ :=
    hasDerivAt_polarHeight_angular (hf _ (hpoint r θ hr))
  have hangBound (r θ : ℝ) (hr : R < r) :
      ‖deriv (fun t ↦ f (polarBase r t)) θ‖ ≤ C / r := by
    rw [(hang r θ hr).deriv]
    calc
      _ ≤ ‖W (polarBase r θ)‖ * ‖polarAngular r θ‖ := (W _).le_opNorm _
      _ ≤ (C / r ^ 2) * r := by
        rw [norm_polarAngular r θ (hR.trans hr)]
        apply mul_le_mul_of_nonneg_right _ (hR.trans hr).le
        simpa only [norm_polarBase r θ (hR.trans hr)] using hb _ (hpoint r θ hr)
      _ = C / r := by field_simp
  have hangle (r θ : ℝ) (hr : R < r) :
      |f (polarBase r θ) - f (polarBase r 0)| ≤ C / r * |θ| := by
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hang r t hr).differentiableAt) (fun t _ ↦ hangBound r t hr)
      (mem_univ 0) (mem_univ θ)
    simpa only [Real.norm_eq_abs, sub_zero] using h
  refine ⟨c, ?_⟩
  intro x hx
  let θ := (polarLift x).2
  have hθ : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
  have heq : polarBase ‖x‖ θ = x := polarMap_polarLift x
  calc
    |f x - c| ≤ |f x - f (polarBase ‖x‖ 0)| + |f (polarBase ‖x‖ 0) - c| := abs_sub_le _ _ _
    _ ≤ C / ‖x‖ * |θ| + C / ‖x‖ := by
      apply add_le_add _ (hc ‖x‖ hx)
      have h := hangle ‖x‖ θ hx
      rw [heq] at h
      exact h
    _ ≤ C / ‖x‖ * Real.pi + C / ‖x‖ := by gcongr
    _ = (1 + Real.pi) * C / ‖x‖ := by ring

end SteklovLean.ExteriorGradientLimit

/-- info: 'SteklovLean.ExteriorGradientLimit.exists_radial_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGradientLimit.exists_radial_constant

/-- info: 'SteklovLean.ExteriorGradientLimit.exists_exterior_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGradientLimit.exists_exterior_constant
