module

public import SteklovLean.ConformalFermiMixedJetBound

@[expose] public section

/-!
# A compactly supported angular cutoff for the Fermi seam

The mixed-jet estimates for the diagonal corrections hold on a compact
angular set. This smooth cutoff is one on a smaller interval and has all
its derivatives bounded globally; it permits localization of the smooth
series without changing it near the chosen seam point.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiAngularCutoff

open ConformalFermiAnnulusCutoff
open ProductHalfPlaneC1Splice

/-- A smooth angular plateau with support in `[a,d]` and value one on `[b,c]`. -/
def angularCutoff (a b c d θ : ℝ) : ℝ :=
  smoothStep a b θ * (1 - smoothStep c d θ)

theorem angularCutoff_contDiff (a b c d : ℝ) :
    ContDiff ℝ ∞ (angularCutoff a b c d) := by
  unfold angularCutoff
  exact (smoothStep_contDiff a b).mul
    (contDiff_const.sub (smoothStep_contDiff c d))

theorem angularCutoff_one {a b c d θ : ℝ}
    (hab : a < b) (hcd : c < d) (hb : b ≤ θ) (hc : θ ≤ c) :
    angularCutoff a b c d θ = 1 := by
  simp [angularCutoff, smoothStep_one hab hb, smoothStep_zero hcd hc]

theorem angularCutoff_zero_left {a b c d θ : ℝ}
    (hab : a < b) (hθ : θ ≤ a) :
    angularCutoff a b c d θ = 0 := by
  simp [angularCutoff, smoothStep_zero hab hθ]

theorem angularCutoff_zero_right {a b c d θ : ℝ}
    (hcd : c < d) (hθ : d ≤ θ) :
    angularCutoff a b c d θ = 0 := by
  simp [angularCutoff, smoothStep_one hcd hθ]

theorem angularCutoff_iteratedDeriv_zero_left {a b c d θ : ℝ}
    (hab : a < b) (hθ : θ < a) (j : ℕ) :
    iteratedDeriv j (angularCutoff a b c d) θ = 0 := by
  have hlocal : angularCutoff a b c d =ᶠ[𝓝 θ] fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hθ] with x hx
    exact angularCutoff_zero_left hab hx.le
  rw [hlocal.iteratedDeriv_eq j]
  simp

theorem angularCutoff_iteratedDeriv_zero_right {a b c d θ : ℝ}
    (hcd : c < d) (hθ : d < θ) (j : ℕ) :
    iteratedDeriv j (angularCutoff a b c d) θ = 0 := by
  have hlocal : angularCutoff a b c d =ᶠ[𝓝 θ] fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hθ] with x hx
    exact angularCutoff_zero_right hcd hx.le
  rw [hlocal.iteratedDeriv_eq j]
  simp

/-- Each angular derivative has a global finite bound, including outside
the supporting compact interval where it vanishes locally. -/
theorem angularCutoff_iteratedDeriv_bounded {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (had : a ≤ d) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ,
      ‖iteratedDeriv j (angularCutoff a b c d) θ‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv j (angularCutoff a b c d)) :=
    (angularCutoff_contDiff a b c d).continuous_iteratedDeriv j (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro θ
  rcases lt_trichotomy θ a with ha | ha | ha
  · rw [angularCutoff_iteratedDeriv_zero_left hab ha j, norm_zero]
    exact le_max_right _ _
  · have hθ : θ ∈ Icc a d := by simp [ha, had]
    exact (hC θ hθ).trans (le_max_left _ _)
  · by_cases hd : θ ≤ d
    · exact (hC θ ⟨ha.le, hd⟩).trans (le_max_left _ _)
    · rw [angularCutoff_iteratedDeriv_zero_right hcd (lt_of_not_ge hd) j, norm_zero]
      exact le_max_right _ _

private def angularProjection : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The angular cutoff, considered as a function on the full product plane,
has globally bounded mixed Fréchet jets. -/
theorem angularCutoff_fullJet_bounded {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (had : a ≤ d) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Plane,
      ‖iteratedFDeriv ℝ j (fun q : Plane => angularCutoff a b c d q.2) p‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := angularCutoff_iteratedDeriv_bounded hab hcd had j
  refine ⟨C, hCpos, fun p => ?_⟩
  have hEq : (fun q : Plane => angularCutoff a b c d q.2) =
      (angularCutoff a b c d) ∘ angularProjection := rfl
  have hχ : ContDiff ℝ j (angularCutoff a b c d) :=
    (angularCutoff_contDiff a b c d).of_le (by simp)
  rw [hEq, angularProjection.iteratedFDeriv_comp_right hχ p le_rfl]
  have hbound := (iteratedFDeriv ℝ j (angularCutoff a b c d)
    (angularProjection p)).norm_compContinuousLinearMap_le
      (fun _ : Fin j => angularProjection)
  have hjet : ‖(iteratedFDeriv ℝ j (angularCutoff a b c d)
      (angularProjection p)).compContinuousLinearMap
        (fun _ : Fin j => angularProjection)‖ ≤
      ‖iteratedDeriv j (angularCutoff a b c d) p.2‖ := by
    simpa [angularProjection, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound
  exact hjet.trans (hC p.2)

/-- Outside the supporting angular interval, every full product jet is zero. -/
theorem angularCutoff_fullJet_zero_outside {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (j : ℕ) {p : Plane}
    (hp : p.2 < a ∨ d < p.2) :
    iteratedFDeriv ℝ j
      (fun q : Plane => angularCutoff a b c d q.2) p = 0 := by
  have hlocal : (fun q : Plane => angularCutoff a b c d q.2) =ᶠ[𝓝 p]
      fun _ : Plane => 0 := by
    rcases hp with hp | hp
    · have hopen : IsOpen {q : Plane | q.2 < a} := by
        change IsOpen (Prod.snd ⁻¹' Iio a)
        exact isOpen_Iio.preimage continuous_snd
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact angularCutoff_zero_left hab hq.le
    · have hopen : IsOpen {q : Plane | d < q.2} := by
        change IsOpen (Prod.snd ⁻¹' Ioi d)
        exact isOpen_Ioi.preimage continuous_snd
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact angularCutoff_zero_right hcd hq.le
  rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

/-- If the supporting interval lies in `K`, a point outside `K` has all
angular cutoff jets zero. -/
theorem angularCutoff_fullJet_zero_of_not_mem {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {K : Set ℝ}
    (hsub : Icc a d ⊆ K) (j : ℕ) {p : Plane} (hp : p.2 ∉ K) :
    iteratedFDeriv ℝ j
      (fun q : Plane => angularCutoff a b c d q.2) p = 0 := by
  apply angularCutoff_fullJet_zero_outside hab hcd j
  by_contra h
  push Not at h
  exact hp (hsub ⟨h.1, h.2⟩)

end SteklovLean.ConformalFermiAngularCutoff

/-- info: 'SteklovLean.ConformalFermiAngularCutoff.angularCutoff_iteratedDeriv_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAngularCutoff.angularCutoff_iteratedDeriv_bounded

/-- info: 'SteklovLean.ConformalFermiAngularCutoff.angularCutoff_fullJet_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAngularCutoff.angularCutoff_fullJet_bounded

/-- info: 'SteklovLean.ConformalFermiAngularCutoff.angularCutoff_fullJet_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiAngularCutoff.angularCutoff_fullJet_zero_of_not_mem
