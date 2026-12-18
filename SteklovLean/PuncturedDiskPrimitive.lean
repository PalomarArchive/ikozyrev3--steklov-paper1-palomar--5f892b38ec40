module

public import SteklovLean.HarmonicPunctureGradient
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # A normalized primitive recovers the actual punctured harmonic scalar

Equality of the true differentials is integrated along radial segments.
Continuity at the origin fixes the constant without choosing an argument
or assuming a harmonic extension of the scalar.
-/
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace SteklovLean.PuncturedDiskPrimitive

/-- A continuous scalar with zero differential off the center of a disk is
constant on the whole disk, including the center. -/
theorem eq_center_of_fderiv_eq_zero {f : ℂ → ℝ} {R : ℝ}
    (hc : ContinuousOn f (ball 0 R))
    (hd : ∀ z ∈ ball 0 R \ {0}, DifferentiableAt ℝ f z)
    (hz : ∀ z ∈ ball 0 R \ {0}, fderiv ℝ f z = 0)
    {z : ℂ} (hmem : z ∈ ball 0 R) : f z = f 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hrad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (by simpa using hmem)
  have hcont : ContinuousOn (fun t : ℝ ↦ f (t • z)) (Icc 0 1) :=
    hc.comp (continuous_id.smul continuous_const).continuousOn hrad
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun s : ℝ ↦ f (s • z)) 0 t := by
    have hpoint : t • z ∈ ball 0 R \ {0} :=
      ⟨hrad t ⟨ht.1.le, ht.2.le⟩, smul_ne_zero ht.1.ne' hz0⟩
    have h := (hd _ hpoint).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
    simpa only [hz _ hpoint, zero_apply, one_smul, Function.comp_def, id_eq] using h
  obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ f (t • z))
    zero_lt_one hcont (fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt)
  rw [(hder t ht).deriv] at hs
  simpa only [one_smul, zero_smul, sub_zero, div_one, eq_comm, sub_eq_zero] using hs

/-- A genuine complex derivative equal to the scalar's complex gradient
has exactly that scalar's real differential after taking its real part. -/
theorem fderiv_re_eq {ψ : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ}
    (hψ : HasDerivAt ψ ((fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ)) z) :
    fderiv ℝ (fun w ↦ (ψ w).re) z = fderiv ℝ f z := by
  have hreal := hψ.differentiableAt.restrictScalars (𝕜 := ℝ)
  change fderiv ℝ (Complex.reCLM ∘ ψ) z = _
  rw [fderiv_comp z Complex.reCLM.differentiableAt hreal, ContinuousLinearMap.fderiv,
    hψ.differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)]
  ext a
  nth_rw 2 [(by simp : a = a.re • (1 : ℂ) + a.im • Complex.I)]
  rw [map_add, map_smul, map_smul]
  simp [hψ.deriv]

/-- The extended true complex gradient has a normalized holomorphic
primitive whose real part is the zero extension of the original scalar. -/
theorem exists_normalized_primitive {f : ℂ → ℝ} {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hf : ∀ z ∈ ball 0 R \ {0}, DifferentiableAt ℝ f z)
    (hc : ContinuousAt (Function.update f 0 0) 0)
    (hgrad : ∀ z ∈ ball 0 R \ {0},
      g z = (fderiv ℝ f z 1 : ℂ) - Complex.I * (fderiv ℝ f z Complex.I : ℂ)) :
    ∃ ψ : ℂ → ℂ, ψ 0 = 0 ∧ AnalyticOnNhd ℂ ψ (ball 0 R) ∧
      (∀ z ∈ ball 0 R, HasDerivAt ψ (g z) z) ∧
      ∀ z ∈ ball 0 R, (ψ z).re = Function.update f 0 0 z := by
  obtain ⟨ψ, hψ0, hψ⟩ := hg.differentiableOn.isExactOn_ball.with_val_at 0 0
  have hψd : DifferentiableOn ℂ ψ (ball 0 R) :=
    fun z hz ↦ (hψ z hz).differentiableAt.differentiableWithinAt
  have hψa : AnalyticOnNhd ℂ ψ (ball 0 R) := hψd.analyticOnNhd isOpen_ball
  let F := Function.update f 0 0
  have heq {z : ℂ} (hz : z ≠ 0) : F =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  have hFc : ContinuousOn F (ball 0 R) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact hc.continuousWithinAt
    · exact ((hf z ⟨hz, hz0⟩).continuousAt.congr (heq hz0).symm).continuousWithinAt
  have hdiff {z : ℂ} (hz : z ∈ ball 0 R \ {0}) : DifferentiableAt ℝ F z :=
    (hf z hz).congr_of_eventuallyEq (heq hz.2)
  have hD {z : ℂ} (hz : z ∈ ball 0 R \ {0}) :
      fderiv ℝ (fun w ↦ (ψ w).re - F w) z = 0 := by
    have hp := (hψ z hz.1).differentiableAt.restrictScalars (𝕜 := ℝ)
    have hr := Complex.reCLM.differentiableAt.comp z hp
    change DifferentiableAt ℝ (fun w ↦ (ψ w).re) z at hr
    rw [fderiv_fun_sub hr (hdiff hz), (heq hz.2).fderiv_eq,
      fderiv_re_eq (by rw [← hgrad z hz]; exact hψ z hz.1), sub_self]
  have hconst {z : ℂ} (hz : z ∈ ball 0 R) : (ψ z).re - F z = 0 := by
    have hcψ : ContinuousOn (fun w ↦ (ψ w).re) (ball 0 R) :=
      Complex.continuous_re.comp_continuousOn hψa.continuousOn
    have h := eq_center_of_fderiv_eq_zero (hcψ.sub hFc) (fun w hw ↦ ?_) (fun w hw ↦ hD hw) hz
    · simpa only [Pi.sub_def, hψ0, Complex.zero_re, F, Function.update_self, sub_self] using h
    · exact (Complex.reCLM.differentiableAt.comp w
        ((hψ w hw.1).differentiableAt.restrictScalars (𝕜 := ℝ))).sub (hdiff hw)
  exact ⟨ψ, hψ0, hψa, hψ, fun z hz ↦ sub_eq_zero.mp (hconst hz)⟩

end SteklovLean.PuncturedDiskPrimitive

/-- info: 'SteklovLean.PuncturedDiskPrimitive.eq_center_of_fderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedDiskPrimitive.eq_center_of_fderiv_eq_zero

/-- info: 'SteklovLean.PuncturedDiskPrimitive.fderiv_re_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedDiskPrimitive.fderiv_re_eq

/-- info: 'SteklovLean.PuncturedDiskPrimitive.exists_normalized_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PuncturedDiskPrimitive.exists_normalized_primitive
