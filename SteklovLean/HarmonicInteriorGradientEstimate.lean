module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import SteklovLean.HarmonicInteriorGradientBound

@[expose] public section

/-!
# An interior derivative estimate from a bound on a harmonic function

This file supplies the analytic estimate needed for the removable-singularity statement F2 in
the conformal version of Paper 1.  A bounded real harmonic function has a local holomorphic
completion.  Borel--Carathéodory bounds that completion after subtracting its value at the centre,
and Cauchy's estimate then bounds its derivative.
-/

noncomputable section

open Complex Filter InnerProductSpace Metric Set
open scoped Real Topology

namespace SteklovLean.HarmonicInteriorGradientEstimate

open SteklovLean.HarmonicInteriorGradientBound

/-- A punctured disk in the complex plane is path connected.  We realize it as the image of the
product of its radial interval with the unit circle. -/
theorem isPathConnected_puncturedBall {R : ℝ} (hR : 0 < R) :
    IsPathConnected (ball (0 : ℂ) R \ {0}) := by
  let A : Set (ℝ × ℂ) := Ioo (0 : ℝ) R ×ˢ sphere (0 : ℂ) 1
  let polar : ℝ × ℂ → ℂ := fun p ↦ p.1 • p.2
  have hrad : IsPathConnected (Ioo (0 : ℝ) R) :=
    (convex_Ioo 0 R).isPathConnected ⟨R / 2, by constructor <;> linarith⟩
  have hsph : IsPathConnected (sphere (0 : ℂ) 1) :=
    isPathConnected_sphere (E := ℂ) (by simp) 0 zero_le_one
  have hA : IsPathConnected A := hrad.prod hsph
  have hpolar : Continuous polar := by fun_prop
  have himage : polar '' A = ball (0 : ℂ) R \ {0} := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hur : ‖u‖ = 1 := by simpa [mem_sphere, Complex.dist_eq] using hu
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hur, mul_one]
        exact hr.2
      · intro hzero
        have hzero' : r • u = 0 := by simpa [polar] using hzero
        have : ‖r • u‖ = 0 := by rw [hzero', norm_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hur, mul_one] at this
        exact hr.1.ne' this
    · intro hz
      have hz0 : z ≠ 0 := hz.2
      have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.1
      let u : ℂ := (‖z‖⁻¹ : ℝ) • z
      have hu : u ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere, Complex.dist_eq, sub_zero]
        dsimp [u]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hznorm), inv_mul_cancel₀ hznorm.ne']
      refine ⟨(‖z‖, u), ⟨⟨hznorm, hzR⟩, hu⟩, ?_⟩
      dsimp [polar, u]
      rw [← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hznorm.ne']
      simp
  rw [← himage]
  exact hA.image' hpolar.continuousOn

/-- A bounded differentiable function on a punctured right neighborhood cannot have a strictly
positive logarithmic derivative coefficient.  This is the one-dimensional mechanism that rules
out the real logarithmic residue of a bounded harmonic function. -/
theorem scaled_deriv_coefficient_nonpos {φ φ' : ℝ → ℝ} {δ M c : ℝ}
    (hδ : 0 < δ) (_hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Ioo 0 δ, |φ t| ≤ M)
    (hlower : ∀ t ∈ Ioo 0 δ, c ≤ t * φ' t) :
    c ≤ 0 := by
  by_contra hc0
  have hc : 0 < c := lt_of_not_ge hc0
  let r : ℝ := δ / 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; linarith
  let g : ℝ → ℝ := fun t ↦ φ t - c * Real.log t
  have hlog : Tendsto (fun t : ℝ ↦ -c * Real.log t) (𝓝[>] 0) atTop := by
    simpa [mul_comm] using
      Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg (neg_lt_zero.mpr hc)
  have hevLarge : ∀ᶠ t : ℝ in 𝓝[>] 0, g r + M < -c * Real.log t :=
    hlog.eventually (eventually_gt_atTop (g r + M))
  have hevSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr0)
  have hevPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨s, hsLarge, hs0, hsr⟩ := (hevLarge.and (hevPos.and hevSmall)).exists
  have hsδ : s < δ := hsr.trans hrδ
  have hsI : s ∈ Ioo 0 δ := ⟨hs0, hsδ⟩
  have hrI : r ∈ Ioo 0 δ := ⟨hr0, hrδ⟩
  have hmono : MonotoneOn g (Icc s r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s r)
    · intro t ht
      have htI : t ∈ Ioo 0 δ := ⟨hs0.trans_le ht.1, ht.2.trans_lt hrδ⟩
      exact ((hderiv t htI).continuousAt.sub
        (continuousAt_const.mul (Real.continuousAt_log (ne_of_gt htI.1)))).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Ioo 0 δ := ⟨hs0.trans ht.1, ht.2.trans hrδ⟩
      exact ((hderiv t htI).sub
        ((Real.hasDerivAt_log (ne_of_gt htI.1)).const_mul c)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Ioo 0 δ := ⟨hs0.trans ht.1, ht.2.trans hrδ⟩
      have htpos : 0 < t := htI.1
      have hlow := hlower t htI
      rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ htpos]
      simpa [mul_comm] using hlow
  have hsrle : s ≤ r := hsr.le
  have hgmono := hmono (left_mem_Icc.mpr hsrle) (right_mem_Icc.mpr hsrle) hsrle
  have hφlower : -M ≤ φ s := by linarith [neg_abs_le (φ s), hbound s hsI]
  have hgstrict : g r < g s := by
    dsimp [g] at hsLarge ⊢
    linarith
  exact (not_lt_of_ge hgmono) hgstrict

/-- Symmetric form of `scaled_deriv_coefficient_nonpos`: an upper logarithmic derivative
coefficient of a bounded function cannot be strictly negative. -/
theorem scaled_deriv_coefficient_nonneg {φ φ' : ℝ → ℝ} {δ M c : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Ioo 0 δ, |φ t| ≤ M)
    (hupper : ∀ t ∈ Ioo 0 δ, t * φ' t ≤ c) :
    0 ≤ c := by
  have h := scaled_deriv_coefficient_nonpos (φ := fun t ↦ -φ t)
    (φ' := fun t ↦ -φ' t) (δ := δ) (M := M) (c := -c) hδ hM
    (fun t ht ↦ (hderiv t ht).neg)
    (fun t ht ↦ by simpa using hbound t ht)
    (fun t ht ↦ by
      have := hupper t ht
      simpa only [neg_mul, mul_neg, neg_le_neg_iff] using this)
  linarith

/-- If `ψ(t) = t φ'(t)` on a punctured right neighborhood, `φ` is bounded there, and `ψ`
extends continuously to zero, then its value at zero is forced to vanish. -/
theorem scaled_deriv_at_zero_eq_zero {φ φ' ψ : ℝ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Ioo 0 δ, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Ioo 0 δ, |φ t| ≤ M)
    (hscaled : ∀ t ∈ Ioo 0 δ, ψ t = t * φ' t)
    (hψ : ContinuousAt ψ 0) :
    ψ 0 = 0 := by
  rcases lt_trichotomy (ψ 0) 0 with hneg | hzero | hpos
  · have heps : 0 < -(ψ 0) / 2 := by linarith
    obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp hψ _ heps
    let δ' := min (ε / 2) (δ / 2)
    have hδ' : 0 < δ' := by dsimp [δ']; positivity
    have hδ'δ : δ' < δ := (min_le_right _ _).trans_lt (by linarith)
    have hnonneg := scaled_deriv_coefficient_nonneg (φ := φ) (φ' := φ')
      (δ := δ') (M := M) (c := ψ 0 / 2) hδ' hM
      (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hδ'δ⟩)
      (fun t ht ↦ hbound t ⟨ht.1, ht.2.trans hδ'δ⟩)
      (fun t ht ↦ by
        have htε : dist t 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans_le (min_le_left _ _ |>.trans (by linarith))
        have hc := hclose htε
        rw [Real.dist_eq] at hc
        rw [← hscaled t ⟨ht.1, ht.2.trans hδ'δ⟩]
        linarith [le_abs_self (ψ t - ψ 0)])
    linarith
  · exact hzero
  · have heps : 0 < ψ 0 / 2 := by linarith
    obtain ⟨ε, hε, hclose⟩ := Metric.continuousAt_iff.mp hψ _ heps
    let δ' := min (ε / 2) (δ / 2)
    have hδ' : 0 < δ' := by dsimp [δ']; positivity
    have hδ'δ : δ' < δ := (min_le_right _ _).trans_lt (by linarith)
    have hnonpos := scaled_deriv_coefficient_nonpos (φ := φ) (φ' := φ')
      (δ := δ') (M := M) (c := ψ 0 / 2) hδ' hM
      (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hδ'δ⟩)
      (fun t ht ↦ hbound t ⟨ht.1, ht.2.trans hδ'δ⟩)
      (fun t ht ↦ by
        have htε : dist t 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans_le (min_le_left _ _ |>.trans (by linarith))
        have hc := hclose htε
        rw [Real.dist_eq] at hc
        rw [← hscaled t ⟨ht.1, ht.2.trans hδ'δ⟩]
        linarith [neg_abs_le (ψ t - ψ 0)])
    linarith

/-- A harmonic function bounded by `M` on a disk has a holomorphic completion whose derivative at
the centre is bounded by `8 * M / R`.  The constant is deliberately non-optimal; its scale in
`M / R` is the point needed at a puncture. -/
theorem exists_completion_deriv_bound {h : ℂ → ℝ} {a : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball a R))
    (hb : ∀ z ∈ ball a R, |h z| ≤ M) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (ball a R) ∧
      (ball a R).EqOn (fun z ↦ (F z).re) h ∧
      ‖deriv F a‖ ≤ 8 * M / R := by
  obtain ⟨F, hFanalytic, hFre⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let G : ℂ → ℂ := fun w ↦ F (a + w) - F a
  have htranslate : MapsTo (fun w : ℂ ↦ a + w) (ball 0 R) (ball a R) := by
    intro w hw
    simpa [mem_ball, Complex.dist_eq] using hw
  have hGdiff : DifferentiableOn ℂ G (ball 0 R) := by
    intro w hw
    simpa [G, Function.comp_def] using
      (((hFanalytic (a + w) (htranslate hw)).differentiableAt.comp w (by fun_prop)).sub_const
        (F a)).differentiableWithinAt
  have hGre : MapsTo G (ball 0 R) {z : ℂ | z.re ≤ 2 * M} := by
    intro w hw
    have haw := htranslate hw
    have ha : a ∈ ball a R := mem_ball_self hR
    have hwbd := hb (a + w) haw
    have habd := hb a ha
    have hrew := hFre haw
    have hrea := hFre ha
    change (F (a + w)).re = h (a + w) at hrew
    change (F a).re = h a at hrea
    change (F (a + w) - F a).re ≤ 2 * M
    rw [sub_re, hrew, hrea]
    linarith [le_abs_self (h (a + w)), neg_abs_le (h a)]
  have hhalf : 0 < R / 2 := by positivity
  have hclosed : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (by linarith)
  have hGdc : DiffContOnCl ℂ G (ball 0 (R / 2)) :=
    hGdiff.diffContOnCl_ball hclosed
  have hGsphere : ∀ z ∈ sphere (0 : ℂ) (R / 2), ‖G z‖ ≤ 4 * M := by
    intro z hz
    have hznorm : ‖z‖ = R / 2 := by
      simpa [mem_sphere, Complex.dist_eq] using hz
    have hzball : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hznorm]
      linarith
    have hbc := Complex.borelCaratheodory (M := 2 * M) (R := R)
      (by positivity) hGdiff hGre hR hzball
    have hGzero : G 0 = 0 := by simp [G]
    rw [hGzero, norm_zero, zero_mul, zero_div, add_zero, hznorm] at hbc
    convert hbc using 1 <;> (field_simp; ring)
  have hderivG : ‖deriv G 0‖ ≤ (4 * M) / (R / 2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf hGdc hGsphere
  refine ⟨F, hFanalytic, hFre, ?_⟩
  have hderiv_eq : deriv G 0 = deriv F a := by
    simp [G, deriv_sub_const, deriv_comp_const_add]
  rw [hderiv_eq] at hderivG
  convert hderivG using 1 <;> (field_simp; ring)

/-- The derivative of a holomorphic completion is the complex gradient of its real part. -/
theorem deriv_eq_complexGradient {h : ℂ → ℝ} {F : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (ball a R))
    (hre : (ball a R).EqOn (fun z ↦ (F z).re) h) :
    deriv F a =
      (fderiv ℝ h a 1 : ℂ) - I * (fderiv ℝ h a I : ℂ) := by
  have ha : a ∈ ball a R := mem_ball_self hR
  have hFdiff : DifferentiableAt ℂ F a := (hF a ha).differentiableAt
  have heq : (fun z : ℂ ↦ (F z).re) =ᶠ[𝓝 a] h :=
    Filter.eventually_of_mem (ball_mem_nhds a hR) hre
  have hfd : fderiv ℝ (fun z : ℂ ↦ (F z).re) a = fderiv ℝ h a :=
    Filter.EventuallyEq.fderiv_eq heq
  have hx : fderiv ℝ h a 1 = (deriv F a).re := by
    rw [← hfd]
    change fderiv ℝ (Complex.reCLM ∘ F) a 1 = (deriv F a).re
    rw [fderiv_comp a
      (Complex.reCLM.differentiableAt : DifferentiableAt ℝ Complex.reCLM (F a))
      (hFdiff.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))]
    rw [hFdiff.fderiv_restrictScalars (𝕜 := ℝ)]
    simp
  have hy : fderiv ℝ h a I = -(deriv F a).im := by
    rw [← hfd]
    change fderiv ℝ (Complex.reCLM ∘ F) a I = -(deriv F a).im
    rw [fderiv_comp a
      (Complex.reCLM.differentiableAt : DifferentiableAt ℝ Complex.reCLM (F a))
      (hFdiff.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))]
    rw [hFdiff.fderiv_restrictScalars (𝕜 := ℝ)]
    simp [mul_re]
  rw [hx, hy]
  apply Complex.ext <;> simp

/-- Pointwise version of `deriv_eq_complexGradient` for the literal real part of a holomorphic
function. -/
theorem deriv_eq_complexGradient_realPart {F : ℂ → ℂ} {a : ℂ}
    (hF : DifferentiableAt ℂ F a) :
    deriv F a =
      (fderiv ℝ (fun z ↦ (F z).re) a 1 : ℂ) -
        I * (fderiv ℝ (fun z ↦ (F z).re) a I : ℂ) := by
  have hx : fderiv ℝ (fun z : ℂ ↦ (F z).re) a 1 = (deriv F a).re := by
    change fderiv ℝ (Complex.reCLM ∘ F) a 1 = (deriv F a).re
    rw [fderiv_comp a
      (Complex.reCLM.differentiableAt : DifferentiableAt ℝ Complex.reCLM (F a))
      (hF.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))]
    rw [hF.fderiv_restrictScalars (𝕜 := ℝ)]
    simp
  have hy : fderiv ℝ (fun z : ℂ ↦ (F z).re) a I = -(deriv F a).im := by
    change fderiv ℝ (Complex.reCLM ∘ F) a I = -(deriv F a).im
    rw [fderiv_comp a
      (Complex.reCLM.differentiableAt : DifferentiableAt ℝ Complex.reCLM (F a))
      (hF.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))]
    rw [hF.fderiv_restrictScalars (𝕜 := ℝ)]
    simp [mul_re]
  rw [hx, hy]
  apply Complex.ext <;> simp

/-- Equality of the two complex-gradient encodings determines the full real Fréchet derivative. -/
theorem fderiv_eq_of_complexGradient_eq {f g : ℂ → ℝ} {z : ℂ}
    (_hf : DifferentiableAt ℝ f z) (_hg : DifferentiableAt ℝ g z)
    (hq : (fderiv ℝ f z 1 : ℂ) - I * (fderiv ℝ f z I : ℂ) =
      (fderiv ℝ g z 1 : ℂ) - I * (fderiv ℝ g z I : ℂ)) :
    fderiv ℝ f z = fderiv ℝ g z := by
  have h1 : fderiv ℝ f z 1 = fderiv ℝ g z 1 := by
    have := congr_arg Complex.re hq
    simpa using this
  have hI : fderiv ℝ f z I = fderiv ℝ g z I := by
    have := congr_arg Complex.im hq
    simpa using this
  ext v
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hI]

/-- Interior `M / R` estimate for the genuine complex gradient of a real harmonic function. -/
theorem norm_complexGradient_le {h : ℂ → ℝ} {a : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball a R))
    (hb : ∀ z ∈ ball a R, |h z| ≤ M) :
    ‖(fderiv ℝ h a 1 : ℂ) - I * (fderiv ℝ h a I : ℂ)‖ ≤ 8 * M / R := by
  obtain ⟨F, hF, hre, hbound⟩ := exists_completion_deriv_bound hR hM hh hb
  rw [← deriv_eq_complexGradient hR hF hre]
  exact hbound

/-- Near an isolated puncture, boundedness of a harmonic function makes `z` times its complex
gradient uniformly bounded.  This is the scale-invariant form used by the removable-singularity
argument. -/
theorem norm_mul_complexGradient_le {h : ℂ → ℝ} {R M : ℝ}
    (_hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M)
    {z : ℂ} (hz : z ∈ ball 0 (R / 2) \ {0}) :
    ‖z * ((fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ))‖ ≤ 16 * M := by
  have hz0 : z ≠ 0 := hz.2
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzR : ‖z‖ < R / 2 := by simpa [mem_ball_zero_iff] using hz.1
  have hsub : ball z (‖z‖ / 2) ⊆ ball 0 R \ {0} := by
    intro w hw
    have hwz : ‖w - z‖ < ‖z‖ / 2 := by
      simpa [mem_ball, Complex.dist_eq] using hw
    have hwnorm : ‖w‖ < R := by
      calc
        ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < ‖z‖ / 2 + ‖z‖ := by gcongr
        _ < R := by linarith
    refine ⟨by simpa [mem_ball_zero_iff], ?_⟩
    intro hw0
    subst w
    have hbad : ‖z‖ < ‖z‖ / 2 := by simpa only [zero_sub, norm_neg] using hwz
    exact not_lt_of_ge (by linarith : ‖z‖ / 2 ≤ ‖z‖) hbad
  have hlocal := norm_complexGradient_le (h := h) (a := z) (R := ‖z‖ / 2) (M := M)
    (by positivity) hM (hh.mono hsub) (fun w hw ↦ hb w (hsub hw))
  rw [norm_mul]
  calc
    ‖z‖ * ‖(fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ)‖
        ≤ ‖z‖ * (8 * M / (‖z‖ / 2)) :=
          mul_le_mul_of_nonneg_left hlocal (norm_nonneg z)
    _ = 16 * M := by field_simp; ring

/-- The scaled complex gradient `z (hₓ - i hᵧ)` of a bounded harmonic function extends
holomorphically across the puncture.  The remaining step for F2 is to prove that the value of this
extension at zero vanishes; that excludes the logarithmic mode. -/
theorem exists_scaledGradient_extension {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 (R / 2)) ∧
      ∀ z ∈ ball 0 (R / 2) \ {0},
        G z = z * ((fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ)) := by
  let q : ℂ → ℂ := fun z ↦
    (fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ)
  let g : ℂ → ℂ := fun z ↦ z * q z
  have hhalf : 0 < R / 2 := by positivity
  have hsmall : ball (0 : ℂ) (R / 2) \ {0} ⊆ ball 0 R \ {0} := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have hzlt : ‖z‖ < R / 2 := by simpa [mem_ball_zero_iff] using hz.1
    rw [mem_ball_zero_iff]
    linarith
  have hqdiff : DifferentiableOn ℂ q (ball 0 (R / 2) \ {0}) := by
    intro z hz
    exact (HarmonicAt.differentiableAt_complex_partial (hh z (hsmall hz))).differentiableWithinAt
  have hgdiff : DifferentiableOn ℂ g (ball 0 (R / 2) \ {0}) := by
    exact differentiableOn_id.mul hqdiff
  have hgbdd : BddAbove (norm ∘ g '' (ball 0 (R / 2) \ {0})) := by
    refine ⟨16 * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact norm_mul_complexGradient_le hR hM hh hb hz
  let G : ℂ → ℂ := Function.update g 0 (limUnder (𝓝[≠] 0) g)
  have hGdiff : DifferentiableOn ℂ G (ball 0 (R / 2)) := by
    exact Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds 0 hhalf) hgdiff hgbdd
  refine ⟨G, hGdiff.analyticOnNhd isOpen_ball, ?_⟩
  intro z hz
  rw [show G z = g z by exact Function.update_of_ne hz.2 _ _]

/-- Boundedness of `h` forces the real part of the logarithmic residue to vanish.  Here `G` is
any holomorphic extension of `z (hₓ - i hᵧ)` furnished by
`exists_scaledGradient_extension`. -/
theorem scaledGradient_extension_re_zero {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 (R / 2)))
    (hGeq : ∀ z ∈ ball 0 (R / 2) \ {0},
      G z = z * ((fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ))) :
    (G 0).re = 0 := by
  let φ : ℝ → ℝ := fun t ↦ h (t : ℂ)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ h (t : ℂ) 1
  let ψ : ℝ → ℝ := fun t ↦ (G (t : ℂ)).re
  have hhalf : 0 < R / 2 := by positivity
  have hderiv : ∀ t ∈ Ioo 0 (R / 2), HasDerivAt φ (φ' t) t := by
    intro t ht
    have hmem : (t : ℂ) ∈ ball 0 R \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact ht.2.trans (half_lt_self hR)
      · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ht.1.ne'
    have hd : DifferentiableAt ℝ h (t : ℂ) :=
      (hh (t : ℂ) hmem).1.differentiableAt two_ne_zero
    change HasDerivAt (h ∘ Complex.ofReal) (fderiv ℝ h (t : ℂ) 1) t
    exact hd.hasFDerivAt.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  have hbound : ∀ t ∈ Ioo 0 (R / 2), |φ t| ≤ M := by
    intro t ht
    apply hb (t : ℂ)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans (half_lt_self hR)
    · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ht.1.ne'
  have hscaled : ∀ t ∈ Ioo 0 (R / 2), ψ t = t * φ' t := by
    intro t ht
    have hmem : (t : ℂ) ∈ ball 0 (R / 2) \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
        exact ht.2
      · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ht.1.ne'
    dsimp only [ψ]
    rw [hGeq (t : ℂ) hmem]
    simp [φ', mul_re]
  have hψ : ContinuousAt ψ 0 := by
    have hGa : ContinuousAt G 0 := (hG 0 (mem_ball_self hhalf)).continuousAt
    have hcomp : ContinuousAt (G ∘ Complex.ofReal) 0 :=
      hGa.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
    simpa [ψ, Function.comp_def] using Complex.continuous_re.continuousAt.comp hcomp
  have hz := scaled_deriv_at_zero_eq_zero (φ := φ) (φ' := φ') (ψ := ψ)
    hhalf hM.le hderiv hbound hscaled hψ
  simpa [ψ] using hz

/-- Elementary real-linear identity relating the derivative along an angular vector `z * I` to
the imaginary part of the complex gradient. -/
theorem realLinear_apply_mul_I (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L (z * I) = -(z * ((L 1 : ℂ) - I * (L I : ℂ))).im := by
  have hzI : z * I = (-z.im) • (1 : ℂ) + z.re • I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  rw [hzI, map_add, map_smul, map_smul]
  simp [mul_im]

/-- Periodicity of the bounded harmonic function forces the imaginary part of the logarithmic
residue to vanish. -/
theorem scaledGradient_extension_im_zero {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (_hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 (R / 2)))
    (hGeq : ∀ z ∈ ball 0 (R / 2) \ {0},
      G z = z * ((fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ))) :
    (G 0).im = 0 := by
  let r : ℝ := R / 4
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hrhalf : r < R / 2 := by dsimp [r]; linarith
  have hrR : r < R := hrhalf.trans (half_lt_self hR)
  let curve : ℝ → ℝ := fun θ ↦ h (circleMap 0 r θ)
  have hcircle_mem (θ : ℝ) : circleMap 0 r θ ∈ ball 0 R \ {0} := by
    refine ⟨circleMap_mem_ball_of_lt hr0 hrR θ, ?_⟩
    exact ne_of_mem_sphere (circleMap_mem_sphere 0 hr0.le θ) hr0.ne'
  have hcircle_half (θ : ℝ) : circleMap 0 r θ ∈ ball 0 (R / 2) \ {0} := by
    refine ⟨circleMap_mem_ball_of_lt hr0 hrhalf θ, ?_⟩
    exact ne_of_mem_sphere (circleMap_mem_sphere 0 hr0.le θ) hr0.ne'
  have hcurve_deriv (θ : ℝ) :
      HasDerivAt curve (-(G (circleMap 0 r θ)).im) θ := by
    have hd : DifferentiableAt ℝ h (circleMap 0 r θ) :=
      (hh _ (hcircle_mem θ)).1.differentiableAt two_ne_zero
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)
    rw [realLinear_apply_mul_I, ← hGeq _ (hcircle_half θ)] at hcomp
    exact hcomp
  have hGcircle : Continuous (fun θ : ℝ ↦ G (circleMap 0 r θ)) := by
    have hGcont : ContinuousOn G (ball 0 (R / 2)) := hG.continuousOn
    exact hGcont.comp_continuous (differentiable_circleMap 0 r).continuous
      (circleMap_mem_ball_of_lt hr0 hrhalf)
  have himcont : Continuous (fun θ : ℝ ↦ -(G (circleMap 0 r θ)).im) :=
    (Complex.continuous_im.comp hGcircle).neg
  have hperiod := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hcurve_deriv θ) (himcont.intervalIntegrable 0 (2 * π))
  have hend : curve (2 * π) = curve 0 := by simp [curve, circleMap]
  rw [hend, sub_self] at hperiod
  have himzero : ∫ θ in (0 : ℝ)..2 * π, (G (circleMap 0 r θ)).im = 0 := by
    rw [intervalIntegral.integral_neg] at hperiod
    exact neg_eq_zero.mp hperiod
  have hclosed : closedBall (0 : ℂ) r ⊆ ball 0 (R / 2) :=
    closedBall_subset_ball hrhalf
  have hGdc : DiffContOnCl ℂ G (ball 0 r) :=
    hG.differentiableOn.diffContOnCl_ball hclosed
  have hmean := circleIntegral_eq_two_pi_mul_center hr0 hGdc
  have himcomm := Complex.imCLM.intervalIntegral_comp_comm
    (hGcircle.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
  simp only [Complex.imCLM_apply] at himcomm
  have hmeanIm := congr_arg Complex.im hmean
  rw [← himcomm, himzero] at hmeanIm
  norm_num [mul_im] at hmeanIm
  nlinarith [Real.pi_pos]

/-- Both components of the possible logarithmic residue vanish. -/
theorem scaledGradient_extension_zero {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 (R / 2)))
    (hGeq : ∀ z ∈ ball 0 (R / 2) \ {0},
      G z = z * ((fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ))) :
    G 0 = 0 := by
  apply Complex.ext
  · exact scaledGradient_extension_re_zero hR hM hh hb hG hGeq
  · exact scaledGradient_extension_im_zero hR hM hh hb hG hGeq

/-- A value bound on a harmonic function is enough to extend its genuine complex gradient
holomorphically across an isolated puncture. -/
theorem exists_complexGradient_extension {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 (R / 2)) ∧
      ∀ z ∈ ball 0 (R / 2) \ {0},
        Q z = (fderiv ℝ h z 1 : ℂ) - I * (fderiv ℝ h z I : ℂ) := by
  obtain ⟨G, hG, hGeq⟩ := exists_scaledGradient_extension hR hM hh hb
  have hG0 : G 0 = 0 := scaledGradient_extension_zero hR hM hh hb hG hGeq
  let Q : ℂ → ℂ := dslope G 0
  have hQdiff : DifferentiableOn ℂ Q (ball 0 (R / 2)) := by
    change DifferentiableOn ℂ (dslope G 0) (ball 0 (R / 2))
    rw [Complex.differentiableOn_dslope (ball_mem_nhds 0 (by positivity))]
    exact hG.differentiableOn
  refine ⟨Q, hQdiff.analyticOnNhd isOpen_ball, ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  change dslope G 0 z = _
  rw [dslope_of_ne _ hz0, slope_def_module, sub_zero, hG0, sub_zero, hGeq z hz]
  simp [smul_eq_mul, hz0]

/-- **Removal of a bounded harmonic singularity.** A bounded real harmonic function on a
punctured disk extends harmonically across the puncture (on the concentric half-radius disk). -/
theorem exists_harmonic_extension {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball 0 (R / 2)) ∧
      (ball 0 (R / 2) \ {0}).EqOn H h := by
  obtain ⟨Q, hQanalytic, hQeq⟩ := exists_complexGradient_extension hR hM hh hb
  have hQdiff : DifferentiableOn ℂ Q (ball 0 (R / 2)) := hQanalytic.differentiableOn
  obtain ⟨F, hF⟩ := hQdiff.isExactOn_ball.with_val_at 0 0
  have hFdiff : DifferentiableOn ℂ F (ball 0 (R / 2)) := fun z hz ↦
    (hF.2 z hz).differentiableAt.differentiableWithinAt
  have hFanalytic : AnalyticOnNhd ℂ F (ball 0 (R / 2)) :=
    hFdiff.analyticOnNhd isOpen_ball
  let H0 : ℂ → ℝ := fun z ↦ (F z).re
  let s : Set ℂ := ball 0 (R / 2) \ {0}
  have hsopen : IsOpen s := isOpen_ball.sdiff isClosed_singleton
  have hspre : IsPreconnected s :=
    (isPathConnected_puncturedBall (by positivity)).isConnected.isPreconnected
  have hH0diff : DifferentiableOn ℝ H0 s := by
    intro z hz
    change z ∈ ball 0 (R / 2) \ {0} at hz
    exact ((Complex.reCLM.differentiableAt : DifferentiableAt ℝ Complex.reCLM (F z)).comp z
      ((hFanalytic z hz.1).differentiableAt.restrictScalars (𝕜 := ℝ) (𝕜' := ℂ))).differentiableWithinAt
  have hhdiff : DifferentiableOn ℝ h s := by
    intro z hz
    change z ∈ ball 0 (R / 2) \ {0} at hz
    have hzR : z ∈ ball 0 R := by
      have hzhalf : ‖z‖ < R / 2 := by simpa [mem_ball_zero_iff] using hz.1
      rw [mem_ball_zero_iff]
      exact hzhalf.trans (half_lt_self hR)
    exact ((hh z ⟨hzR, hz.2⟩).1.differentiableAt two_ne_zero).differentiableWithinAt
  have hfderiv : ∀ z ∈ s, fderiv ℝ H0 z = fderiv ℝ h z := by
    intro z hz
    have hFd := hF.2 z hz.1
    have hgrad := deriv_eq_complexGradient_realPart hFd.differentiableAt
    rw [hFd.deriv, hQeq z hz] at hgrad
    exact fderiv_eq_of_complexGradient_eq
      (hH0diff.differentiableAt (hsopen.mem_nhds hz))
      (hhdiff.differentiableAt (hsopen.mem_nhds hz)) hgrad.symm
  obtain ⟨a, ha⟩ := hsopen.exists_eq_add_of_fderiv_eq hspre hH0diff hhdiff hfderiv
  let H : ℂ → ℝ := fun z ↦ H0 z - a
  have hHharm : HarmonicOnNhd H (ball 0 (R / 2)) := by
    intro z hz
    exact (hFanalytic z hz).harmonicAt_re.sub (harmonicAt_const a)
  refine ⟨H, hHharm, ?_⟩
  intro z hz
  have haz := ha hz
  dsimp [H]
  linarith

/-- Full-radius form of removal of a bounded harmonic singularity.  The local extension is used
near zero and the original function away from zero; they agree on their punctured overlap. -/
theorem exists_harmonic_extension_full {h : ℂ → ℝ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hh : HarmonicOnNhd h (ball 0 R \ {0}))
    (hb : ∀ z ∈ ball 0 R \ {0}, |h z| ≤ M) :
    ∃ H : ℂ → ℝ, HarmonicOnNhd H (ball 0 R) ∧
      (ball 0 R \ {0}).EqOn H h := by
  obtain ⟨Hloc, hHloc, hHlocEq⟩ := exists_harmonic_extension hR hM hh hb
  let H : ℂ → ℝ := Function.update h 0 (Hloc 0)
  have hhalf : 0 < R / 2 := by positivity
  have hH_eq_loc : H =ᶠ[𝓝 (0 : ℂ)] Hloc := by
    apply Filter.eventually_of_mem (ball_mem_nhds 0 hhalf)
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      simp [H]
    · rw [show H z = h z by exact Function.update_of_ne hz0 _ _]
      exact (hHlocEq ⟨hz, hz0⟩).symm
  have hHharm : HarmonicOnNhd H (ball 0 R) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact (harmonicAt_congr_nhds hH_eq_loc).mpr (hHloc 0 (mem_ball_self hhalf))
    · have hH_eq_h : H =ᶠ[𝓝 z] h := by
        exact eventuallyEq_of_mem (isOpen_ne.mem_nhds hz0)
          (fun w hw ↦ Function.update_of_ne hw _ _)
      exact (harmonicAt_congr_nhds hH_eq_h).mpr (hh z ⟨hz, hz0⟩)
  refine ⟨H, hHharm, ?_⟩
  intro z hz
  exact Function.update_of_ne hz.2 _ _

end SteklovLean.HarmonicInteriorGradientEstimate

section AxiomCheck

open SteklovLean.HarmonicInteriorGradientEstimate

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.scaled_deriv_at_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaled_deriv_at_zero_eq_zero

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.exists_completion_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_completion_deriv_bound

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.deriv_eq_complexGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deriv_eq_complexGradient

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.norm_complexGradient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_complexGradient_le

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.norm_mul_complexGradient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_mul_complexGradient_le

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.exists_scaledGradient_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_scaledGradient_extension

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.scaledGradient_extension_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaledGradient_extension_zero

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.exists_complexGradient_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_complexGradient_extension

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.isPathConnected_puncturedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isPathConnected_puncturedBall

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.exists_harmonic_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_harmonic_extension

/-- info: 'SteklovLean.HarmonicInteriorGradientEstimate.exists_harmonic_extension_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_harmonic_extension_full

end AxiomCheck
