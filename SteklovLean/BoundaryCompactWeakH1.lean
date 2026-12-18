module

public import SteklovLean.BoundaryH1WeakGraph
public import SteklovLean.BoundaryWeakPeriodization

@[expose] public section

/-! # Uniform circle H1 reconstruction from a compactly localized weak pair -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.BoundaryCompactWeakH1
open WeakDeriv BoundaryCircle BoundaryRealL2 BoundaryLinePeriodization
open FiniteCircleSobolevSynthesis

private theorem norm_toLp_sq {v : ℝ → ℝ} (hv : MemLp v 2 volume) :
    ‖hv.toLp v‖^2 = ∫ t, (v t)^2 := by
  rw [Lp.norm_toLp, MS.eLpNorm_toReal_sq hv]

private theorem integral_mul_sq_le {w v : ℝ → ℝ} {B : ℝ}
    (hv : MemLp v 2 volume) (hwv : MemLp (fun t ↦ w t * v t) 2 volume)
    (hb : ∀ t, |w t| ≤ B) :
    (∫ t, (w t * v t)^2) ≤ B^2 * ∫ t, (v t)^2 := by
  rw [← integral_const_mul]
  apply integral_mono hwv.integrable_sq (hv.integrable_sq.const_mul _)
  intro t
  dsimp only
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((hb t).trans (le_abs_self _))) (sq_nonneg _)

/-- A smooth compact weight converts any global L2 weak pair into actual
circle H1, with one norm constant chosen before both fields. The angular
scale factor in the derivative and the true periodization norm are retained. -/
theorem exists_bound (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {scale : ℝ} (hs : 0 < scale)
    (hwindow : tsupport w ⊆ Ioc (-scale * Real.pi) (scale * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u v : ℝ → ℝ), MemLp u 2 volume → MemLp v 2 volume →
      HasWeakLineDerivAtOnLocallyL2 volume u v 1 univ →
      ∃ f : ConjugateSymmetricFiniteHs Unit 1,
        ((circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f : AddCircle (2 * Real.pi) → ℝ)
          =ᵐ[CircleMeasure] fun θ ↦ w (parameter scale θ) * u (parameter scale θ)) ∧
        ((BoundaryH1WeakGraph.derivative f : AddCircle (2 * Real.pi) → ℝ)
          =ᵐ[CircleMeasure] fun θ ↦ scale *
            (w (parameter scale θ) * v (parameter scale θ) +
              u (parameter scale θ) * deriv w (parameter scale θ))) ∧
        ‖f‖^2 ≤ B * ((∫ t, (u t)^2) + ∫ t, (v t)^2) := by
  have hd : ContDiff ℝ ∞ (deriv w) := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      (hw.fderiv_right (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℝ))
  have hdc : HasCompactSupport (deriv w) := hc.deriv
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hw.continuous
  obtain ⟨D, hD⟩ := hdc.exists_bound_of_continuous hd.continuous
  let C := A^2 + D^2
  have hC : 0 ≤ C := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let L := periodize hs
  refine ⟨‖L‖^2 * (1 + 2 * scale^2) * C, by positivity, ?_⟩
  intro u v hu hv huv
  let q := fun t ↦ w t * u t
  let d := fun t ↦ w t * v t + u t * deriv w t
  have hwL : MemLp w ∞ (volume : Measure ℝ) := hw.continuous.memLp_of_hasCompactSupport hc
  have hdL : MemLp (deriv w) ∞ (volume : Measure ℝ) := hd.continuous.memLp_of_hasCompactSupport hdc
  have hq : MemLp q 2 volume := hwL.fun_mul hu
  have hleft : MemLp (fun t ↦ w t * v t) 2 volume := hwL.fun_mul hv
  have hright : MemLp (fun t ↦ u t * deriv w t) 2 volume := by
    simpa only [mul_comm] using hdL.fun_mul hu
  have hdmem : MemLp d 2 volume := hleft.add hright
  have hqS : tsupport q ⊆ tsupport w := tsupport_mul_subset_left
  have hdS : tsupport d ⊆ tsupport w := (tsupport_add _ _).trans
    (union_subset tsupport_mul_subset_left (tsupport_mul_subset_right.trans tsupport_deriv_subset))
  have hweak : HasWeakLineDerivAt volume q d 1 := by
    intro φ hφ hφc
    simpa only [q, d, fderiv_apply_one_eq_deriv] using
      (huv.mul_smooth_locallyL2 hw).1 φ hφ hφc (subset_univ _)
  let F := L (hq.toLp q)
  let G := scale • L (hdmem.toLp d)
  have hF : (F : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale :=
    periodize_coe_ae hs _ hq.coeFn_toLp
  have hG : (G : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ scale * d (parameter scale θ) := by
    filter_upwards [Lp.coeFn_smul scale (L (hdmem.toLp d)),
      periodize_coe_ae hs _ hdmem.coeFn_toLp] with θ hθ hdθ
    exact hθ.trans (congrArg (fun x : ℝ ↦ scale * x) hdθ)
  have hcircle := BoundaryWeakPeriodization.weakAngular_of_weakLine hq hdmem hweak
    (hc.of_isClosed_subset (isClosed_tsupport q) hqS)
    (hc.of_isClosed_subset (isClosed_tsupport d) hdS) hs
    (fun t ht ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hwindow (hqS h))))
    (fun t ht ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hwindow (hdS h)))) hF hG
  obtain ⟨f, hf, _⟩ := BoundaryH1WeakGraph.exists_unique_of_weak F G hcircle
  refine ⟨f, by rw [hf.1]; exact hF, by rw [hf.2]; exact hG, ?_⟩
  have hqbound : (∫ t, (q t)^2) ≤ C * ((∫ t, (u t)^2) + ∫ t, (v t)^2) := by
    have H := integral_mul_sq_le hu hq (fun t ↦ by simpa only [Real.norm_eq_abs] using hA t)
    have hnU : 0 ≤ ∫ t, (u t)^2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnV : 0 ≤ ∫ t, (v t)^2 := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C]
    nlinarith [mul_nonneg (sq_nonneg D) hnU,
      mul_nonneg (sq_nonneg A) hnV, mul_nonneg (sq_nonneg D) hnV]
  have hdbound : (∫ t, (d t)^2) ≤ 2 * C * ((∫ t, (u t)^2) + ∫ t, (v t)^2) := by
    have hl := integral_mul_sq_le hv hleft (fun t ↦ by simpa only [Real.norm_eq_abs] using hA t)
    have hr : (∫ t, (u t * deriv w t)^2) ≤ D^2 * ∫ t, (u t)^2 := by
      simpa only [mul_comm] using integral_mul_sq_le hu (hdL.fun_mul hu)
        (fun t ↦ by simpa only [Real.norm_eq_abs] using hD t)
    have he := integral_mono hdmem.integrable_sq
      ((hleft.integrable_sq.add hright.integrable_sq).const_mul 2)
      (show ∀ t, (d t)^2 ≤ 2 * ((w t * v t)^2 + (u t * deriv w t)^2) from fun t ↦ by
        dsimp only [d]
        nlinarith [sq_nonneg (w t * v t - u t * deriv w t)])
    simp only [Pi.add_apply] at he
    rw [integral_const_mul, integral_add hleft.integrable_sq hright.integrable_sq] at he
    have hnU : 0 ≤ ∫ t, (u t)^2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnV : 0 ≤ ∫ t, (v t)^2 := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C]
    nlinarith [mul_nonneg (sq_nonneg A) hnU, mul_nonneg (sq_nonneg D) hnV]
  have hFn : ‖F‖^2 ≤ ‖L‖^2 * (∫ t, (q t)^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (hq.toLp q)) 2
    simpa only [mul_pow, norm_toLp_sq] using h
  have hGn : ‖G‖^2 ≤ scale^2 * ‖L‖^2 * (∫ t, (d t)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (hdmem.toLp d)) 2) (sq_nonneg scale)
    simpa only [G, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_toLp_sq, mul_assoc] using h
  rw [BoundaryH1WeakGraph.norm_sq, hf.1, hf.2]
  calc
    _ ≤ ‖L‖^2 * (∫ t, (q t)^2) + scale^2 * ‖L‖^2 * (∫ t, (d t)^2) := add_le_add hFn hGn
    _ ≤ ‖L‖^2 * (C * ((∫ t, (u t)^2) + ∫ t, (v t)^2)) +
        scale^2 * ‖L‖^2 * (2 * C * ((∫ t, (u t)^2) + ∫ t, (v t)^2)) := by gcongr
    _ = _ := by ring

end SteklovLean.BoundaryCompactWeakH1

/-- info: 'SteklovLean.BoundaryCompactWeakH1.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCompactWeakH1.exists_bound
