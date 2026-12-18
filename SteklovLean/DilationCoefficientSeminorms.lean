module

public import SteklovLean.FixedSupportDilation
public import SteklovLean.BeltramiH2Multiplication

@[expose] public section

/-! Actual dilation coefficient seminorms tend to zero, including H2 multiplier bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology SchwartzMap LineDeriv
namespace SteklovLean.DilationCoefficientSeminorms
open FixedSupportDilation BeltramiH2ProductDerivative BeltramiH2Multiplication

theorem size_le (m : 𝓢(ℂ,ℂ)) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z : ℂ, ‖m z‖ ≤ ε) :
    size m ≤ ε := by
  apply SchwartzMap.seminorm_le_bound ℂ 0 0 m hε
  intro z
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h z

theorem tendsto_zero_of_small {a : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 0, a t ≤ ε) :
    Tendsto a (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsmall (ε/2) (by positivity)] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ha t)]
  linarith

/-- Actual zero-, first- and second-direction Schwartz seminorms all tend to
zero for the SAME fixed-support family. No coefficient jet bounds are assumed. -/
theorem tendsto_sizes {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) (v : ℂ) :
    Tendsto (fun t ↦ size (schwartz χ f hχ hf hc t)) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t ↦ size (∂_{v} (schwartz χ f hχ hf hc t))) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t ↦ size (∂_{v} (∂_{v} (schwartz χ f hχ hf hc t)))) (𝓝 0) (𝓝 0) := by
  have hs (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝 0,
      size (schwartz χ f hχ hf hc t) ≤ ε ∧
      size (∂_{v} (schwartz χ f hχ hf hc t)) ≤ ε ∧
      size (∂_{v} (∂_{v} (schwartz χ f hχ hf hc t))) ≤ ε := by
    filter_upwards [uniform_global_jets hχ hf hc hf0 v hε] with t ht
    have hslice : (schwartz χ f hχ hf hc t : ℂ → ℂ) = fun z ↦ family χ f (t,z) := rfl
    have hD : ((∂_{v} (schwartz χ f hχ hf hc t) : 𝓢(ℂ,ℂ)) : ℂ → ℂ) =
        fun z ↦ fderiv ℝ (fun y : ℂ ↦ family χ f (t,y)) z v := by
      funext z
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,hslice]
    refine ⟨size_le _ hε.le (fun z ↦ (ht z).1.le),?_,?_⟩
    · apply size_le _ hε.le
      intro z
      rw [hD]
      exact (ht z).2.1.le
    · apply size_le _ hε.le
      intro z
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,hD]
      exact (ht z).2.2.le
  refine ⟨tendsto_zero_of_small (fun t ↦ apply_nonneg _ _) (fun ε hε ↦ ?_),
    tendsto_zero_of_small (fun t ↦ apply_nonneg _ _) (fun ε hε ↦ ?_),
    tendsto_zero_of_small (fun t ↦ apply_nonneg _ _) (fun ε hε ↦ ?_)⟩
  · exact (hs ε hε).mono fun _ ht ↦ ht.1
  · exact (hs ε hε).mono fun _ ht ↦ ht.2.1
  · exact (hs ε hε).mono fun _ ht ↦ ht.2.2

/-- The PRECISE multiplier constant used by the H2 resolver tends to zero. -/
theorem tendsto_bound {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) :
    Tendsto (fun t ↦ bound (schwartz χ f hχ hf hc t)) (𝓝 0) (𝓝 0) := by
  obtain ⟨h0,h1,h11⟩ := tendsto_sizes hχ hf hc hf0 1
  obtain ⟨_,hI,hII⟩ := tendsto_sizes hχ hf hc hf0 Complex.I
  have ha := (h11.add (((h1.const_mul 2).mul_const (2*Real.pi*‖(1:ℂ)‖)))).add
    (h0.mul_const ((2*Real.pi)^2*‖(1:ℂ)‖*‖(1:ℂ)‖))
  have hb := (hII.add (((hI.const_mul 2).mul_const (2*Real.pi*‖Complex.I‖)))).add
    (h0.mul_const ((2*Real.pi)^2*‖Complex.I‖*‖Complex.I‖))
  convert h0.add ((ha.add hb).const_mul BeltramiH2Bessel.factor) using 1 <;>
    simp [bound,productConstant,mul_assoc]
/-- Choose an ACTUAL positive arbitrarily small scale meeting any prescribed
positive H2 multiplier threshold. No quantitative bound is assumed. -/
theorem exists_small_scale {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 < q) :
    ∃ t : ℝ, 0 < t ∧ t < ρ ∧ bound (schwartz χ f hχ hf hc t) < q := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, bound (schwartz χ f hχ hf hc t) < q ∧ t < ρ :=
    ((tendsto_bound hχ hf hc hf0).eventually (Iio_mem_nhds hq)).and (Iio_mem_nhds hρ)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have hn : ‖(r/2 : ℝ)‖ < r := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have ht := hs (by simpa only [Metric.mem_ball,dist_zero_right] using hn)
  exact ⟨r/2,by positivity,ht.2,ht.1⟩

end SteklovLean.DilationCoefficientSeminorms
/-- info: 'SteklovLean.DilationCoefficientSeminorms.tendsto_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationCoefficientSeminorms.tendsto_sizes
/-- info: 'SteklovLean.DilationCoefficientSeminorms.tendsto_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationCoefficientSeminorms.tendsto_bound

/-- info: 'SteklovLean.DilationCoefficientSeminorms.exists_small_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationCoefficientSeminorms.exists_small_scale
