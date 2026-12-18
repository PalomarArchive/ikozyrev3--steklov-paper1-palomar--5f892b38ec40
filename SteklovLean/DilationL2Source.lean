module

public import SteklovLean.CompactSupportL2Bounds
public import SteklovLean.BeltramiNormalizedH2Resolvent

@[expose] public section

/-! Same fixed-support dilation has small true L2 source and positive affine threshold. -/
noncomputable section
open Set Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology Laplacian LineDeriv
namespace SteklovLean.DilationL2Source
open FixedSupportDilation DilationCoefficientSeminorms CompactSupportL2Bounds
open BeltramiH2ProductDerivative BeltramiH2Multiplication BeltramiH2Bessel

/-- The SAME coefficient and its TRUE classical Laplacian tend to zero in L2. -/
theorem tendsto_source_norms {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) :
    Tendsto (fun t ↦ ‖(schwartz χ f hχ hf hc t).toLp 2 volume‖) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t ↦ ‖(Δ (schwartz χ f hχ hf hc t) : 𝓢(ℂ,ℂ)).toLp 2 volume‖) (𝓝 0) (𝓝 0) := by
  have hs (t : ℝ) : tsupport (schwartz χ f hχ hf hc t : ℂ → ℂ) ⊆ tsupport χ := support_slice χ f t
  obtain ⟨h0,_,h11⟩ := tendsto_sizes hχ hf hc hf0 1
  obtain ⟨_,_,hII⟩ := tendsto_sizes hχ hf hc hf0 Complex.I
  have hb0 : Tendsto (fun t ↦ size (schwartz χ f hχ hf hc t) * supportConstant (tsupport χ) hc)
      (𝓝 0) (𝓝 0) := by simpa using h0.mul_const (supportConstant (tsupport χ) hc)
  have hbD : Tendsto (fun t ↦
      (size (∂_{(1:ℂ)} (∂_{(1:ℂ)} (schwartz χ f hχ hf hc t))) +
        size (∂_{Complex.I} (∂_{Complex.I} (schwartz χ f hχ hf hc t)))) *
          supportConstant (tsupport χ) hc) (𝓝 0) (𝓝 0) := by
    simpa using (h11.add hII).mul_const (supportConstant (tsupport χ) hc)
  exact ⟨squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_le_size hc _ (hs t)) hb0,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ laplace_norm_le_sizes hc _ (hs t)) hbD⟩

def affineEstimate (m : 𝓢(ℂ,ℂ)) : ℝ :=
  2 * BeltramiH2PointwiseControl.embeddingConstant *
    ((‖m.toLp 2 volume‖ + factor * ‖(Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume‖) / (1-bound m))

/-- The actual FULL norm threshold for the positive-affine theorem tends to zero. -/
theorem tendsto_affineEstimate {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) :
    Tendsto (fun t ↦ affineEstimate (schwartz χ f hχ hf hc t)) (𝓝 0) (𝓝 0) := by
  obtain ⟨h0,hD⟩ := tendsto_source_norms hχ hf hc hf0
  have hn := h0.add (hD.const_mul factor)
  have hd : Tendsto (fun t : ℝ ↦ (1:ℝ)-bound (schwartz χ f hχ hf hc t))
      (𝓝 0) (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub (tendsto_bound hχ hf hc hf0)
  have hr := hn.div hd (by norm_num : (1:ℝ)-0 ≠ 0)
  simpa [affineEstimate] using hr.const_mul (2*BeltramiH2PointwiseControl.embeddingConstant)

/-- ACTUAL positive small scale simultaneously closes contraction AND the
positive-affine threshold of the SAME normalized solver family. -/
theorem exists_good_scale {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hf0 : f 0=0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t : ℝ, 0 < t ∧ t < ρ ∧ bound (schwartz χ f hχ hf hc t) < 1 ∧
      affineEstimate (schwartz χ f hχ hf hc t) < 1 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      (bound (schwartz χ f hχ hf hc t)<1 ∧ affineEstimate (schwartz χ f hχ hf hc t)<1) ∧ t<ρ :=
    (((tendsto_bound hχ hf hc hf0).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).and
      ((tendsto_affineEstimate hχ hf hc hf0).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)))).and
        (Iio_mem_nhds hρ)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have hn : ‖(r/2 : ℝ)‖ < r := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have ht := hs (by simpa only [Metric.mem_ball,dist_zero_right] using hn)
  exact ⟨r/2,by positivity,ht.2,ht.1.1,ht.1.2⟩
end SteklovLean.DilationL2Source
/-- info: 'SteklovLean.DilationL2Source.tendsto_source_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationL2Source.tendsto_source_norms
/-- info: 'SteklovLean.DilationL2Source.tendsto_affineEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationL2Source.tendsto_affineEstimate
/-- info: 'SteklovLean.DilationL2Source.exists_good_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DilationL2Source.exists_good_scale
