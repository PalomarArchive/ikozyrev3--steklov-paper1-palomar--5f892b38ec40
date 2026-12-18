module

public import SteklovLean.CompactParameterJets

@[expose] public section

/-! Fixed-support smooth dilation families with TRUE uniformly vanishing spatial jets. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology SchwartzMap
namespace SteklovLean.FixedSupportDilation
open CompactParameterJets

def family (χ f : ℂ → ℂ) (p : ℝ × ℂ) : ℂ := χ p.2 * f (p.1 • p.2)

theorem smooth_family {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (family χ f) :=
  (hχ.comp contDiff_snd).mul (hf.comp (contDiff_fst.smul contDiff_snd))

theorem support_slice (χ f : ℂ → ℂ) (t : ℝ) :
    tsupport (fun z : ℂ ↦ family χ f (t,z)) ⊆ tsupport χ :=
  tsupport_mul_subset_left

/-- The actual coefficient and its first two true spatial directional
 derivatives vanish uniformly on the WHOLE plane as t tends to zero. -/
theorem uniform_global_jets {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport χ) (hf0 : f 0=0) (v : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z : ℂ,
      ‖family χ f (t,z)‖ < ε ∧
      ‖fderiv ℝ (fun y : ℂ ↦ family χ f (t,y)) z v‖ < ε ∧
      ‖fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun a : ℂ ↦ family χ f (t,a)) y v) z v‖ < ε := by
  have hz : ∀ z : ℂ, family χ f (0,z)=0 := by intro z; simp [family,hf0]
  have he := uniform_two_jets (smooth_family hχ hf) hz hc v hε
  filter_upwards [he] with t ht z
  by_cases hzK : z ∈ tsupport χ
  · exact ht z hzK
  · have hzs : z ∉ tsupport (fun y : ℂ ↦ family χ f (t,y)) :=
      fun hs ↦ hzK (support_slice χ f t hs)
    have hzd : z ∉ tsupport (fun y : ℂ ↦ fderiv ℝ (fun a : ℂ ↦ family χ f (t,a)) y v) :=
      fun hs ↦ hzs ((tsupport_fderiv_apply_subset ℝ v) hs)
    have h0 : family χ f (t,z)=0 := image_eq_zero_of_notMem_tsupport (f := fun y : ℂ ↦ family χ f (t,y)) hzs
    have h1 : fderiv ℝ (fun y : ℂ ↦ family χ f (t,y)) z v=0 := by
      rw [fderiv_of_notMem_tsupport ℝ hzs]; rfl
    have h2 : fderiv ℝ (fun y : ℂ ↦ fderiv ℝ (fun a : ℂ ↦ family χ f (t,a)) y v) z v=0 := by
      rw [fderiv_of_notMem_tsupport ℝ hzd]; rfl
    simpa only [h0,h1,h2,norm_zero] using And.intro hε (And.intro hε hε)

/-- Every member is an actual smooth compact coefficient with the SAME
fixed support bound. This precedes any quantitative solver input. -/
def schwartz (χ f : ℂ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (t : ℝ) : 𝓢(ℂ,ℂ) :=
  (hc.mul_right (f' := fun z : ℂ ↦ f (t • z))).toSchwartzMap
    ((hχ).mul (hf.comp ((contDiff_id : ContDiff ℝ ∞ (fun z : ℂ ↦ z)).const_smul t)))

@[simp] theorem schwartz_apply (χ f : ℂ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (t : ℝ) (z : ℂ) :
    schwartz χ f hχ hf hc t z = family χ f (t,z) := rfl

/-- Near zero where χ=1, dilation preserves EXACT original coefficient values. -/
theorem agrees_near_zero {χ f : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport χ) (hone : χ =ᶠ[𝓝 0] (fun _ ↦ (1:ℂ))) (t : ℝ) :
    (schwartz χ f hχ hf hc t : ℂ → ℂ) =ᶠ[𝓝 0] (fun z ↦ f (t • z)) := by
  filter_upwards [hone] with z hz
  simp only [schwartz_apply,family,hz,one_mul]
end SteklovLean.FixedSupportDilation
/-- info: 'SteklovLean.FixedSupportDilation.smooth_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedSupportDilation.smooth_family
/-- info: 'SteklovLean.FixedSupportDilation.uniform_global_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedSupportDilation.uniform_global_jets
/-- info: 'SteklovLean.FixedSupportDilation.agrees_near_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedSupportDilation.agrees_near_zero
