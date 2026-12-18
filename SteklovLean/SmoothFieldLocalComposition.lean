module

public import SteklovLean.SmoothFieldFiniteRegularity

@[expose] public section

/-! Smoothness along the zero-time slice and local composition for a
fixed actual solution family. Neither property is supplied as flow data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldLocalComposition
open SmoothFieldFamilyUniqueness SmoothFieldFiniteRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every fixed continuous local solution family of a smooth field is
smooth at all its zero-time initial points. -/
theorem infty_at_zero_slice {f : E → E} {U : Set E} {x₀ : E} {δ : ℝ}
    {α : E × ℝ → E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hδ : 0 < δ)
    (hc : ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ))
    (h0 : ∀ x ∈ ball x₀ δ, α (x, 0) = x)
    (hd : ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
      α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t)
    {x : E} (hx : x ∈ ball x₀ δ) : ContDiffAt ℝ ∞ α (x, (0 : ℝ)) := by
  have hxU : x ∈ U := by simpa only [h0 x hx] using (hd x hx 0 (mem_ball_self hδ)).1
  obtain ⟨r, β, hr, hβ, hn, hβ0, hβd⟩ := exists_infty_at_initial hU hf hxU
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (isOpen_ball.mem_nhds hx) (ball_mem_nhds _ hδ)
  have hW' : ball x r ×ˢ ball (0 : ℝ) r ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
  have heq : α =ᶠ[𝓝 (x, (0 : ℝ))] β := by
    apply eventuallyEq_families ((hf.contDiffAt (hU.mem_nhds hxU)).of_le (by simp))
      (hc.continuousAt hW) (hβ.continuousAt hW') (h0 x hx) (hβ0 x (mem_ball_self hr))
    · filter_upwards [isOpen_ball.mem_nhds hx, ball_mem_nhds x hr] with y hy hy'
      rw [h0 y hy, hβ0 y hy']
    · filter_upwards [hW] with p hp
      exact (hd p.1 hp.1 p.2 hp.2).2
    · filter_upwards [hW'] with p hp
      exact (hβd p.1 hp.1 p.2 hp.2).2
  exact hn.congr_of_eventuallyEq heq

/-- The local flow composition law follows from uniform ODE uniqueness
on a neighborhood in initial state and both times. -/
theorem local_composition {f : E → E} {x₀ : E} {δ : ℝ} {α : E × ℝ → E}
    (hf : ContDiffAt ℝ 1 f x₀) (hδ : 0 < δ)
    (hc : ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ))
    (h0 : ∀ x ∈ ball x₀ δ, α (x, 0) = x)
    (hd : ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) :
    ∀ᶠ p : (E × ℝ) × ℝ in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)),
      α (p.1.1, p.1.2 + p.2) = α (α p.1, p.2) := by
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have ha : ContinuousAt α (x₀, (0 : ℝ)) := hc.continuousAt hW
  have ha0 := h0 x₀ (mem_ball_self hδ)
  have hsum : ContinuousAt (fun p : (E × ℝ) × ℝ => (p.1.1, p.1.2 + p.2))
      ((x₀, (0 : ℝ)), (0 : ℝ)) := by fun_prop
  have hmid : ContinuousAt (fun p : (E × ℝ) × ℝ => (α p.1, p.2))
      ((x₀, (0 : ℝ)), (0 : ℝ)) := (ha.comp (f := fun p : (E × ℝ) × ℝ => p.1) continuousAt_fst).prodMk continuousAt_snd
  have hmid0 : (α (x₀, 0), (0 : ℝ)) = (x₀, 0) := by rw [ha0]
  have hleft : ContinuousAt (fun p : (E × ℝ) × ℝ => α (p.1.1, p.1.2 + p.2))
      ((x₀, (0 : ℝ)), (0 : ℝ)) := by
    have ha' : ContinuousAt α (x₀, (0 : ℝ) + 0) := by simpa only [add_zero] using ha
    exact ha'.comp (f := fun p : (E × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) hsum
  have hright : ContinuousAt (fun p : (E × ℝ) × ℝ => α (α p.1, p.2))
      ((x₀, (0 : ℝ)), (0 : ℝ)) := by
    apply ContinuousAt.comp _ hmid
    simpa only [ha0] using ha
  apply eventuallyEq_families hf hleft hright (by simpa using ha0) (by simpa [ha0] using ha0)
  · have himage : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ)), α p ∈ ball x₀ δ := by
      apply ha.preimage_mem_nhds
      rw [ha0]
      exact ball_mem_nhds _ hδ
    filter_upwards [himage] with p hp
    simp only [add_zero, h0 _ hp]
  · have hs : ∀ᶠ p : (E × ℝ) × ℝ in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)),
        (p.1.1, p.1.2 + p.2) ∈ ball x₀ δ ×ˢ ball (0 : ℝ) δ := by
      apply hsum.preimage_mem_nhds
      simpa only [add_zero] using hW
    filter_upwards [hs] with p hp
    simpa [Function.comp_def] using (hd p.1.1 hp.1 (p.1.2+p.2) hp.2).scomp p.2
      ((hasDerivAt_id p.2).const_add p.1.2)
  · have hs : ∀ᶠ p : (E × ℝ) × ℝ in 𝓝 ((x₀, (0 : ℝ)), (0 : ℝ)),
        (α p.1, p.2) ∈ ball x₀ δ ×ˢ ball (0 : ℝ) δ := by
      apply hmid.preimage_mem_nhds
      simpa only [ha0] using hW
    filter_upwards [hs] with p hp
    exact hd (α p.1) hp.1 p.2 hp.2

/-- Reversing a sufficiently small time returns the original initial
state; this follows from the proved composition law. -/
theorem local_time_reversal {f : E → E} {x₀ : E} {δ : ℝ} {α : E × ℝ → E}
    (hf : ContDiffAt ℝ 1 f x₀) (hδ : 0 < δ)
    (hc : ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ))
    (h0 : ∀ x ∈ ball x₀ δ, α (x, 0) = x)
    (hd : ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) :
    ∀ᶠ p : E × ℝ in 𝓝 (x₀, (0 : ℝ)), α (α p, -p.2) = p.1 := by
  have hmap : Tendsto (fun p : E × ℝ => (p, -p.2))
      (𝓝 (x₀, (0 : ℝ))) (𝓝 ((x₀, (0 : ℝ)), (0 : ℝ))) := by
    have h : ContinuousAt (fun p : E × ℝ => (p, -p.2)) (x₀, (0 : ℝ)) := by fun_prop
    simpa only [neg_zero] using h.tendsto
  have h := hmap.eventually (local_composition hf hδ hc h0 hd)
  have hx : ∀ᶠ p : E × ℝ in 𝓝 (x₀, (0 : ℝ)), p.1 ∈ ball x₀ δ :=
    (continuous_fst.continuousAt (x := (x₀, (0 : ℝ)))).tendsto.eventually (ball_mem_nhds x₀ hδ)
  filter_upwards [h, hx] with p hp hx
  simpa only [add_neg_cancel, h0 p.1 hx] using hp.symm

end SteklovLean.SmoothFieldLocalComposition

/-- info: 'SteklovLean.SmoothFieldLocalComposition.infty_at_zero_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldLocalComposition.infty_at_zero_slice

/-- info: 'SteklovLean.SmoothFieldLocalComposition.local_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldLocalComposition.local_composition

/-- info: 'SteklovLean.SmoothFieldLocalComposition.local_time_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldLocalComposition.local_time_reversal
