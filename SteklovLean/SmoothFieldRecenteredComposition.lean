module

public import SteklovLean.SmoothFieldLocalComposition

@[expose] public section

/-! Uniform recentering of a fixed solution family at an arbitrary time.
The comparison flow is constructed at the current state, not assumed to
coincide with the original family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldRecenteredComposition
open SmoothFieldFamilyUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recenter jointly in the parameter, reference time and elapsed time.
Uniform uniqueness supplies this identity from the two actual ODEs. -/
theorem recentered_composition {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {α : P × ℝ → E} {β : E × ℝ → E} {x : P} {t₀ : ℝ}
    (hf : ContDiffAt ℝ 1 f (α (x, t₀)))
    (hα : ContinuousAt α (x, t₀)) (hβ : ContinuousAt β (α (x, t₀), (0 : ℝ)))
    (hβ0 : ∀ᶠ z in 𝓝 (α (x, t₀)), β (z, 0) = z)
    (hdα : ∀ᶠ p in 𝓝 (x, t₀), HasDerivAt (fun s => α (p.1, s)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (α (x, t₀), (0 : ℝ)),
      HasDerivAt (fun s => β (p.1, s)) (f (β p)) p.2) :
    ∀ᶠ p : (P × ℝ) × ℝ in 𝓝 ((x, t₀), (0 : ℝ)),
      α (p.1.1, p.1.2 + p.2) = β (α p.1, p.2) := by
  have hb0 : β (α (x, t₀), 0) = α (x, t₀) := hβ0.self_of_nhds
  have hsum : ContinuousAt (fun p : (P × ℝ) × ℝ => (p.1.1, p.1.2 + p.2))
      ((x, t₀), (0 : ℝ)) := by fun_prop
  have hmid : ContinuousAt (fun p : (P × ℝ) × ℝ => (α p.1, p.2))
      ((x, t₀), (0 : ℝ)) :=
    (hα.comp (f := fun p : (P × ℝ) × ℝ => p.1) continuousAt_fst).prodMk continuousAt_snd
  have hleft : ContinuousAt (fun p : (P × ℝ) × ℝ => α (p.1.1, p.1.2 + p.2))
      ((x, t₀), (0 : ℝ)) := by
    have hα' : ContinuousAt α (x, t₀ + 0) := by simpa only [add_zero] using hα
    exact hα'.comp (f := fun p : (P × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) hsum
  have hright : ContinuousAt (fun p : (P × ℝ) × ℝ => β (α p.1, p.2))
      ((x, t₀), (0 : ℝ)) := hβ.comp (f := fun p : (P × ℝ) × ℝ => (α p.1, p.2)) hmid
  apply eventuallyEq_families hf hleft hright (by simp) hb0
  · filter_upwards [hα.tendsto.eventually hβ0] with p hp
    simpa only [add_zero] using hp.symm
  · have hs : Tendsto (fun p : (P × ℝ) × ℝ => (p.1.1, p.1.2 + p.2))
        (𝓝 ((x, t₀), (0 : ℝ))) (𝓝 (x, t₀)) := by
      simpa only [add_zero] using hsum.tendsto
    filter_upwards [hs.eventually hdα] with p hp
    simpa [Function.comp_def] using hp.scomp p.2 ((hasDerivAt_id p.2).const_add p.1.2)
  · filter_upwards [hmid.tendsto.eventually hdβ] with p hp
    exact hp

/-- The fixed-time slice is recovered by running the recentered flow
backwards, uniformly for nearby reference times and parameters. -/
theorem recentered_return {P : Type*} [PseudoMetricSpace P]
    {f : E → E} {α : P × ℝ → E} {β : E × ℝ → E} {x : P} {t₀ : ℝ}
    (hf : ContDiffAt ℝ 1 f (α (x, t₀)))
    (hα : ContinuousAt α (x, t₀)) (hβ : ContinuousAt β (α (x, t₀), (0 : ℝ)))
    (hβ0 : ∀ᶠ z in 𝓝 (α (x, t₀)), β (z, 0) = z)
    (hdα : ∀ᶠ p in 𝓝 (x, t₀), HasDerivAt (fun s => α (p.1, s)) (f (α p)) p.2)
    (hdβ : ∀ᶠ p in 𝓝 (α (x, t₀), (0 : ℝ)),
      HasDerivAt (fun s => β (p.1, s)) (f (β p)) p.2) :
    ∀ᶠ p in 𝓝 (x, t₀), α (p.1, t₀) = β (α p, t₀ - p.2) := by
  have hm : Tendsto (fun p : P × ℝ => (p, t₀ - p.2))
      (𝓝 (x, t₀)) (𝓝 ((x, t₀), (0 : ℝ))) := by
    have h : ContinuousAt (fun p : P × ℝ => (p, t₀ - p.2)) (x, t₀) := by fun_prop
    simpa only [sub_self] using h.tendsto
  filter_upwards [hm.eventually (recentered_composition hf hα hβ hβ0 hdα hdβ)] with p hp
  simpa only [add_sub_cancel] using hp

/-- Near any reference time, finite regularity of one nearby time slice
forces the same regularity at the reference slice. All comparison flow
regularity is derived from the original smooth field. -/
theorem nearby_regular_slice_implies_center [CompleteSpace E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → E} {U : Set E} {α : P × ℝ → E} {W : Set (P × ℝ)} {x : P} {t₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hW : IsOpen W)
    (hc : ContinuousOn α W)
    (hd : ∀ p ∈ W, α p ∈ U ∧ HasDerivAt (fun s => α (p.1, s)) (f (α p)) p.2)
    (hp : (x, t₀) ∈ W) (n : ℕ) :
    ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ n (fun y => α (y, s)) x →
      ContDiffAt ℝ n (fun y => α (y, t₀)) x := by
  obtain ⟨δ, β, hδ, hβ, hn, hβ0, hβd⟩ :=
    SmoothFieldFiniteRegularity.exists_infty_at_initial hU hf (hd _ hp).1
  have hB : ball (α (x, t₀)) δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (α (x, t₀), (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have ha : ContinuousAt α (x, t₀) := hc.continuousAt (hW.mem_nhds hp)
  have heq := recentered_return
    ((hf.contDiffAt (hU.mem_nhds (hd _ hp).1)).of_le (by simp)) ha (hβ.continuousAt hB)
    (Filter.eventually_of_mem (ball_mem_nhds _ hδ) hβ0)
    (Filter.eventually_of_mem (hW.mem_nhds hp) (fun p hp => (hd p hp).2))
    (Filter.eventually_of_mem hB (fun p hp => (hβd p.1 hp.1 p.2 hp.2).2))
  obtain ⟨r, hr, hreq⟩ := Metric.mem_nhds_iff.mp heq
  have hsmap : Tendsto (fun s => (α (x, s), t₀-s))
      (𝓝 t₀) (𝓝 (α (x, t₀), (0 : ℝ))) := by
    have h : ContinuousAt (fun s => (α (x, s), t₀-s)) t₀ :=
      (ha.comp (f := fun s => (x, s)) (continuousAt_const.prodMk continuousAt_id)).prodMk
        (continuousAt_const.sub continuousAt_id)
    simpa only [sub_self] using h.tendsto
  have hreg : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ n β (α (x, s), t₀-s) :=
    hsmap.eventually ((hn.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  filter_upwards [ball_mem_nhds t₀ hr, hreg] with s hs hbs
  intro has
  have heqy : (fun y => α (y, t₀)) =ᶠ[𝓝 x] (fun y => β (α (y, s), t₀-s)) := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    apply hreq (a := (y, s))
    rw [← ball_prod_same]
    exact ⟨hy, hs⟩
  exact (hbs.comp x (f := fun y => (α (y, s), t₀-s))
    (has.prodMk contDiffAt_const)).congr_of_eventuallyEq heqy


/-- Smoothness of a fixed-time slice implies joint finite regularity at
that slice, by comparison with the smooth initial germ at its current state. -/
theorem joint_of_regular_slice [CompleteSpace E]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → E} {U : Set E} {α : P × ℝ → E} {W : Set (P × ℝ)} {x : P} {t₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hW : IsOpen W)
    (hc : ContinuousOn α W)
    (hd : ∀ p ∈ W, α p ∈ U ∧ HasDerivAt (fun s => α (p.1, s)) (f (α p)) p.2)
    (hp : (x, t₀) ∈ W) (n : ℕ) (hs : ContDiffAt ℝ n (fun y => α (y, t₀)) x) :
    ContDiffAt ℝ n α (x, t₀) := by
  obtain ⟨δ, β, hδ, hβ, hn, hβ0, hβd⟩ :=
    SmoothFieldFiniteRegularity.exists_infty_at_initial hU hf (hd _ hp).1
  have hB : ball (α (x, t₀)) δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (α (x, t₀), (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have heq := recentered_composition
    ((hf.contDiffAt (hU.mem_nhds (hd _ hp).1)).of_le (by simp))
    (hc.continuousAt (hW.mem_nhds hp)) (hβ.continuousAt hB)
    (Filter.eventually_of_mem (ball_mem_nhds _ hδ) hβ0)
    (Filter.eventually_of_mem (hW.mem_nhds hp) (fun p hp => (hd p hp).2))
    (Filter.eventually_of_mem hB (fun p hp => (hβd p.1 hp.1 p.2 hp.2).2))
  have hm : Tendsto (fun p : P × ℝ => ((p.1, t₀), p.2-t₀))
      (𝓝 (x, t₀)) (𝓝 ((x, t₀), (0 : ℝ))) := by
    have h : ContinuousAt (fun p : P × ℝ => ((p.1, t₀), p.2-t₀)) (x, t₀) := by fun_prop
    simpa only [sub_self] using h.tendsto
  have heqy : α =ᶠ[𝓝 (x, t₀)] (fun p => β (α (p.1, t₀), p.2-t₀)) := by
    filter_upwards [hm.eventually heq] with p hp
    have ht : t₀ + (p.2-t₀) = p.2 := by ring
    simpa only [ht] using hp
  have hs' : ContDiffAt ℝ n (fun p : P × ℝ => (α (p.1, t₀), p.2-t₀)) (x, t₀) :=
    (hs.comp (x, t₀) (f := Prod.fst) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hn' : ContDiffAt ℝ n β (α (x, t₀), t₀-t₀) := by
    simpa only [sub_self] using hn.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)
  exact (hn'.comp (x, t₀) (f := fun p : P × ℝ => (α (p.1, t₀), p.2-t₀)) hs').congr_of_eventuallyEq heqy

end SteklovLean.SmoothFieldRecenteredComposition

/-- info: 'SteklovLean.SmoothFieldRecenteredComposition.recentered_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRecenteredComposition.recentered_composition

/-- info: 'SteklovLean.SmoothFieldRecenteredComposition.recentered_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRecenteredComposition.recentered_return

/-- info: 'SteklovLean.SmoothFieldRecenteredComposition.nearby_regular_slice_implies_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRecenteredComposition.nearby_regular_slice_implies_center

/-- info: 'SteklovLean.SmoothFieldRecenteredComposition.joint_of_regular_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldRecenteredComposition.joint_of_regular_slice
