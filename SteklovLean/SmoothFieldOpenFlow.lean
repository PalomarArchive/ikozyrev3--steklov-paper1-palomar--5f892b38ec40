module

public import SteklovLean.SmoothFieldRecenteredComposition
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! A single smooth local flow on an open product domain, obtained by
propagating each finite order along the connected time interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldOpenFlow
open SmoothFieldLocalComposition SmoothFieldRecenteredComposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every continuous local solution family of a smooth field, with the
identity initial condition, is smooth on its entire open product domain. -/
theorem smooth_on_product {f : E → E} {U : Set E} {x₀ : E} {δ : ℝ}
    {α : E × ℝ → E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hδ : 0 < δ)
    (hc : ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ))
    (h0 : ∀ x ∈ ball x₀ δ, α (x, 0) = x)
    (hd : ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
      α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) :
    ContDiffOn ℝ ∞ α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) := by
  have hW : IsOpen (ball x₀ δ ×ˢ ball (0 : ℝ) δ) := isOpen_ball.prod isOpen_ball
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  rw [contDiffAt_infty]
  intro n
  let A : Set ℝ := {t | ContDiffAt ℝ n α (p.1, t)}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    change ContDiffAt ℝ n α (p.1, t) at ht
    have hcont : ContinuousAt (fun s : ℝ => (p.1, s)) t :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont.tendsto.eventually (ht.eventually (by simp))
  have hseed : (ball (0 : ℝ) δ ∩ A).Nonempty := by
    refine ⟨0, mem_ball_self hδ, ?_⟩
    change ContDiffAt ℝ n α (p.1, (0 : ℝ))
    exact (infty_at_zero_slice (x := p.1) hU hf hδ hc h0 hd hp.1).of_le (by simp)
  have hclosed : closure A ∩ ball (0 : ℝ) δ ⊆ A := by
    intro t ht
    have hnear := nearby_regular_slice_implies_center (x := p.1) (t₀ := t) hU hf hW hc
      (fun q hq => hd q.1 hq.1 q.2 hq.2) ⟨hp.1, ht.2⟩ n
    obtain ⟨s, hs, hback⟩ := ((mem_closure_iff_frequently.mp ht.1).and_eventually hnear).exists
    change ContDiffAt ℝ n α (p.1, s) at hs
    have hslice : ContDiffAt ℝ n (fun y => α (y, s)) p.1 :=
      hs.comp p.1 (f := fun y => (y, s)) (contDiffAt_id.prodMk contDiffAt_const)
    exact joint_of_regular_slice (x := p.1) (t₀ := t) hU hf hW hc
      (fun q hq => hd q.1 hq.1 q.2 hq.2) ⟨hp.1, ht.2⟩ n (hback hslice)
  exact ((convex_ball (0 : ℝ) δ).isPreconnected.subset_of_closure_inter_subset hA hseed hclosed) hp.2

/-- Smooth local flow existence on ONE fixed open product neighborhood,
with no separate choices of domain for different derivative orders. -/
theorem exists_smooth_flow {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (α : E × ℝ → E), 0 < δ ∧
      ContDiffOn ℝ ∞ α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, α (x, 0) = x) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t := by
  obtain ⟨δ, α, hδ, hc, _, h0, hd⟩ :=
    SmoothFieldFiniteRegularity.exists_infty_at_initial hU hf hx
  exact ⟨δ, α, hδ, smooth_on_product hU hf hδ hc h0 hd, h0, hd⟩
end SteklovLean.SmoothFieldOpenFlow

namespace SteklovLean.RiemannianSmoothChristoffel
open Bundle Manifold Module ClosableManifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

include b in
/-- One jointly smooth geodesic flow on a common open phase/time domain. -/
theorem exists_smooth_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (α : (E × E) × ℝ → E × E), 0 < δ ∧
      ContDiffOn ℝ ∞ α (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, α (q, 0) = q) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ∈ chartU I c ∧
        HasDerivAt (fun s => α (q, s)) (spray I c (α (q, t))) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, α, hδ, hn, h0, hd⟩ :=
    SmoothFieldOpenFlow.exists_smooth_flow (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  exact ⟨δ, α, hδ, hn, h0, fun q hq t ht => ⟨(hd q hq t ht).1.1, (hd q hq t ht).2⟩⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldOpenFlow.smooth_on_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldOpenFlow.smooth_on_product

/-- info: 'SteklovLean.SmoothFieldOpenFlow.exists_smooth_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldOpenFlow.exists_smooth_flow

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_smooth_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_smooth_geodesic_flow
