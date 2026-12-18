module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-! # A weak maximum principle for real harmonic functions on a flat closed disk in `ℂ`

**Scope of this file.** This is flat, planar, purely supporting infrastructure, isolated on its own
so that it does not depend on, and is not depended on by, any other file in this tree. It is meant
as step (1) of the 4-step plan in
`docs/agent-reports/normalization-unique-maxprinciple-scope.md` towards a Riemannian/manifold weak
maximum principle eventually needed at `PrincipalPartCorrectionData.normalization_unique`
(`SteklovLean/Paper1DirichletKernelPrincipalParts.lean:42`), which is row 11
(`finrank_Kdir`) of `PAPER1_ALIGNMENT.json`. **Nothing in this file is wired to that theorem or to
any registry row**: no row is promoted here, and `normalization_unique` is not touched. The
Riemannian/manifold case (step (2) of that plan) and the end-capping construction (step (3)) are
separate, larger pieces of future work, not attempted here.

The main results, `exists_isMaxOn_sphere` and `exists_isMinOn_sphere`, say: if `u : ℂ → ℝ` is
continuous on a closed disk `Metric.closedBall c R` and harmonic
(`InnerProductSpace.HarmonicOnNhd`, Mathlib's `ContDiffAt ℝ 2 ∧ Δ u =ᶠ[𝓝 ·] 0` predicate) on the
open disk `Metric.ball c R`, then `u` attains both its maximum and its minimum over the closed disk
somewhere on the boundary circle `Metric.sphere c R`. The proof is the classical
mean-value-property argument: extract a maximizer on the compact closed disk via the extreme value
theorem, then use `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` (the flat mean value property,
present in Mathlib only for `ℂ`-domain functions) to show the maximizer's value propagates to every
point of every circle centered there that still lies in the open disk, hence (by the
clopen-in-a-preconnected-set argument, since the open disk is convex) to the whole open disk, hence
(by continuity) to the whole closed disk — after which any boundary point works as the maximizer.
-/

noncomputable section

namespace SteklovLean.FlatDiskWeakMaximumPrinciple

open Filter Topology MeasureTheory Metric
open scoped Real

/-- If `f : ℂ → ℝ` is continuous on the sphere `Metric.sphere p r` (`r > 0`), bounded above there by
`M`, and its circle average over that sphere equals `M`, then `f` equals `M` at every point of the
sphere.

This is the flat mean-value-property step: a continuous function on a circle that is bounded above
by its own circular average must equal that average everywhere on the circle (a nonnegative
continuous function with zero integral vanishes identically). -/
private lemma eqOn_sphere_of_circleAverage_eq_of_le
    {f : ℂ → ℝ} {p : ℂ} {r M : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Metric.sphere p r))
    (hle : ∀ y ∈ Metric.sphere p r, f y ≤ M)
    (havg : Real.circleAverage f p r = M) :
    Set.EqOn f (Function.const ℂ M) (Metric.sphere p r) := by
  have hcirc : Continuous (fun θ => f (circleMap p r θ)) :=
    hcont.comp_continuous (continuous_circleMap p r) (fun θ => circleMap_mem_sphere p hr.le θ)
  set g : ℝ → ℝ := fun θ => M - f (circleMap p r θ) with hg_def
  have hgcont : Continuous g := continuous_const.sub hcirc
  have hgnonneg : ∀ θ, 0 ≤ g θ := fun θ =>
    sub_nonneg.mpr (hle _ (circleMap_mem_sphere p hr.le θ))
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hdef : M = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..(2 * π), f (circleMap p r θ) := by
    rw [← havg, Real.circleAverage_def, smul_eq_mul]
  have hsum : (∫ θ in (0:ℝ)..(2 * π), f (circleMap p r θ)) = 2 * π * M := by
    field_simp at hdef; linarith
  have hint0 : (∫ θ in (0:ℝ)..(2 * π), g θ) = 0 := by
    have hsplit : (∫ θ in (0:ℝ)..(2 * π), g θ) =
        (∫ _θ in (0:ℝ)..(2 * π), (M:ℝ)) - ∫ θ in (0:ℝ)..(2 * π), f (circleMap p r θ) := by
      simp only [hg_def]
      exact intervalIntegral.integral_sub intervalIntegrable_const (hcirc.intervalIntegrable 0 (2 * π))
    rw [hsplit, intervalIntegral.integral_const, hsum]
    ring
  have hIoc : (∫ θ in Set.Ioc (0:ℝ) (2 * π), g θ ∂volume) = 0 := by
    rwa [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * π)]
  have hIntegrableOn : IntegrableOn g (Set.Ioc (0:ℝ) (2 * π)) volume := hgcont.integrableOn_Ioc
  have hae : g =ᵐ[volume.restrict (Set.Ioc (0:ℝ) (2 * π))] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun θ => hgnonneg θ) hIntegrableOn).mp hIoc
  have hUsub : Set.Ioc (0:ℝ) (2 * π) ⊆ closure (interior (Set.Ioc (0:ℝ) (2 * π))) := by
    rw [interior_Ioc, closure_Ioo (by positivity : (0:ℝ) ≠ 2 * π)]
    exact Set.Ioc_subset_Icc_self
  have heqon : Set.EqOn g 0 (Set.Ioc (0:ℝ) (2 * π)) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae hgcont.continuousOn continuous_const.continuousOn hUsub
  intro y hy
  have hy' : y ∈ circleMap p r '' Set.Ioc (0:ℝ) (2 * π) := by
    rw [image_circleMap_Ioc p r, abs_of_pos hr]; exact hy
  obtain ⟨θ, hθ, hθy⟩ := hy'
  have hgθ : g θ = 0 := heqon hθ
  simp only [hg_def, hθy] at hgθ
  simpa using (by linarith : f y = M)

/-- If `u` is continuous on `Metric.closedBall c R`, harmonic on `Metric.ball c R`, bounded above by
`M` on the closed disk, and `u p = M` at some `p`, then `u` equals `M` on every closed ball centered
at `p` that still lies inside the open disk `Metric.ball c R`.

This is the "mean value forces local constancy at a maximizer" step, applied radius by radius via
`eqOn_sphere_of_circleAverage_eq_of_le`. -/
private lemma const_on_closedBall_of_max
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R))
    {M : ℝ} (hle : ∀ y ∈ Metric.closedBall c R, u y ≤ M)
    {p : ℂ} (hp : u p = M) {ρ : ℝ} (hρsub : Metric.closedBall p ρ ⊆ Metric.ball c R) :
    ∀ w ∈ Metric.closedBall p ρ, u w = M := by
  intro w hw
  rcases eq_or_ne w p with rfl | hwp
  · exact hp
  · have hrpos : 0 < dist w p := dist_pos.mpr hwp
    set r : ℝ := dist w p with hr_def
    have hrle : r ≤ ρ := Metric.mem_closedBall.mp hw
    have hsub_r : Metric.closedBall p r ⊆ Metric.ball c R :=
      (Metric.closedBall_subset_closedBall hrle).trans hρsub
    have hharm_r : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall p r) := hu_harm.mono hsub_r
    have hcont_full : Metric.closedBall p r ⊆ Metric.closedBall c R :=
      hsub_r.trans Metric.ball_subset_closedBall
    have havg : Real.circleAverage u p r = u p := by
      have habs : Metric.closedBall p |r| = Metric.closedBall p r := by rw [abs_of_pos hrpos]
      exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (habs ▸ hharm_r)
    rw [hp] at havg
    have hsub_sphere : Metric.sphere p r ⊆ Metric.closedBall c R :=
      Metric.sphere_subset_closedBall.trans hcont_full
    have hcont_sphere : ContinuousOn u (Metric.sphere p r) := hu_cont.mono hsub_sphere
    have hle_sphere : ∀ y ∈ Metric.sphere p r, u y ≤ M := fun y hy => hle y (hsub_sphere hy)
    have hconst := eqOn_sphere_of_circleAverage_eq_of_le hrpos hcont_sphere hle_sphere havg
    have hwsphere : w ∈ Metric.sphere p r := Metric.mem_sphere.mpr hr_def.symm
    simpa using hconst hwsphere

/-- A harmonic function that has a global maximum at the centre of an open disk is locally
constant there.  This is the reusable strong local form of the mean-value argument above. -/
theorem eventuallyEq_const_of_isMaxOn_univ
    {u : ℂ → ℝ} {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (Metric.closedBall p R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball p R))
    (hmax : IsMaxOn u Set.univ p) :
    u =ᶠ[𝓝 p] Function.const ℂ (u p) := by
  have hsub : Metric.closedBall p (R / 2) ⊆ Metric.ball p R := by
    intro z hz
    rw [Metric.mem_ball]
    have hzle : dist z p ≤ R / 2 := Metric.mem_closedBall.mp hz
    linarith
  have hconst : ∀ z ∈ Metric.closedBall p (R / 2), u z = u p :=
    const_on_closedBall_of_max hu_cont hu_harm
      (fun z _ ↦ isMaxOn_iff.mp hmax z (Set.mem_univ z)) rfl hsub
  have hball : Metric.ball p (R / 2) ∈ 𝓝 p := Metric.ball_mem_nhds p (by linarith)
  exact Filter.eventually_of_mem hball fun z hz ↦ hconst z (Metric.ball_subset_closedBall hz)

/-- A harmonic function that has a global minimum at the centre of an open disk is locally
constant there. -/
theorem eventuallyEq_const_of_isMinOn_univ
    {u : ℂ → ℝ} {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (Metric.closedBall p R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball p R))
    (hmin : IsMinOn u Set.univ p) :
    u =ᶠ[𝓝 p] Function.const ℂ (u p) := by
  have hmax : IsMaxOn (-u) Set.univ p := by
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff]
    intro z hz
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hmin z hz
  have hneg := eventuallyEq_const_of_isMaxOn_univ hR hu_cont.neg hu_harm.neg hmax
  filter_upwards [hneg] with z hz
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using hz

/-- Local strong maximum principle on an arbitrary open planar domain. -/
theorem eventuallyEq_const_of_isMaxOn
    {u : ℂ → ℝ} {V : Set ℂ} {p : ℂ} (hV : IsOpen V) (hp : p ∈ V)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u V)
    (hmax : IsMaxOn u V p) :
    u =ᶠ[𝓝 p] Function.const ℂ (u p) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp)
  have hsub : Metric.closedBall p (R / 2) ⊆ Metric.ball p R :=
    Metric.closedBall_subset_ball (by linarith)
  have hinner : Metric.closedBall p (R / 4) ⊆ Metric.ball p (R / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hconst : ∀ z ∈ Metric.closedBall p (R / 4), u z = u p :=
    const_on_closedBall_of_max
      (hu_harm.continuousOn.mono (hsub.trans hball))
      (hu_harm.mono ((Metric.ball_subset_closedBall.trans hsub).trans hball))
      (fun z hz ↦ isMaxOn_iff.mp hmax z (hball (hsub hz))) rfl hinner
  have hsmall : Metric.ball p (R / 4) ∈ 𝓝 p := Metric.ball_mem_nhds p (by linarith)
  exact Filter.eventually_of_mem hsmall fun z hz ↦
    hconst z (Metric.ball_subset_closedBall hz)

/-- Local strong minimum principle on an arbitrary open planar domain. -/
theorem eventuallyEq_const_of_isMinOn
    {u : ℂ → ℝ} {V : Set ℂ} {p : ℂ} (hV : IsOpen V) (hp : p ∈ V)
    (hu_harm : InnerProductSpace.HarmonicOnNhd u V)
    (hmin : IsMinOn u V p) :
    u =ᶠ[𝓝 p] Function.const ℂ (u p) := by
  have hmax : IsMaxOn (-u) V p := by
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff]
    intro z hz
    simpa only [Pi.neg_apply, neg_le_neg_iff] using hmin z hz
  have hneg := eventuallyEq_const_of_isMaxOn hV hp hu_harm.neg hmax
  filter_upwards [hneg] with z hz
  simpa only [Pi.neg_apply, Function.const_apply, neg_inj] using hz

/-- **Weak maximum principle**, flat case. If `u : ℂ → ℝ` is continuous on the closed disk
`Metric.closedBall c R` and harmonic (`InnerProductSpace.HarmonicOnNhd`) on the open disk
`Metric.ball c R`, then `u` attains its maximum over the closed disk at some point of the boundary
circle `Metric.sphere c R`.

This is flat infrastructure only: `c`, `R`, `u` are literal complex-plane data, not Riemannian
manifold data, and this theorem is not wired to any other file. -/
theorem exists_isMaxOn_sphere
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R)) :
    ∃ x₀ ∈ Metric.sphere c R, IsMaxOn u (Metric.closedBall c R) x₀ := by
  have hcompact : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  have hne : (Metric.closedBall c R).Nonempty := ⟨c, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x₀, hx₀mem, hmax⟩ := hcompact.exists_isMaxOn hne hu_cont
  have hle : ∀ y ∈ Metric.closedBall c R, u y ≤ u x₀ := isMaxOn_iff.mp hmax
  set M : ℝ := u x₀ with hM_def
  by_cases hcase : dist x₀ c = R
  · exact ⟨x₀, Metric.mem_sphere.mpr hcase, hmax⟩
  · -- `x₀` lies in the open disk; propagate its maximal value to the whole closed disk.
    have hx₀ball : x₀ ∈ Metric.ball c R :=
      Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hx₀mem) hcase)
    set V : Set ℂ := {y : ℂ | u =ᶠ[𝓝 y] Function.const ℂ M} with hV_def
    have hVopen : IsOpen V := isOpen_setOfPred_eventually_nhds
    have hx₀V : x₀ ∈ V := by
      have hρpos : 0 < (R - dist x₀ c) / 2 := by
        have := Metric.mem_ball.mp hx₀ball; linarith
      have hρsub : Metric.closedBall x₀ ((R - dist x₀ c) / 2) ⊆ Metric.ball c R := by
        intro w hw
        have hw' : dist w x₀ ≤ (R - dist x₀ c) / 2 := Metric.mem_closedBall.mp hw
        have htri : dist w c ≤ dist w x₀ + dist x₀ c := dist_triangle w x₀ c
        have hlt : dist x₀ c < R := Metric.mem_ball.mp hx₀ball
        exact Metric.mem_ball.mpr (by linarith)
      have hconst := const_on_closedBall_of_max hu_cont hu_harm hle rfl hρsub
      have hballmem : Metric.ball x₀ ((R - dist x₀ c) / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hρpos
      exact Filter.eventually_of_mem hballmem
        (fun w hw => hconst w (Metric.ball_subset_closedBall hw))
    have hclosure : closure V ∩ Metric.ball c R ⊆ V := by
      rintro z ⟨hzclV, hzball⟩
      have hzc : dist z c < R := Metric.mem_ball.mp hzball
      have hρz4pos : 0 < (R - dist z c) / 4 := by linarith
      have hρzsub : Metric.closedBall z ((R - dist z c) / 2) ⊆ Metric.ball c R := by
        intro w hw
        have hw' : dist w z ≤ (R - dist z c) / 2 := Metric.mem_closedBall.mp hw
        have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
        exact Metric.mem_ball.mpr (by linarith)
      have hnhds : Metric.ball z ((R - dist z c) / 4) ∈ 𝓝 z :=
        Metric.ball_mem_nhds z hρz4pos
      obtain ⟨y, hyball, hyV⟩ := mem_closure_iff_nhds.mp hzclV _ hnhds
      have hyz : dist y z < (R - dist z c) / 4 := Metric.mem_ball.mp hyball
      have huy : u y = M := hyV.self_of_nhds
      have hsub2 : Metric.closedBall y ((R - dist z c) / 4) ⊆ Metric.ball c R := by
        intro w hw
        have hw' : dist w y ≤ (R - dist z c) / 4 := Metric.mem_closedBall.mp hw
        apply hρzsub
        rw [Metric.mem_closedBall]
        calc dist w z ≤ dist w y + dist y z := dist_triangle w y z
        _ ≤ (R - dist z c) / 4 + (R - dist z c) / 4 := by linarith
        _ = (R - dist z c) / 2 := by ring
      have hconst := const_on_closedBall_of_max hu_cont hu_harm hle huy hsub2
      have hzmem : z ∈ Metric.ball y ((R - dist z c) / 4) := by
        rw [Metric.mem_ball, dist_comm]; linarith
      have hballmem2 : Metric.ball y ((R - dist z c) / 4) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds hzmem
      exact Filter.eventually_of_mem hballmem2
        (fun w hw => hconst w (Metric.ball_subset_closedBall hw))
    have hpre : IsPreconnected (Metric.ball c R) := (convex_ball c R).isPreconnected
    have hballsubV : Metric.ball c R ⊆ V :=
      hpre.subset_of_closure_inter_subset hVopen ⟨x₀, hx₀ball, hx₀V⟩ hclosure
    have hballconst : ∀ y ∈ Metric.ball c R, u y = M := fun y hy => (hballsubV hy).self_of_nhds
    have hTclosed : IsClosed {x ∈ Metric.closedBall c R | u x = M} :=
      Metric.isClosed_closedBall.isClosed_eq hu_cont continuousOn_const
    have hballsubT : Metric.ball c R ⊆ {x ∈ Metric.closedBall c R | u x = M} := fun y hy =>
      ⟨Metric.ball_subset_closedBall hy, hballconst y hy⟩
    have hclosuresub : closure (Metric.ball c R) ⊆ {x ∈ Metric.closedBall c R | u x = M} :=
      closure_minimal hballsubT hTclosed
    have hclosedballconst : ∀ y ∈ Metric.closedBall c R, u y = M := by
      intro y hy
      have hyclos : y ∈ closure (Metric.ball c R) := by rw [closure_ball c hR.ne']; exact hy
      exact (hclosuresub hyclos).2
    obtain ⟨x₁, hx₁mem⟩ : (Metric.sphere c R).Nonempty := by
      refine ⟨c + (R:ℂ), ?_⟩
      rw [Metric.mem_sphere]
      rw [dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hR]
    refine ⟨x₁, hx₁mem, isMaxOn_iff.mpr fun y hy => ?_⟩
    have h1 : u y = M := hclosedballconst y hy
    have h2 : u x₁ = M := hclosedballconst x₁ (Metric.sphere_subset_closedBall hx₁mem)
    rw [h1, h2]

/-- **Weak minimum principle**, flat case. If `u : ℂ → ℝ` is continuous on the closed disk
`Metric.closedBall c R` and harmonic (`InnerProductSpace.HarmonicOnNhd`) on the open disk
`Metric.ball c R`, then `u` attains its minimum over the closed disk at some point of the boundary
circle `Metric.sphere c R`.

Derived from `exists_isMaxOn_sphere` applied to `-u`, using `InnerProductSpace.HarmonicOnNhd.neg`.
This is flat infrastructure only, not wired to any other file. -/
theorem exists_isMinOn_sphere
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu_cont : ContinuousOn u (Metric.closedBall c R))
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R)) :
    ∃ x₀ ∈ Metric.sphere c R, IsMinOn u (Metric.closedBall c R) x₀ := by
  obtain ⟨x₀, hx₀mem, hmax⟩ :=
    exists_isMaxOn_sphere hR hu_cont.neg hu_harm.neg
  refine ⟨x₀, hx₀mem, ?_⟩
  have := hmax.neg
  simpa using this

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMaxOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallyEq_const_of_isMaxOn_univ

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMinOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallyEq_const_of_isMinOn_univ

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMaxOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallyEq_const_of_isMaxOn

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.eventuallyEq_const_of_isMinOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallyEq_const_of_isMinOn

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.exists_isMaxOn_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isMaxOn_sphere

/-- info: 'SteklovLean.FlatDiskWeakMaximumPrinciple.exists_isMinOn_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isMinOn_sphere

end SteklovLean.FlatDiskWeakMaximumPrinciple
