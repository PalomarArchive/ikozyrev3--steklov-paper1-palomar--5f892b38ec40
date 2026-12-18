module

public import SteklovLean.SmoothFieldJointC2

@[expose] public section

/-! Arbitrary finite regularity through iteration of the actual lifted
field, with uniform uniqueness identifying each derivative-carrying family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal
universe u
namespace SteklovLean.SmoothFieldFiniteRegularity
open SmoothFieldFamilyUniqueness SmoothFieldVariationalFlow SmoothFieldTwoSidedVariation

/-- Finite regularity is proved simultaneously for all Banach state
spaces, allowing the induction to pass to the variational operator space. -/
theorem exists_finite_regular_flow (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : E → E) (U : Set E) (x₀ : E), IsOpen U → ContDiffOn ℝ ∞ f U → x₀ ∈ U →
      ∃ (δ : ℝ) (α : E × ℝ → E), 0 < δ ∧
        ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
        ContDiffAt ℝ n α (x₀, (0 : ℝ)) ∧
        (∀ x ∈ ball x₀ δ, α (x, 0) = x) ∧
        ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
          α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t := by
  induction n with
  | zero =>
    intro E _ _ _ f U x₀ hU hf hx
    obtain ⟨δ, Φ, hδ, hc, h0, hd⟩ := exists_differentiable_family hU hf hx
    refine ⟨δ, fun p => (Φ p).1, hδ, hc.fst, ?_, ?_, ?_⟩
    · exact contDiffAt_zero.mpr ⟨_,
        prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ), hc.fst⟩
    · exact fun x hx => congrArg Prod.fst (h0 x hx)
    · exact fun x hx t ht => (hd x hx t ht).2
  | succ n ih =>
    intro E _ _ _ f U x₀ hU hf hx
    obtain ⟨δ, Φ, hδ, hc, h0, hd⟩ := exists_differentiable_variational_family hU hf hx
    let idE := ContinuousLinearMap.id ℝ E
    have hoL : IsOpen (U ×ˢ (univ : Set (E →L[ℝ] E))) := hU.prod isOpen_univ
    obtain ⟨r, B, hr, hB, hBn, hB0, hBd⟩ := ih (E × (E →L[ℝ] E))
      (lift f) (U ×ˢ univ) (x₀, idE) hoL (smooth_lift hU hf) ⟨hx, mem_univ _⟩
    let Ψ : E × ℝ → E × (E →L[ℝ] E) := fun p => B ((p.1, idE), p.2)
    have hb : ∀ x ∈ ball x₀ r, (x, idE) ∈ ball (x₀, idE) r := by
      intro x hx
      simpa only [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx
    have hΨ : ContinuousOn Ψ (ball x₀ r ×ˢ ball (0 : ℝ) r) :=
      hB.comp (by fun_prop) (fun p hp => ⟨hb p.1 hp.1, hp.2⟩)
    have hΨn : ContDiffAt ℝ n Ψ (x₀, (0 : ℝ)) := hBn.comp (x₀, (0 : ℝ)) (by fun_prop)
    have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x₀, (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
    have hW' : ball x₀ r ×ˢ ball (0 : ℝ) r ∈ 𝓝 (x₀, (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
    have heq : Φ =ᶠ[𝓝 (x₀, (0 : ℝ))] Ψ := by
      apply eventuallyEq_families
        (((smooth_lift hU hf).contDiffAt (hoL.mem_nhds ⟨hx, mem_univ _⟩)).of_le (by simp))
        (hc.continuousAt hW) (hΨ.continuousAt hW')
        (h0 x₀ (mem_ball_self hδ)) (hB0 (x₀, idE) (mem_ball_self hr))
      · filter_upwards [ball_mem_nhds x₀ hδ, ball_mem_nhds x₀ hr] with x hx hx'
        exact (h0 x hx).trans (hB0 (x, idE) (hb x hx')).symm
      · filter_upwards [hW] with p hp
        exact (hd p.1 hp.1 p.2 hp.2).2.2.1.prodMk (hd p.1 hp.1 p.2 hp.2).2.2.2
      · filter_upwards [hW'] with p hp
        exact (hBd (p.1, idE) (hb p.1 hp.1) p.2 hp.2).2
    have hΦn : ContDiffAt ℝ n Φ (x₀, (0 : ℝ)) := hΨn.congr_of_eventuallyEq heq
    have ho : IsOpen (ball x₀ δ ×ˢ ball (0 : ℝ) δ) := isOpen_ball.prod isOpen_ball
    have hv : ContinuousOn (fun p => f (Φ p).1) (ball x₀ δ ×ˢ ball (0 : ℝ) δ) :=
      hf.continuousOn.comp hc.fst (fun p hp => (hd p.1 hp.1 p.2 hp.2).2.1)
    have hf0 : ContDiffAt ℝ n f (Φ (x₀, 0)).1 := by
      rw [h0 x₀ (mem_ball_self hδ)]
      exact (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hvn : ContDiffAt ℝ n (fun p => f (Φ p).1) (x₀, (0 : ℝ)) :=
      hf0.comp (x₀, (0 : ℝ)) (f := fun p => (Φ p).1) hΦn.fst
    have hspan : ContDiffAt ℝ n (fun p => toSpanSingleton ℝ (f (Φ p).1)) (x₀, (0 : ℝ)) :=
      (toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.contDiff.contDiffAt.comp (x₀, (0 : ℝ)) hvn
    have hD : ContDiffAt ℝ n
        (fun p => (Φ p).2.coprod (toSpanSingleton ℝ (f (Φ p).1))) (x₀, (0 : ℝ)) := by
      simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
      exact (hΦn.snd.clm_comp contDiffAt_const).add (hspan.clm_comp contDiffAt_const)
    refine ⟨δ, fun p => (Φ p).1, hδ, hc.fst, ?_, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨_, ⟨_, hW, ?_⟩, hD⟩
      intro p hp
      exact (SmoothFieldJointC1.joint_strict_derivative ho hc.snd hv
        (fun q hq => (hd q.1 hq.1 q.2 hq.2).1)
        (fun q hq => (hd q.1 hq.1 q.2 hq.2).2.2.1) hp).hasFDerivAt
    · exact fun x hx => congrArg Prod.fst (h0 x hx)
    · exact fun x hx t ht => ⟨(hd x hx t ht).2.1, (hd x hx t ht).2.2.1⟩

/-- One fixed flow, rather than a different curve at each order, is
C-infinity at its initial phase point. A smooth open flow domain requires
an additional propagation argument. -/
theorem exists_infty_at_initial {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (α : E × ℝ → E), 0 < δ ∧
      ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffAt ℝ ∞ α (x₀, (0 : ℝ)) ∧
      (∀ x ∈ ball x₀ δ, α (x, 0) = x) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t := by
  obtain ⟨δ, α, hδ, hc, _, h0, hd⟩ := exists_finite_regular_flow 0 E f U x₀ hU hf hx
  refine ⟨δ, α, hδ, hc, ?_, h0, hd⟩
  rw [contDiffAt_infty]
  intro n
  obtain ⟨r, β, hr, hβ, hβn, hβ0, hβd⟩ := exists_finite_regular_flow n E f U x₀ hU hf hx
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have hW' : ball x₀ r ×ˢ ball (0 : ℝ) r ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
  have heq : α =ᶠ[𝓝 (x₀, (0 : ℝ))] β := by
    apply eventuallyEq_families ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
      (hc.continuousAt hW) (hβ.continuousAt hW')
      (h0 x₀ (mem_ball_self hδ)) (hβ0 x₀ (mem_ball_self hr))
    · filter_upwards [ball_mem_nhds x₀ hδ, ball_mem_nhds x₀ hr] with x hx hx'
      rw [h0 x hx, hβ0 x hx']
    · filter_upwards [hW] with p hp
      exact (hd p.1 hp.1 p.2 hp.2).2
    · filter_upwards [hW'] with p hp
      exact (hβd p.1 hp.1 p.2 hp.2).2
  exact hβn.congr_of_eventuallyEq heq

end SteklovLean.SmoothFieldFiniteRegularity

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
/-- One actual geodesic flow is C-infinity at its initial phase point. -/
theorem exists_geodesic_flow_infty_at_initial (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (α : (E × E) × ℝ → E × E), 0 < δ ∧
      ContinuousOn α (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffAt ℝ ∞ α ((x, v), (0 : ℝ)) ∧
      (∀ q ∈ ball (x, v) δ, α (q, 0) = q) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ∈ chartU I c ∧
        HasDerivAt (fun s => α (q, s)) (spray I c (α (q, t))) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, α, hδ, hc, hn, h0, hd⟩ :=
    SmoothFieldFiniteRegularity.exists_infty_at_initial (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  exact ⟨δ, α, hδ, hc, hn, h0, fun q hq t ht => ⟨(hd q hq t ht).1.1, (hd q hq t ht).2⟩⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldFiniteRegularity.exists_finite_regular_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldFiniteRegularity.exists_finite_regular_flow

/-- info: 'SteklovLean.SmoothFieldFiniteRegularity.exists_infty_at_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldFiniteRegularity.exists_infty_at_initial

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_geodesic_flow_infty_at_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_geodesic_flow_infty_at_initial
