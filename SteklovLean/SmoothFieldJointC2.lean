module

public import SteklovLean.SmoothFieldFamilyUniqueness

@[expose] public section

/-! Transfer regularity from a constructed lifted flow to the actual
initial-data derivative using uniform uniqueness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldJointC2
open SmoothFieldFamilyUniqueness SmoothFieldVariationalFlow SmoothFieldTwoSidedVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_C1_derivative_family {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffAt ℝ 1 Φ (x₀, (0 : ℝ)) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (x, t)).2 x ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t := by
  obtain ⟨δ, Φ, hδ, hc, h0, hd⟩ := exists_differentiable_variational_family hU hf hx
  obtain ⟨r, Ψ, hr, hΨ, hΨ0, hΨd⟩ := exists_C1_variational_family hU hf hx
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have hW' : ball x₀ r ×ˢ ball (0 : ℝ) r ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (ball_mem_nhds _ hr)
  have hlift : ContDiffAt ℝ 1 (lift f) (x₀, ContinuousLinearMap.id ℝ E) :=
    ((smooth_lift hU hf).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).of_le (by simp)
  have heq : Φ =ᶠ[𝓝 (x₀, (0 : ℝ))] Ψ := by
    apply eventuallyEq_families hlift (hc.continuousAt hW) (hΨ.continuousOn.continuousAt hW')
      (h0 x₀ (mem_ball_self hδ)) (hΨ0 x₀ (mem_ball_self hr))
    · filter_upwards [ball_mem_nhds x₀ hδ, ball_mem_nhds x₀ hr] with x hx hx'
      rw [h0 x hx, hΨ0 x hx']
    · filter_upwards [hW] with p hp
      exact (hd p.1 hp.1 p.2 hp.2).2.2.1.prodMk (hd p.1 hp.1 p.2 hp.2).2.2.2
    · filter_upwards [hW'] with p hp
      exact (hΨd p.1 hp.1 p.2 hp.2).2
  refine ⟨δ, Φ, hδ, hc, (hΨ.contDiffAt hW').congr_of_eventuallyEq heq, h0, ?_⟩
  exact fun x hx t ht => ⟨(hd x hx t ht).1, (hd x hx t ht).2.1, (hd x hx t ht).2.2.1⟩


/-- The constructed flow is jointly C2 at its initial phase point.
The initial-data derivative belongs to this same flow by uniqueness. -/
theorem exists_joint_C2_family {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffAt ℝ 2 (fun p => (Φ p).1) (x₀, (0 : ℝ)) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (x, t)).2 x ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t := by
  obtain ⟨δ, Φ, hδ, hc, hC1, h0, hd⟩ := exists_C1_derivative_family hU hf hx
  have ho : IsOpen (ball x₀ δ ×ˢ ball (0 : ℝ) δ) := isOpen_ball.prod isOpen_ball
  have hW : ball x₀ δ ×ˢ ball (0 : ℝ) δ ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  have hv : ContinuousOn (fun p => f (Φ p).1) (ball x₀ δ ×ˢ ball (0 : ℝ) δ) :=
    hf.continuousOn.comp hc.fst (fun p hp => (hd p.1 hp.1 p.2 hp.2).2.1)
  have hf0 : ContDiffAt ℝ 1 f (Φ (x₀, 0)).1 := by
    rw [h0 x₀ (mem_ball_self hδ)]
    exact (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hv1 : ContDiffAt ℝ 1 (fun p => f (Φ p).1) (x₀, (0 : ℝ)) :=
    hf0.comp (x₀, (0 : ℝ)) (f := fun p => (Φ p).1) hC1.fst
  have hspan : ContDiffAt ℝ 1 (fun p => toSpanSingleton ℝ (f (Φ p).1)) (x₀, (0 : ℝ)) :=
    (toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.contDiff.contDiffAt.comp (x₀, (0 : ℝ)) hv1
  have hD : ContDiffAt ℝ 1
      (fun p => (Φ p).2.coprod (toSpanSingleton ℝ (f (Φ p).1))) (x₀, (0 : ℝ)) := by
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hC1.snd.clm_comp contDiffAt_const).add (hspan.clm_comp contDiffAt_const)
  refine ⟨δ, Φ, hδ, hc, ?_, h0, hd⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨_, ⟨_, hW, ?_⟩, hD⟩
  intro p hp
  exact (SmoothFieldJointC1.joint_strict_derivative ho hc.snd hv
    (fun q hq => (hd q.1 hq.1 q.2 hq.2).1)
    (fun q hq => (hd q.1 hq.1 q.2 hq.2).2.2) hp).hasFDerivAt

end SteklovLean.SmoothFieldJointC2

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
/-- Joint C2 regularity at the initial phase point of a locally constructed
intrinsic geodesic flow. -/
theorem exists_joint_C2_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (Φ : (E × E) × ℝ → (E × E) × ((E × E) →L[ℝ] (E × E))),
      0 < δ ∧ ContinuousOn Φ (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffAt ℝ 2 (fun p => (Φ p).1) ((x, v), (0 : ℝ)) ∧
      (∀ q ∈ ball (x, v) δ, Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (E × E))) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (q, t)).2 q ∧
        (Φ (q, t)).1.1 ∈ chartU I c ∧
        HasDerivAt (fun s => (Φ (q, s)).1) (spray I c (Φ (q, t)).1) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, Φ, hδ, hc, hC2, h0, hder⟩ :=
    SmoothFieldJointC2.exists_joint_C2_family (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  refine ⟨δ, Φ, hδ, hc, hC2, h0, ?_⟩
  intro q hq t ht
  exact ⟨(hder q hq t ht).1, (hder q hq t ht).2.1.1, (hder q hq t ht).2.2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldJointC2.exists_C1_derivative_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldJointC2.exists_C1_derivative_family

/-- info: 'SteklovLean.SmoothFieldJointC2.exists_joint_C2_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldJointC2.exists_joint_C2_family

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_joint_C2_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_joint_C2_geodesic_flow
