module

public import SteklovLean.RiemannianSmoothChristoffel

@[expose] public section

/-! A single local flow on a common initial-data/time neighborhood, with
joint continuity and a uniform Lipschitz bound in initial data. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldLocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unlike separately chosen integral curves, this gives one jointly
continuous family on a common neighborhood, remaining in the prescribed
open domain. The initial-data Lipschitz constant is uniform in time. -/
theorem exists_continuous_local_flow {f : E → E} {x₀ : E} {U : Set E}
    (hf : ContDiffAt ℝ 1 f x₀) (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (α : E × ℝ → E) (L : ℝ≥0), 0 < δ ∧
      ContinuousOn α (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, α (x, 0) = x) ∧
      (∀ t ∈ ball (0 : ℝ) δ, LipschitzOnWith L (fun x => α (x, t)) (ball x₀ δ)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        α (x, t) ∈ U ∧ HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨β, hβ, C, hLip⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  let α : E × ℝ → E := uncurry β
  have hc : ContinuousOn α (closedBall x₀ r ×ˢ Icc (0-ε) (0+ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C _ hLip
    exact fun x hx => HasDerivWithinAt.continuousOn (hβ x hx).2
  have hr' : (0 : ℝ) < r := hr
  have ht0 : (0 : ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith, by linarith⟩
  have hnh : closedBall x₀ (r : ℝ) ×ˢ Icc (0-ε) (0+ε) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds x₀ hr') (Icc_mem_nhds ht0.1 ht0.2)
  have hc0 : ContinuousAt α (x₀, (0 : ℝ)) := hc.continuousAt hnh
  have hinit : α (x₀, 0) = x₀ := (hβ x₀ (mem_closedBall_self hr'.le)).1
  have hpre : α ⁻¹' U ∈ 𝓝 (x₀, (0 : ℝ)) := by
    apply hc0.preimage_mem_nhds
    rw [hinit]
    exact hU.mem_nhds hx
  have hopen : ball x₀ (r : ℝ) ×ˢ Ioo (0-ε) (0+ε) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds x₀ hr') (Ioo_mem_nhds ht0.1 ht0.2)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hopen hpre)
  have hsub : ball x₀ δ ×ˢ ball (0 : ℝ) δ ⊆
      (ball x₀ (r : ℝ) ×ˢ Ioo (0-ε) (0+ε)) ∩ α ⁻¹' U := by
    rw [ball_prod_same]
    exact hδsub
  have hb : ball x₀ δ ⊆ closedBall x₀ (r : ℝ) := by
    intro x hx
    exact ball_subset_closedBall (hsub (a := (x, 0)) ⟨hx, mem_ball_self hδ⟩).1.1
  refine ⟨δ, α, C, hδ, hc.mono ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨ball_subset_closedBall (hsub hp).1.1, Ioo_subset_Icc_self (hsub hp).1.2⟩
  · exact fun x hx => (hβ x (hb hx)).1
  · intro t ht
    exact (hLip t (Ioo_subset_Icc_self (hsub (a := (x₀, t)) ⟨mem_ball_self hδ, ht⟩).1.2)).mono hb
  · intro x hx t ht
    have hs := hsub (a := (x, t)) ⟨hx, ht⟩
    exact ⟨hs.2, ((hβ x (hb hx)).2 t (Ioo_subset_Icc_self hs.1.2)).hasDerivAt
      (Icc_mem_nhds hs.1.2.1 hs.1.2.2)⟩
end SteklovLean.SmoothFieldLocalFlow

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
/-- A single continuous phase-space geodesic flow with one time interval
for all nearby initial positions and velocities. Its initial-data Lipschitz
bound is uniform in time. -/
theorem exists_continuous_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (α : (E × E) × ℝ → E × E) (L : ℝ≥0), 0 < δ ∧
      ContinuousOn α (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, α (q, 0) = q) ∧
      (∀ t ∈ ball (0 : ℝ) δ,
        LipschitzOnWith L (fun q => α (q, t)) (ball (x, v) δ)) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ∈ chartU I c ∧
        HasDerivAt (fun s => α (q, s))
          ((α (q, t)).2, -(chartConnection I c (α (q, t)).1
            (α (q, t)).2 (α (q, t)).2)) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have ho : IsOpen (chartU I c ×ˢ (univ : Set E)) := (isOpen_chartU I c).prod isOpen_univ
  have hs : ContDiffAt ℝ 1 (spray I c) (x, v) :=
    ((smooth_spray I b c).contDiffAt (ho.mem_nhds ⟨hx, mem_univ v⟩)).of_le (by simp)
  obtain ⟨δ, α, L, hδ, hc, h0, hlip, hode⟩ :=
    SmoothFieldLocalFlow.exists_continuous_local_flow hs ho ⟨hx, mem_univ v⟩
  refine ⟨δ, α, L, hδ, hc, h0, hlip, ?_⟩
  intro q hq t ht
  exact ⟨(hode q hq t ht).1.1, (hode q hq t ht).2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldLocalFlow.exists_continuous_local_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldLocalFlow.exists_continuous_local_flow

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_continuous_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_continuous_geodesic_flow
