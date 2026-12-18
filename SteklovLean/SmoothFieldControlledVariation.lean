module

public import SteklovLean.SmoothFieldTaylorRemainder

@[expose] public section

/-! Simultaneous, source-derived estimates for the constructed variational
family, on one spatial region and one initial-data/time neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldControlledVariation
open SmoothFieldTaylorRemainder SmoothFieldVariationalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_controlled_family {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ K C : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      (∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (x, t)).1 ∈ U ∧ ‖fderiv ℝ f (Φ (x, t)).1‖ ≤ K ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t ∧
        HasDerivAt (fun s => (Φ (x, s)).2)
          ((fderiv ℝ f (Φ (x, t)).1).comp (Φ (x, t)).2) t) ∧
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        ‖f (Φ (y, t)).1 - f (Φ (x, t)).1 -
          (fderiv ℝ f (Φ (x, t)).1) ((Φ (y, t)).1 - (Φ (x, t)).1)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨r, D, hr, hsub, hLip, hTaylor⟩ := exists_local_quadratic_remainder hU hf hx
  let K := ‖fderiv ℝ f x₀‖ + (D : ℝ) * r
  have hnorm : ∀ z ∈ ball x₀ r, ‖fderiv ℝ f z‖ ≤ K := by
    intro z hz
    have hz' : ‖z - x₀‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.mp hz).le
    calc
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x₀‖ + ‖fderiv ℝ f x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ f z - fderiv ℝ f x₀) (fderiv ℝ f x₀)
      _ ≤ (D : ℝ) * ‖z - x₀‖ + ‖fderiv ℝ f x₀‖ :=
        add_le_add (hLip.norm_sub_le hz (mem_ball_self hr)) le_rfl
      _ ≤ K := by dsimp [K]; nlinarith [D.coe_nonneg]
  obtain ⟨δ, Φ, L, hδ, hc, h0, hlip, hode⟩ := exists_lipschitz_variational_family
    isOpen_ball (hf.mono hsub) (mem_ball_self hr)
  refine ⟨δ, K, (D : ℝ) * (L : ℝ) ^ 2, Φ, hδ, hc, h0, ?_, ?_⟩
  · intro x hx t ht
    have h := hode x hx t ht
    exact ⟨hsub h.1, hnorm _ h.1, h.2⟩
  · intro x hx y hy t ht
    apply quadratic_forcing (convex_ball x₀ r)
      (fun z hz => (hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
      hLip (hode x hx t ht).1 (hode y hy t ht).1
    exact (norm_fst_le (Φ (y, t) - Φ (x, t))).trans ((hlip t ht).norm_sub_le hy hx)


lemma gronwall_zero_mul (K C q t : ℝ) :
    gronwallBound 0 K (C * q) t = gronwallBound 0 K C t * q := by
  unfold gronwallBound
  split_ifs <;> ring

/-- The constructed variational operator IS the initial-data derivative
for nonnegative local times. All estimates are derived from the smooth
field; no differentiability of a solution map is assumed. -/
theorem exists_forward_differentiable_family {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t : ℝ, 0 ≤ t → t < δ →
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (x, t)).2 x ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t := by
  obtain ⟨δ, K, C, Φ, hδ, hc, h0, hode, hrem⟩ := exists_controlled_family hU hf hx
  refine ⟨δ, Φ, hδ, hc, h0, ?_⟩
  intro x hx t ht0 ht
  have hs : ∀ s ∈ Icc (0 : ℝ) t, s ∈ ball (0 : ℝ) δ := by
    intro s hs
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] using hs.2.trans_lt ht
  have htball := hs t ⟨ht0, le_rfl⟩
  refine ⟨?_, (hode x hx t htball).1, (hode x hx t htball).2.2.1⟩
  apply hasFDerivAt_of_quadratic_error (C := gronwallBound 0 K C t)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have he := error_le_gronwall (f := f) (a := 0) (b := t) (K := K)
    (R := C * ‖y - x‖ ^ 2)
    (fun s hs' => (hode x hx s (hs s hs')).2.2.1)
    (fun s hs' => (hode y hy s (hs s hs')).2.2.1)
    (fun s hs' => (hode x hx s (hs s hs')).2.2.2)
    (congrArg Prod.snd (h0 x hx))
    (fun s hs' => (hode x hx s (hs s (Ico_subset_Icc_self hs'))).2.1)
    (fun s hs' => hrem x hx y hy s (hs s (Ico_subset_Icc_self hs')))
    t ⟨ht0, le_rfl⟩
  simpa only [h0 x hx, h0 y hy, sub_zero, gronwall_zero_mul] using he

end SteklovLean.SmoothFieldControlledVariation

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
/-- Actual initial-data differentiability of a locally constructed
intrinsic geodesic flow for nonnegative times. -/
theorem exists_forward_differentiable_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (Φ : (E × E) × ℝ → (E × E) × ((E × E) →L[ℝ] (E × E))),
      0 < δ ∧ ContinuousOn Φ (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (E × E))) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t : ℝ, 0 ≤ t → t < δ →
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (q, t)).2 q ∧
        (Φ (q, t)).1.1 ∈ chartU I c ∧
        HasDerivAt (fun s => (Φ (q, s)).1) (spray I c (Φ (q, t)).1) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, Φ, hδ, hc, h0, hder⟩ :=
    SmoothFieldControlledVariation.exists_forward_differentiable_family (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  refine ⟨δ, Φ, hδ, hc, h0, ?_⟩
  intro q hq t ht0 ht
  exact ⟨(hder q hq t ht0 ht).1, (hder q hq t ht0 ht).2.1.1, (hder q hq t ht0 ht).2.2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldControlledVariation.exists_controlled_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldControlledVariation.exists_controlled_family

/-- info: 'SteklovLean.SmoothFieldControlledVariation.exists_forward_differentiable_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldControlledVariation.exists_forward_differentiable_family

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_forward_differentiable_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_forward_differentiable_geodesic_flow
