module

public import SteklovLean.SmoothFieldControlledVariation

@[expose] public section

/-! Two-sided variational control, using the time rescaling s ↦ t*s on
[0,1]. The same constructed family works for both signs of t. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldTwoSidedVariation
open SmoothFieldTaylorRemainder SmoothFieldControlledVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mul_mem_uIcc_zero (t s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t*s ∈ uIcc 0 t := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht]
    constructor <;> nlinarith [hs.1, hs.2]
  · rw [uIcc_of_ge ht]
    constructor <;> nlinarith [hs.1, hs.2]

/-- A single Gronwall estimate for either sign of time. -/
theorem norm_le_gronwall_rescaled {e e' : ℝ → E} {t K R : ℝ}
    (he : ∀ s ∈ uIcc 0 t, HasDerivAt e (e' s) s) (h0 : e 0 = 0)
    (hb : ∀ s ∈ uIcc 0 t, ‖e' s‖ ≤ K * ‖e s‖ + R) :
    ‖e t‖ ≤ gronwallBound 0 (|t| * K) (|t| * R) 1 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => e (t*s)) (t • e' (t*s)) s := by
    intro s hs
    exact (he (t*s) (mul_mem_uIcc_zero t s hs)).scomp s (by simpa using (hasDerivAt_id s).const_mul t)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (δ := 0) (K := |t| * K) (ε := |t| * R)
    (by simp [h0])
    (fun s hs => ?_) 1 (by simp)
  · simpa only [mul_one, sub_zero] using h
  · rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (K * ‖e (t*s)‖ + R) := mul_le_mul_of_nonneg_left
        (hb (t*s) (mul_mem_uIcc_zero t s (Ico_subset_Icc_self hs))) (abs_nonneg t)
      _ = _ := by ring

/-- Defect control for the original and variational equations on either
side of zero, without changing the flow or its variational operator. -/
theorem error_le_gronwall_rescaled {f : E → E} {α β : ℝ → E} {J : ℝ → E →L[ℝ] E}
    {t K R : ℝ}
    (hα : ∀ s ∈ uIcc 0 t, HasDerivAt α (f (α s)) s)
    (hβ : ∀ s ∈ uIcc 0 t, HasDerivAt β (f (β s)) s)
    (hJ : ∀ s ∈ uIcc 0 t, HasDerivAt J ((fderiv ℝ f (α s)).comp (J s)) s)
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ E)
    (hK : ∀ s ∈ uIcc 0 t, ‖fderiv ℝ f (α s)‖ ≤ K)
    (hR : ∀ s ∈ uIcc 0 t,
      ‖f (β s) - f (α s) - (fderiv ℝ f (α s)) (β s - α s)‖ ≤ R) :
    ‖β t - α t - J t (β 0 - α 0)‖ ≤ gronwallBound 0 (|t| * K) (|t| * R) 1 := by
  let e := fun s => β s - α s - J s (β 0 - α 0)
  let e' := fun s => (fderiv ℝ f (α s)) (e s) +
    (f (β s) - f (α s) - (fderiv ℝ f (α s)) (β s - α s))
  apply norm_le_gronwall_rescaled (e' := e')
    (fun s hs => SmoothFieldVariationalFlow.error_hasDerivAt (β 0 - α 0)
      (hα s hs) (hβ s hs) (hJ s hs))
  · simp [e, hJ0]
  · intro s hs
    calc
      ‖e' s‖ ≤ ‖(fderiv ℝ f (α s)) (e s)‖ +
          ‖f (β s) - f (α s) - (fderiv ℝ f (α s)) (β s - α s)‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ f (α s)‖ * ‖e s‖ + R :=
        add_le_add ((fderiv ℝ f (α s)).le_opNorm _) (hR s hs)
      _ ≤ K * ‖e s‖ + R := add_le_add
        (mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _)) le_rfl

/-- The same variational family is differentiable in initial data for
every time in an open interval around zero. -/
theorem exists_differentiable_variational_family [CompleteSpace E] {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (x, t)).2 x ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t ∧
        HasDerivAt (fun s => (Φ (x, s)).2)
          ((fderiv ℝ f (Φ (x, t)).1).comp (Φ (x, t)).2) t := by
  obtain ⟨δ, K, C, Φ, hδ, hc, h0, hode, hrem⟩ := exists_controlled_family hU hf hx
  refine ⟨δ, Φ, hδ, hc, h0, ?_⟩
  intro x hx t ht
  have hs : ∀ s ∈ uIcc (0 : ℝ) t, s ∈ ball (0 : ℝ) δ := by
    intro s hs
    have ht' : -δ < t ∧ t < δ := by
      simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt] using ht
    simp only [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    rcases mem_uIcc.mp hs with hs | hs <;> constructor <;> linarith [hs.1, hs.2]
  refine ⟨?_, (hode x hx t ht).1, (hode x hx t ht).2.2⟩
  apply hasFDerivAt_of_quadratic_error (C := gronwallBound 0 (|t| * K) (|t| * C) 1)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have he := error_le_gronwall_rescaled (f := f) (t := t) (K := K)
    (R := C * ‖y - x‖ ^ 2)
    (fun s hs' => (hode x hx s (hs s hs')).2.2.1)
    (fun s hs' => (hode y hy s (hs s hs')).2.2.1)
    (fun s hs' => (hode x hx s (hs s hs')).2.2.2)
    (congrArg Prod.snd (h0 x hx))
    (fun s hs' => (hode x hx s (hs s hs')).2.1)
    (fun s hs' => hrem x hx y hy s (hs s hs'))
  simpa only [h0 x hx, h0 y hy, mul_assoc, ← gronwall_zero_mul] using he

theorem exists_differentiable_family [CompleteSpace E] {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (x, t)).2 x ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t := by
  obtain ⟨δ, Φ, hδ, hc, h0, hder⟩ := exists_differentiable_variational_family hU hf hx
  exact ⟨δ, Φ, hδ, hc, h0, fun x hx t ht =>
    ⟨(hder x hx t ht).1, (hder x hx t ht).2.1, (hder x hx t ht).2.2.1⟩⟩

end SteklovLean.SmoothFieldTwoSidedVariation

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
intrinsic geodesic flow for both signs of time. -/
theorem exists_differentiable_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (Φ : (E × E) × ℝ → (E × E) × ((E × E) →L[ℝ] (E × E))),
      0 < δ ∧ ContinuousOn Φ (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (E × E))) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasFDerivAt (fun y => (Φ (y, t)).1) (Φ (q, t)).2 q ∧
        (Φ (q, t)).1.1 ∈ chartU I c ∧
        HasDerivAt (fun s => (Φ (q, s)).1) (spray I c (Φ (q, t)).1) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, Φ, hδ, hc, h0, hder⟩ :=
    SmoothFieldTwoSidedVariation.exists_differentiable_family (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  refine ⟨δ, Φ, hδ, hc, h0, ?_⟩
  intro q hq t ht
  exact ⟨(hder q hq t ht).1, (hder q hq t ht).2.1.1, (hder q hq t ht).2.2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldTwoSidedVariation.norm_le_gronwall_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldTwoSidedVariation.norm_le_gronwall_rescaled

/-- info: 'SteklovLean.SmoothFieldTwoSidedVariation.error_le_gronwall_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldTwoSidedVariation.error_le_gronwall_rescaled

/-- info: 'SteklovLean.SmoothFieldTwoSidedVariation.exists_differentiable_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldTwoSidedVariation.exists_differentiable_family

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_differentiable_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_differentiable_geodesic_flow
