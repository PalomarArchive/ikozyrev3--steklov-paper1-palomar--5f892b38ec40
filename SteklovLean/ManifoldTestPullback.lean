module

public import SteklovLean.InteriorCompactPhysicalGreen

@[expose] public section

/-! # Compact physical tests from a genuine manifold coordinate chart

A compact test supported in the coordinate target pulls back to a globally
C1 function on the original manifold by zero extension. Its support stays
inside the actual chart source and its differential is the genuine chain rule.
-/
noncomputable section
open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.ManifoldTestPullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (e : OpenPartialHomeomorph M E) (φ : E → ℝ)

/-- The literal coordinate test, extended by zero on the original surface. -/
def pullback : M → ℝ := e.source.indicator (φ ∘ e)

omit [NormedSpace ℝ E] [T2Space M] in
private theorem read {p : M} (hp : p ∈ e.source) : pullback e φ p = φ (e p) := by
  simp only [pullback, indicator_of_mem hp, comp_apply]

omit [NormedSpace ℝ E] [T2Space M] in
private theorem off {p : M} (hp : p ∉ e.source) : pullback e φ p = 0 := by
  simp only [pullback, indicator_of_notMem hp]

omit [NormedSpace ℝ E] [T2Space M] in
private theorem local_eq {p : M} (hp : p ∈ e.source) : pullback e φ =ᶠ[𝓝 p] φ ∘ e := by
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact read e φ hq

omit [NormedSpace ℝ E] in
private theorem support_image (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    tsupport (pullback e φ) ⊆ e.symm '' tsupport φ := by
  have hK := hc.image_of_continuousOn (e.continuousOn_symm.mono hU)
  apply closure_minimal ?_ hK.isClosed
  intro p hp
  have hs : p ∈ e.source := by
    by_contra hn
    exact hp (off e φ hn)
  refine ⟨e p, subset_tsupport φ ?_, e.left_inv hs⟩
  simpa only [mem_support, read e φ hs] using hp

/-- Compact target tests produce admissible physical C1 tests on the original
manifold, with their literal values and compact support inside the chart source. -/
theorem admissible (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ e.target) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (pullback e φ) ∧ HasCompactSupport (pullback e φ) ∧
      tsupport (pullback e φ) ⊆ e.source ∧
      (∀ p ∈ e.source, pullback e φ p = φ (e p)) := by
  have hs : tsupport (pullback e φ) ⊆ e.source := by
    rintro p hp
    obtain ⟨y, hy, rfl⟩ := support_image e φ hc hU hp
    exact e.map_target (hU hy)
  refine ⟨?_, ?_, hs, fun _ hp ↦ read e φ hp⟩
  · intro p
    by_cases hp : p ∈ e.source
    · exact ((hφ.contDiffAt.contMDiffAt.comp p
        (he.contMDiffAt (e.open_source.mem_nhds hp))).congr_of_eventuallyEq (local_eq e φ hp))
    · have hn : p ∉ tsupport (pullback e φ) := fun h ↦ hp (hs h)
      exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  · exact (hc.image_of_continuousOn (e.continuousOn_symm.mono hU)).of_isClosed_subset
      (isClosed_tsupport _) (support_image e φ hc hU)

omit [T2Space M] in
/-- The actual physical test differential reads the true derivative of the
coordinate test composed with the true manifold differential of the chart. -/
theorem mvfderiv_pullback (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (hφ : ContDiff ℝ 1 φ) {p : M} (hp : p ∈ e.source) :
    mvfderiv I (pullback e φ) p = (fderiv ℝ φ (e p)).comp (mvfderiv I e p) := by
  have hloc := (local_eq e φ hp).mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  unfold mvfderiv
  rw [hloc, mfderiv_comp p (hφ.differentiable one_ne_zero (e p)).mdifferentiableAt
    ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv]
  rfl

/-- The same chain rule when the chart target is a different real normed
space from the model vector space of the manifold. -/
theorem mvfderiv_pullback_general
    {E₁ H₁ W N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [TopologicalSpace N] [ChartedSpace H₁ N]
    {I₁ : ModelWithCorners ℝ E₁ H₁}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₁ : OpenPartialHomeomorph N W) (φ₁ : W → ℝ)
    (he : ContMDiffOn I₁ 𝓘(ℝ, W) 1 e₁ e₁.source)
    (hφ : ContDiff ℝ 1 φ₁) {p : N} (hp : p ∈ e₁.source) :
    mvfderiv I₁ (pullback e₁ φ₁) p =
      (fderiv ℝ φ₁ (e₁ p)).comp (mvfderiv I₁ e₁ p) := by
  have hloc : pullback e₁ φ₁ =ᶠ[𝓝 p] φ₁ ∘ e₁ := by
    filter_upwards [e₁.open_source.mem_nhds hp] with q hq
    simp only [pullback, indicator_of_mem hq, comp_apply]
  have hlocalDeriv := hloc.mfderiv_eq (I := I₁) (I' := 𝓘(ℝ, ℝ))
  unfold mvfderiv
  rw [hlocalDeriv,
    mfderiv_comp p (hφ.differentiable one_ne_zero (e₁ p)).mdifferentiableAt
      ((he.contMDiffAt (e₁.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv]
  rfl

end SteklovLean.ManifoldTestPullback

/-- info: 'SteklovLean.ManifoldTestPullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldTestPullback.pullback

/-- info: 'SteklovLean.ManifoldTestPullback.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldTestPullback.admissible

/-- info: 'SteklovLean.ManifoldTestPullback.mvfderiv_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldTestPullback.mvfderiv_pullback

/-- info: 'SteklovLean.ManifoldTestPullback.mvfderiv_pullback_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldTestPullback.mvfderiv_pullback_general
