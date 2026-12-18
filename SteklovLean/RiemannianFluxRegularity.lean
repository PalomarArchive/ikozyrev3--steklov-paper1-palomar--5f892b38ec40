module

public import SteklovLean.RiemannianChartFlux
public import SteklovLean.DetOneQuadratic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # Intrinsic C¹ flux coefficients and uniform chart bounds
All regularity and ellipticity hypotheses are derived from the genuine C¹
metric. The full chart target, including its boundary, is retained in the
within-derivative and difference-quotient estimates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianFluxRegularity
open RiemannianChartArea RiemannianChartFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- Regularity of each entry follows from the actual C¹ metric and chart frame. -/
theorem contMDiffAt_gram (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ chartGram I b c q i j) p := by
  let τ := trivializationAt E (TangentSpace I) c
  have h := RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame τ b I i j
    (RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := 1) hp i)
    (RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := 1) hp j)
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact chartGram_eq_frame_gram I b c q hq i j

theorem contMDiffAt_det_gram (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ (chartGram I b c q).det) p := by
  have h := ((contMDiffAt_gram I b c p hp 0 0).mul (contMDiffAt_gram I b c p hp 1 1)).sub
    ((contMDiffAt_gram I b c p hp 0 1).mul (contMDiffAt_gram I b c p hp 1 0))
  simpa only [Matrix.det_fin_two, Pi.mul_apply] using h

theorem contMDiffAt_area (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (area I b c) p :=
  (Real.contDiffAt_sqrt (n := 1)
    (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp)).ne').contMDiffAt.comp p
      (contMDiffAt_det_gram I b c p hp)

theorem contMDiffAt_fluxCoeff (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fluxCoeff I b c i j) p := by
  have hadj : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ (chartGram I b c q).adjugate i j) p := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two]
    · exact contMDiffAt_gram I b c p hp 1 1
    · exact (contMDiffAt_gram I b c p hp 0 1).neg
    · exact (contMDiffAt_gram I b c p hp 1 0).neg
    · exact contMDiffAt_gram I b c p hp 0 0
  apply (hadj.div₀ (contMDiffAt_area I b c p hp) (area_pos I b c p hp).ne').congr_of_eventuallyEq
  filter_upwards [(chartAt H c).open_source.mem_nhds hp] with q hq
  exact fluxCoeff_eq_adjugate_div I b c q hq i j

/-- Uniform ellipticity on each compact, including points of the physical boundary. -/
theorem elliptic_on_compact {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ ξ : Fin 2 → ℝ,
      ξ 0 ^ 2 + ξ 1 ^ 2 ≤ C * (∑ i, ∑ j, ξ i * fluxCoeff I b c i j p * ξ j) := by
  have ht : ContinuousOn (fun p ↦ fluxCoeff I b c 0 0 p + fluxCoeff I b c 1 1 p) K := by
    intro p hp
    exact ((contMDiffAt_fluxCoeff I b c p (hKS hp) 0 0).continuousAt.add
      (contMDiffAt_fluxCoeff I b c p (hKS hp) 1 1).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ht
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp ξ
  have hq : 0 ≤ ∑ i, ∑ j, ξ i * fluxCoeff I b c i j p * ξ j := by
    by_cases hx : ξ = 0
    · simp [hx]
    · exact (quadratic_pos I b c p (hKS hp) ξ hx).le
  have htrace : fluxCoeff I b c 0 0 p + fluxCoeff I b c 1 1 p ≤ max C 1 :=
    (le_abs_self _).trans ((hC p hp).trans (le_max_left _ _))
  have h := DetOneQuadratic.lower (fluxMatrix I b c p)
    (fluxCoeff_symm I b c p 1 0) (det_fluxMatrix I b c p (hKS hp)) ξ
  exact h.trans (mul_le_mul_of_nonneg_right htrace hq)

/-- C¹ regularity is valid on the entire genuine chart target. -/
theorem regular (i j : Fin 2) :
    ContDiffOn ℝ 1 ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) (extChartAt I c).target := by
  intro y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  exact ((contMDiffAt_fluxCoeff I b c _ hp i j).comp_contMDiffWithinAt y
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c y hy)).contDiffWithinAt

/-- The actual full-target derivatives are uniformly bounded on a compact. -/
theorem derivative_bound {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖fderivWithin ℝ ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm)
        (extChartAt I c).target x‖ ≤ C := by
  have hd := (regular I b c i j).continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target c) le_rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hd.mono hKT)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

theorem on_convex_compact {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fluxCoeff I b c i j ((extChartAt I c).symm y) -
        fluxCoeff I b c i j ((extChartAt I c).symm x)‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC, hd⟩ := derivative_bound I b c hK hKT i j
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ ((regular I b c i j).differentiableOn one_ne_zero z (hKT hz)).hasFDerivWithinAt.mono hKT)
    hd hx hy

/-- The bound is independent of the nonzero difference-quotient step. -/
theorem difference_quotient {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x v : E) (h : ℝ), h ≠ 0 → x ∈ K → x + h • v ∈ K →
      ‖(fluxCoeff I b c i j ((extChartAt I c).symm (x + h • v)) -
        fluxCoeff I b c i j ((extChartAt I c).symm x)) / h‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := on_convex_compact I b c hK hconv hKT i j
  refine ⟨C, hC, ?_⟩
  intro x v h hh hx hy
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hh)).mpr
  simpa only [add_sub_cancel_left, norm_smul, mul_assoc, mul_comm, mul_left_comm] using
    hb x hx (x + h • v) hy

end SteklovLean.RiemannianFluxRegularity

/-- info: 'SteklovLean.RiemannianFluxRegularity.elliptic_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxRegularity.elliptic_on_compact

/-- info: 'SteklovLean.RiemannianFluxRegularity.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxRegularity.regular

/-- info: 'SteklovLean.RiemannianFluxRegularity.difference_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFluxRegularity.difference_quotient
