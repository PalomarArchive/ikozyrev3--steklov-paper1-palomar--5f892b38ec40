module

public import SteklovLean.WeightedL2PhysicalLimit
public import SteklovLean.InvariantWeakW22

@[expose] public section

/-! # Physical first-order bounds for limits of the original weak W22 carrier -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.InvariantWeakPhysicalFirstLimit
open GenuineWeakW22 InvariantWeakW22 InvariantWeakW22T

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {A : WeakW22Atlas (M := M) I}

local notation "X" => InvariantWeakW22T I μ b rho δ hE A
local notation "ν" => Pointwise.riemannianMeasure (M := M) I μ b

theorem value_term_le_norm (u : X) :
    weakLpTerm (raw I μ b u).fn (MS.mu0 I μ b rho δ) ≤ ‖u‖ := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  have h1 := weakLpTerm_nonneg (invariantGradientNorm I (raw I μ b u)) (MS.mu1 I μ b rho δ)
  have h2 := weakLpTerm_nonneg (invariantHessianNorm I hE (raw I μ b u)) (MS.mu2 I μ b rho δ)
  linarith

theorem gradient_term_le_norm (u : X) :
    weakLpTerm (invariantGradientNorm I (raw I μ b u)) (MS.mu1 I μ b rho δ) ≤ ‖u‖ := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm]
  have h0 := weakLpTerm_nonneg (raw I μ b u).fn (MS.mu0 I μ b rho δ)
  have h2 := weakLpTerm_nonneg (invariantHessianNorm I hE (raw I μ b u)) (MS.mu2 I μ b rho δ)
  linarith

/-- The scalar norm of the differential is a Lipschitz reading; the actual
covectors, rather than their norms, are subtracted on the controlling side. -/
theorem gradientNorm_difference_term_le (u v : X) :
    weakLpTerm (invariantGradientNorm I (raw I μ b u) - invariantGradientNorm I (raw I μ b v))
      (MS.mu1 I μ b rho δ) ≤ ‖u - v‖ := by
  have he : eLpNorm
      (invariantGradientNorm I (raw I μ b u) - invariantGradientNorm I (raw I μ b v))
      2 (MS.mu1 I μ b rho δ) ≤
      eLpNorm (invariantGradientNorm I (raw I μ b (u - v))) 2 (MS.mu1 I μ b rho δ) := by
    apply eLpNorm_mono_ae
      ((data I μ b u).gradient_mem.sub (data I μ b v).gradient_mem).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    change ‖‖(raw I μ b u).gradient p‖ - ‖(raw I μ b v).gradient p‖‖ ≤
      ‖‖(raw I μ b u).gradient p - (raw I μ b v).gradient p‖‖
    rw [Real.norm_of_nonneg (norm_nonneg
      ((raw I μ b u).gradient p - (raw I μ b v).gradient p))]
    simpa only [Real.norm_eq_abs] using
      abs_norm_sub_norm_le ((raw I μ b u).gradient p) ((raw I μ b v).gradient p)
  exact (ENNReal.toReal_mono (data I μ b (u - v)).gradient_mem.eLpNorm_ne_top he).trans
    (gradient_term_le_norm I μ b (u - v))

theorem value_difference_tendsto {u : ℕ → X} {v : X}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n ↦ weakLpTerm ((raw I μ b (u n)).fn - (raw I μ b v).fn)
      (MS.mu0 I μ b rho δ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n ↦ ‖u n - v‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hu
  exact squeeze_zero (fun _ ↦ weakLpTerm_nonneg _ _)
    (fun n ↦ value_term_le_norm I μ b (u n - v)) hn

theorem gradientNorm_difference_tendsto {u : ℕ → X} {v : X}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n ↦ weakLpTerm
      (invariantGradientNorm I (raw I μ b (u n)) - invariantGradientNorm I (raw I μ b v))
      (MS.mu1 I μ b rho δ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n ↦ ‖u n - v‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hu
  exact squeeze_zero (fun _ ↦ weakLpTerm_nonneg _ _)
    (fun n ↦ gradientNorm_difference_term_le I μ b (u n) v) hn

/-- Uniform physical first-order bounds pass to the SAME weak W22 limit.
The harmless factor two comes from applying Fatou separately to the two slots. -/
theorem physical_memLp_and_bound {u : ℕ → X} {v : X}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : Tendsto u atTop (𝓝 v))
    (hv : ∀ n, MemLp (raw I μ b (u n)).fn 2 ν)
    (hg : ∀ n, MemLp (invariantGradientNorm I (raw I μ b (u n))) 2 ν)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n, weakLpTerm (raw I μ b (u n)).fn ν +
      weakLpTerm (invariantGradientNorm I (raw I μ b (u n))) ν ≤ B) :
    MemLp (raw I μ b v).fn 2 ν ∧
      MemLp (invariantGradientNorm I (raw I μ b v)) 2 ν ∧
      weakLpTerm (raw I μ b v).fn ν +
        weakLpTerm (invariantGradientNorm I (raw I μ b v)) ν ≤ 2 * B := by
  have hac (s : ℝ) : ν ≪ (ν).withDensity (Pointwise.wt rho s) :=
    withDensity_absolutelyContinuous' (Pointwise.measurable_wt hrho s).aemeasurable
      (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) s).ne')
  obtain ⟨hvm, hvb⟩ := WeightedL2PhysicalLimit.memLp_and_bound (hac (2 * δ))
    (fun n ↦ (data I μ b (u n)).value_mem) (data I μ b v).value_mem
    (value_difference_tendsto I μ b hu) hv hB
    (fun n ↦ (le_add_of_nonneg_right (weakLpTerm_nonneg _ _)).trans (hbound n))
  obtain ⟨hgm, hgb⟩ := WeightedL2PhysicalLimit.memLp_and_bound (hac (2 * δ + 2))
    (fun n ↦ (data I μ b (u n)).gradient_mem) (data I μ b v).gradient_mem
    (gradientNorm_difference_tendsto I μ b hu) hg hB
    (fun n ↦ (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)).trans (hbound n))
  exact ⟨hvm, hgm, by linarith⟩

/-- Zero outside a fixed set persists for the actual scalar and covector a.e. -/
theorem ae_zero_off {u : ℕ → X} {v : X}
    (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (hu : Tendsto u atTop (𝓝 v)) {K : Set M}
    (hv : ∀ n, ∀ᵐ p ∂ν, p ∉ K → (raw I μ b (u n)).fn p = 0)
    (hg : ∀ n, ∀ᵐ p ∂ν, p ∉ K → (raw I μ b (u n)).gradient p = 0) :
    ∀ᵐ p ∂ν, p ∉ K → (raw I μ b v).fn p = 0 ∧ (raw I μ b v).gradient p = 0 := by
  have hac (s : ℝ) : ν ≪ (ν).withDensity (Pointwise.wt rho s) :=
    withDensity_absolutelyContinuous' (Pointwise.measurable_wt hrho s).aemeasurable
      (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) s).ne')
  have hvlim := WeightedL2PhysicalLimit.ae_zero_off (hac (2 * δ))
    (fun n ↦ (data I μ b (u n)).value_mem) (data I μ b v).value_mem
    (value_difference_tendsto I μ b hu) hv
  have hgn : ∀ n, ∀ᵐ p ∂ν, p ∉ K → invariantGradientNorm I (raw I μ b (u n)) p = 0 := by
    intro n
    filter_upwards [hg n] with p hp
    intro hK
    change ‖(raw I μ b (u n)).gradient p‖ = 0
    exact (congrArg norm (hp hK)).trans ContinuousLinearMap.opNorm_zero
  have hglim := WeightedL2PhysicalLimit.ae_zero_off (hac (2 * δ + 2))
    (fun n ↦ (data I μ b (u n)).gradient_mem) (data I μ b v).gradient_mem
    (gradientNorm_difference_tendsto I μ b hu) hgn
  filter_upwards [hvlim, hglim] with p hvp hgp
  intro hK
  have hn : ‖(raw I μ b v).gradient p‖ = 0 := hgp hK
  exact ⟨hvp hK, (norm_eq_zero (E := TangentSpace I p →L[ℝ] ℝ)).mp hn⟩

end SteklovLean.InvariantWeakPhysicalFirstLimit

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.value_term_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.value_term_le_norm

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.gradient_term_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.gradient_term_le_norm

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.gradientNorm_difference_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.gradientNorm_difference_term_le

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.value_difference_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.value_difference_tendsto

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.gradientNorm_difference_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.gradientNorm_difference_tendsto

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.physical_memLp_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.physical_memLp_and_bound

/-- info: 'SteklovLean.InvariantWeakPhysicalFirstLimit.ae_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakPhysicalFirstLimit.ae_zero_off

end AxiomCheck
