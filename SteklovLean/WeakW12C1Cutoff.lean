module

public import SteklovLean.WeakW12Cutoff
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-! # Compact C1 cutoffs on the original full weak W12 carrier

The action retains the actual function χf and weak covector χG + f dχ.
Its bound is derived from the compact weight comparison before the input
function, with no smoothness or density assumption on the weak input.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12C1Cutoff
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses WeakW12FieldLimits
open WeakW12CutoffEstimates GenuineWeakW22 MS
open WeakFirstChartSemantics WeakW12Classical ClosableManifold InvariantFieldChartLimits WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

omit [T2Space M] in
/-- A manifold C1 function has a C1 coordinate representative on
its actual open chart domain, regardless of its extension across the chart edge. -/
theorem contDiffOn_chartRep {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) (c : M) :
    ContDiffOn ℝ 1 (chartRep I c χ) (chartU I c) := by
  have hi : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I c).symm (chartU I c) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c).mono (chartU_subset_target I c)
  intro z hz
  have hc := hχ.contMDiffAt.comp z (hi.contMDiffAt ((isOpen_chartU I c).mem_nhds hz))
  exact (hc.contDiffAt.congr_of_eventuallyEq (chartRep_eventuallyEq I c χ hz)).contDiffWithinAt

omit [T2Space M] in
/-- The product has exactly χG + f dχ as its actual weak covector, in every
physical chart. Neither global weighted integrability nor second derivatives
are required for this first-order local identity. -/
theorem mul_contMDiff {f χ : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hf : HasWeakDifferential I μ b f G) (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) :
    HasWeakDifferential I μ b (fun p ↦ χ p * f p)
      (fun p ↦ χ p • G p + f p • mvfderiv I χ p) := by
  intro c i
  apply (WeakC1Multiplier.mul_contDiffOn (hf c i) (isOpen_chartU I c)
    (contDiffOn_chartRep I hχ c)).congr_on
  · intro z hz
    rw [chartRep_eq_of_mem I c χ hz, chartRep_eq_of_mem I c f hz,
      chartRep_eq_of_mem I c (fun p ↦ χ p * f p) hz]
  · intro z hz
    rw [chartRep_eq_of_mem I c χ hz, chartRep_eq_of_mem I c f hz,
      classical_chart_reading I b (hχ.mdifferentiable (by simp)) c i hz]
    simp only [gradientFieldChartReading, add_apply, smul_apply, smul_eq_mul]

variable {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ)
  (hχc : HasCompactSupport χ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hχ hχc hrho hpos

/-- A C1 compact cutoff preserves the whole weak graph, with a uniform
bound in exactly its original two-energy norm. No approximation or Borel
representative of the input is assumed. -/
theorem exists_cutoff_data_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Carrier I μ b rho δ,
    Data I μ b rho δ (fun p ↦ χ p * (raw I μ b u).1 p,
      fun p ↦ χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) ∧
    Real.sqrt (weakLpTerm (fun p ↦ χ p * (raw I μ b u).1 p) (mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (fun p ↦ ‖χ p • (raw I μ b u).2 p +
        (raw I μ b u).1 p • mvfderiv I χ p‖) (mu1 I μ b rho δ) ^ 2) ≤ C * ‖u‖ := by
  obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨D, hD, hd⟩ := compact_weighted_mul_bound I μ b (δ := δ)
    (ContGrad.continuous_dfNorm_of_contMDiff I (hχ.of_le (by simp)))
    (ContGrad.hasCompactSupport_dfNorm I hχc) hrho hpos
  refine ⟨2 * |B| + D, by positivity, ?_⟩
  intro u
  have hw := mul_contMDiff I μ b (data I μ b u).weak hχ
  have hv := bounded_mul (abs_nonneg B) hχ.continuous.aestronglyMeasurable
    (fun p ↦ (hB p).trans (le_abs_self B)) (data I μ b u).value_mem
  have hg := bounded_mul (abs_nonneg B) hχ.continuous.aestronglyMeasurable
    (fun p ↦ (hB p).trans (le_abs_self B)) (data I μ b u).gradient_mem
  have hj := hd (raw I μ b u).1 (data I μ b u).value_mem
  have ht := WeakW12Cutoff.product_covector_norm_le I (raw I μ b u).1 χ (raw I μ b u).2
  have hm : MemLp (fun p ↦ ‖χ p • (raw I μ b u).2 p +
      (raw I μ b u).1 p • mvfderiv I χ p‖) 2 (mu1 I μ b rho δ) := by
    apply (hg.1.norm.add hj.1.norm).of_le (hw.norm_measurable I μ b (Pointwise.wt rho (2 * δ + 2)))
    exact Eventually.of_forall fun p ↦ by
      change ‖‖χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p‖‖ ≤
        ‖‖χ p * ‖(raw I μ b u).2 p‖‖ + ‖Pointwise.dfNorm I χ p * (raw I μ b u).1 p‖‖
      rw [Real.norm_of_nonneg (norm_nonneg (χ p • (raw I μ b u).2 p +
        (raw I μ b u).1 p • mvfderiv I χ p)), Real.norm_of_nonneg (add_nonneg
        (norm_nonneg (χ p * ‖(raw I μ b u).2 p‖))
        (norm_nonneg (Pointwise.dfNorm I χ p * (raw I μ b u).1 p)))]
      exact ht p
  refine ⟨⟨hw, hv.1, hm⟩, ?_⟩
  have hb := InvariantWeakW22.weakLpTerm_le_add_of_pointwise hg.1.norm hj.1.norm
    (fun p ↦ norm_nonneg (χ p * ‖(raw I μ b u).2 p‖))
    (fun p ↦ norm_nonneg (Pointwise.dfNorm I χ p * (raw I μ b u).1 p))
    (fun p ↦ norm_nonneg (χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p)) ht hm.aestronglyMeasurable
  simp only [weakLpTerm, eLpNorm_norm _ hg.1.aestronglyMeasurable,
    eLpNorm_norm _ hj.1.aestronglyMeasurable] at hb
  have hval : weakLpTerm (fun p ↦ χ p * (raw I μ b u).1 p) (mu0 I μ b rho δ) ≤ |B| * ‖u‖ :=
    hv.2.trans (mul_le_mul_of_nonneg_left (value_term_le_norm I μ b u) (abs_nonneg B))
  have hgrad : weakLpTerm (fun p ↦ ‖χ p • (raw I μ b u).2 p +
      (raw I μ b u).1 p • mvfderiv I χ p‖) (mu1 I μ b rho δ) ≤ (|B| + D) * ‖u‖ := by
    calc
      _ ≤ weakLpTerm (fun p ↦ χ p * ‖(raw I μ b u).2 p‖) (mu1 I μ b rho δ) +
          weakLpTerm (fun p ↦ Pointwise.dfNorm I χ p * (raw I μ b u).1 p) (mu1 I μ b rho δ) := hb
      _ ≤ |B| * weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (mu1 I μ b rho δ) +
          D * weakLpTerm (raw I μ b u).1 (mu0 I μ b rho δ) := add_le_add hg.2 hj.2
      _ ≤ |B| * ‖u‖ + D * ‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_left (gradient_term_le_norm I μ b u) (abs_nonneg B))
        (mul_le_mul_of_nonneg_left (value_term_le_norm I μ b u) hD)
      _ = (|B| + D) * ‖u‖ := (add_mul _ _ _).symm
  let a := weakLpTerm (fun p ↦ χ p * (raw I μ b u).1 p) (mu0 I μ b rho δ)
  let c := weakLpTerm (fun p ↦ ‖χ p • (raw I μ b u).2 p +
    (raw I μ b u).1 p • mvfderiv I χ p‖) (mu1 I μ b rho δ)
  have ha0 : 0 ≤ a := weakLpTerm_nonneg _ _
  have hc0 : 0 ≤ c := weakLpTerm_nonneg _ _
  have he : Real.sqrt (a ^ 2 + c ^ 2) ≤ a + c :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg ha0 hc0, by nlinarith [mul_nonneg ha0 hc0]⟩
  exact he.trans (by dsimp only [a, c]; nlinarith [hval, hgrad])

/-- The actual product belongs to the full weak carrier. -/
def cutoffRaw (u : Carrier I μ b rho δ) : Carrier I μ b rho δ :=
  (show ↥(submodule I μ b rho δ) from
    ⟨(fun p ↦ χ p * (raw I μ b u).1 p,
      fun p ↦ χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p),
      ((exists_cutoff_data_bound I μ b hχ hχc hrho hpos).choose_spec.2 u).1⟩)

/-- Literal function and weak differential of cutoff multiplication. -/
theorem raw_cutoffRaw (u : Carrier I μ b rho δ) :
    raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u) =
      (fun p ↦ χ p * (raw I μ b u).1 p,
       fun p ↦ χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) := rfl

/-- The compact C1 product has compactly supported scalar, with unrestricted
physical boundary values. -/
theorem scalar_zero_off_support (u : Carrier I μ b rho δ) {p : M}
    (hp : p ∉ tsupport χ) :
    (raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).1 p = 0 := by
  change χ p * (raw I μ b u).1 p = 0
  rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

/-- For a smooth cutoff this C1 construction equals the original product,
as a full raw weak element with the same covector and norm. -/
theorem cutoffRaw_eq_smooth (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (u : Carrier I μ b rho δ) :
    cutoffRaw I μ b hχ hχc hrho hpos u =
      WeakW12Cutoff.cutoffRaw I μ b hs hχc hrho hpos u := by
  apply Subtype.ext
  rfl

end SteklovLean.WeakW12C1Cutoff

/-- info: 'SteklovLean.WeakW12C1Cutoff.contDiffOn_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.contDiffOn_chartRep

/-- info: 'SteklovLean.WeakW12C1Cutoff.mul_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.mul_contMDiff

/-- info: 'SteklovLean.WeakW12C1Cutoff.exists_cutoff_data_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.exists_cutoff_data_bound

/-- info: 'SteklovLean.WeakW12C1Cutoff.cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.cutoffRaw

/-- info: 'SteklovLean.WeakW12C1Cutoff.raw_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.raw_cutoffRaw

/-- info: 'SteklovLean.WeakW12C1Cutoff.scalar_zero_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.scalar_zero_off_support

/-- info: 'SteklovLean.WeakW12C1Cutoff.cutoffRaw_eq_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Cutoff.cutoffRaw_eq_smooth
