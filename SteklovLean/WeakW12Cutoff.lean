module

public import SteklovLean.WeakW12CutoffEstimates

@[expose] public section

/-! # Compact smooth cutoffs act continuously on full weak W12

The action retains the actual function χf and weak covector χG + f dχ.
Its bound is derived from the compact weight comparison before the input
function, then descends to the full Hausdorff scalar quotient.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Cutoff
open WeakW12Carrier WeakW12Quadratic WeakW12ScalarClasses WeakW12FieldLimits
open WeakW12CutoffEstimates GenuineWeakW22 MS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- The intrinsic product covector is controlled by the two literal scalar
products whose original weighted L² estimates are available. -/
theorem product_covector_norm_le (f χ : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) :
    ‖χ p • G p + f p • mvfderiv I χ p‖ ≤
      ‖χ p * ‖G p‖‖ + ‖Pointwise.dfNorm I χ p * f p‖ := by
  calc
    _ ≤ ‖χ p • G p‖ + ‖f p • mvfderiv I χ p‖ := norm_add_le (χ p • G p) (f p • mvfderiv I χ p)
    _ = _ := by
      rw [dual_norm_smul I p, dual_norm_smul I p]
      simp only [Pointwise.dfNorm, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg (G p)), abs_of_nonneg (norm_nonneg (mvfderiv I χ p)), mul_comm]

variable {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
  (hχc : HasCompactSupport χ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hχ hχc hrho hpos

/-- A smooth compact cutoff preserves the whole weak graph, with a uniform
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
  have hw := WeakW12Multiplier.mul_contMDiff I μ b (data I μ b u).weak hχ
  have hv := bounded_mul (abs_nonneg B) hχ.continuous.aestronglyMeasurable
    (fun p ↦ (hB p).trans (le_abs_self B)) (data I μ b u).value_mem
  have hg := bounded_mul (abs_nonneg B) hχ.continuous.aestronglyMeasurable
    (fun p ↦ (hB p).trans (le_abs_self B)) (data I μ b u).gradient_mem
  have hj := hd (raw I μ b u).1 (data I μ b u).value_mem
  have ht := product_covector_norm_le I (raw I μ b u).1 χ (raw I μ b u).2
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
      ((exists_cutoff_data_bound (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).choose_spec.2 u).1⟩)

/-- Literal function and weak differential of cutoff multiplication. -/
theorem raw_cutoffRaw (u : Carrier I μ b rho δ) :
    raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u) =
      (fun p ↦ χ p * (raw I μ b u).1 p,
       fun p ↦ χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) := rfl

/-- Cutoff multiplication is linear on the original weak representatives. -/
def cutoffLinear : Carrier I μ b rho δ →ₗ[ℝ] Carrier I μ b rho δ where
  toFun := cutoffRaw I μ b hχ hχc hrho hpos
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · funext p
      exact mul_add _ _ _
    · funext p
      change χ p • ((raw I μ b u).2 p + (raw I μ b v).2 p) +
        ((raw I μ b u).1 p + (raw I μ b v).1 p) • mvfderiv I χ p =
        (χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) +
        (χ p • (raw I μ b v).2 p + (raw I μ b v).1 p • mvfderiv I χ p)
      simp only [smul_add, add_smul]
      abel
  map_smul' a u := by
    apply Subtype.ext
    apply Prod.ext
    · funext p
      change χ p * (a * (raw I μ b u).1 p) = a * (χ p * (raw I μ b u).1 p)
      ring
    · funext p
      change χ p • (a • (raw I μ b u).2 p) +
        (a * (raw I μ b u).1 p) • mvfderiv I χ p =
        a • (χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p)
      simp only [smul_add, smul_smul, mul_comm (χ p) a]

/-- The previously derived uniform energy bound makes the raw action continuous. -/
def cutoffRawCLM : Carrier I μ b rho δ →L[ℝ] Carrier I μ b rho δ :=
  (cutoffLinear (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).mkContinuous
    (exists_cutoff_data_bound (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).choose (fun u ↦ by
      change ‖cutoffRaw I μ b hχ hχc hrho hpos u‖ ≤ _
      rw [norm_eq_energyNorm, energyNorm, raw_cutoffRaw]
      exact ((exists_cutoff_data_bound (rho := rho) (δ := δ) I μ b hχ hχc hrho hpos).choose_spec.2 u).2)

/-- Compact smooth multiplication acts continuously on the full weak scalar quotient. -/
def cutoff : WeakW12.Space I μ b rho δ →L[ℝ] WeakW12.Space I μ b rho δ :=
  let T := (SeparationQuotient.mkCLM ℝ (Carrier I μ b rho δ)).comp
    (cutoffRawCLM I μ b hχ hχc hrho hpos)
  SeparationQuotient.liftCLM T (fun _ _ h ↦ (h.map T.continuous).eq)

/-- On every representative the quotient operator is the literal product action. -/
theorem cutoff_mk (u : Carrier I μ b rho δ) :
    cutoff I μ b hχ hχc hrho hpos (SeparationQuotient.mk u) =
      SeparationQuotient.mk (cutoffRaw I μ b hχ hχc hrho hpos u) := rfl


/-- Where the cutoff is locally constant, the actual scalar and covector
are multiplied by that same constant; the differential error term vanishes. -/
theorem cutoffRaw_at_eventually_const (u : Carrier I μ b rho δ) {p : M} {a : ℝ}
    (he : χ =ᶠ[𝓝 p] (fun _ ↦ a)) :
    ((raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).1 p,
     (raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).2 p) =
      (a * (raw I μ b u).1 p, a • (raw I μ b u).2 p) := by
  have hd : mfderiv I 𝓘(ℝ, ℝ) χ p = 0 := by
    rw [he.mfderiv_eq]
    rw [show mfderiv I 𝓘(ℝ, ℝ) (fun _ : M ↦ a) p = 0 from mfderiv_const,
      ContinuousLinearMap.comp_zero]
  have hv : mvfderiv I χ p = 0 := by
    change (NormedSpace.fromTangentSpace (χ p)).toContinuousLinearMap ∘L
      mfderiv I 𝓘(ℝ, ℝ) χ p = 0
    rw [hd]
    exact ContinuousLinearMap.comp_zero _
  change (χ p * (raw I μ b u).1 p,
    χ p • (raw I μ b u).2 p + (raw I μ b u).1 p • mvfderiv I χ p) = _
  rw [he.self_of_nhds, hv, smul_zero, add_zero]

/-- Both actual fields vanish outside the compact support of the cutoff. -/
theorem cutoffRaw_zero_off_support (u : Carrier I μ b rho δ) {p : M}
    (hp : p ∉ tsupport χ) :
    ((raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).1 p,
     (raw I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).2 p) = (0, 0) := by
  have he : χ =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  simpa only [zero_mul, zero_smul] using
    cutoffRaw_at_eventually_const I μ b hχ hχc hrho hpos u he

/-- The scalar L² reading of the quotient operator is the original product. -/
theorem scalar_cutoff_mk (u : Carrier I μ b rho δ) :
    WeakW12.scalar I μ b (cutoff I μ b hχ hχc hrho hpos (SeparationQuotient.mk u)) =
      ((data I μ b (cutoffRaw I μ b hχ hχc hrho hpos u)).value_mem).toLp
        (fun p ↦ χ p * (raw I μ b u).1 p) := rfl

end SteklovLean.WeakW12Cutoff

/-- info: 'SteklovLean.WeakW12Cutoff.product_covector_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.product_covector_norm_le

/-- info: 'SteklovLean.WeakW12Cutoff.exists_cutoff_data_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.exists_cutoff_data_bound

/-- info: 'SteklovLean.WeakW12Cutoff.cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoffRaw

/-- info: 'SteklovLean.WeakW12Cutoff.raw_cutoffRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.raw_cutoffRaw

/-- info: 'SteklovLean.WeakW12Cutoff.cutoffLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoffLinear

/-- info: 'SteklovLean.WeakW12Cutoff.cutoffRawCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoffRawCLM

/-- info: 'SteklovLean.WeakW12Cutoff.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoff

/-- info: 'SteklovLean.WeakW12Cutoff.cutoff_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoff_mk

/-- info: 'SteklovLean.WeakW12Cutoff.cutoffRaw_at_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoffRaw_at_eventually_const

/-- info: 'SteklovLean.WeakW12Cutoff.cutoffRaw_zero_off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.cutoffRaw_zero_off_support

/-- info: 'SteklovLean.WeakW12Cutoff.scalar_cutoff_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Cutoff.scalar_cutoff_mk
