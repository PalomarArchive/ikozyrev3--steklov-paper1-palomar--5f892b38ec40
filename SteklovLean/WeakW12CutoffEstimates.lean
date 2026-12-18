module

public import SteklovLean.WeakW12Multiplier

@[expose] public section

/-! # Weighted estimates for cutoff multiplication on the full weak graph

The input scalar is only an L2 representative. Compact comparison of the
original weights gives the norm bound without a Borel representative premise.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12CutoffEstimates
open GenuineWeakW22 MS

/-- A bounded measurable scalar multiplier preserves L² and has the literal
bound on the real L² term. The input only has its original a.e. measurability. -/
theorem bounded_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ψ f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : AEStronglyMeasurable ψ ν)
    (hb : ∀ x, ‖ψ x‖ ≤ C) (hf : MemLp f 2 ν) :
    MemLp (fun x ↦ ψ x * f x) 2 ν ∧
      weakLpTerm (fun x ↦ ψ x * f x) ν ≤ C * weakLpTerm f ν := by
  have hd : ∀ᵐ x ∂ν, ‖ψ x * f x‖ ≤ ‖(C • f) x‖ := Eventually.of_forall fun x ↦ by
    change ‖ψ x * f x‖ ≤ ‖C * f x‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs C, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x))
  have hm := hψ.mul hf.aestronglyMeasurable
  refine ⟨MemLp.of_le (hf.const_smul C) hm hd, ?_⟩
  have hn : weakLpTerm (fun x ↦ ψ x * f x) ν ≤ weakLpTerm (C • f) ν :=
    ENNReal.toReal_mono (hf.const_smul C).eLpNorm_ne_top (eLpNorm_mono_ae hm hd)
  apply hn.trans_eq
  simp only [weakLpTerm, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.enorm_eq_ofReal_abs, abs_of_nonneg hC, ENNReal.toReal_ofReal hC]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- On each compact set the first weighted measure is dominated by a
finite multiple of the zeroth, with the constant chosen before the input. -/
theorem mu1_restrict_le_mu0 (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ (mu1 I μ b rho δ).restrict K ≤
      ENNReal.ofReal C • (mu0 I μ b rho δ).restrict K := by
  obtain ⟨C, hC, hb⟩ := Cutoff.wt_add_two_le_on_compact (M := M) rho δ hrho hpos hK
  refine ⟨C, hC, ?_⟩
  rw [mu1, mu0, restrict_withDensity hK.measurableSet,
    restrict_withDensity hK.measurableSet,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  exact ae_restrict_of_forall_mem hK.measurableSet hb

/-- A compact continuous multiplier transfers the full zeroth L² slot to
the first slot with a uniform derived bound. No global weight comparison or
pointwise Borel measurability of the input is required. -/
theorem compact_weighted_mul_bound {ψ : M → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, MemLp f 2 (mu0 I μ b rho δ) →
      MemLp (fun p ↦ ψ p * f p) 2 (mu1 I μ b rho δ) ∧
      weakLpTerm (fun p ↦ ψ p * f p) (mu1 I μ b rho δ) ≤
        C * weakLpTerm f (mu0 I μ b rho δ) := by
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψ
  obtain ⟨D, hD, hμ⟩ := mu1_restrict_le_mu0 I μ b (δ := δ) hrho hpos hψc
  let R : ℝ≥0∞ := ENNReal.ofReal D ^ (1 / (2 : ℝ≥0∞)).toReal
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨R.toReal * |B|, mul_nonneg ENNReal.toReal_nonneg (abs_nonneg B), ?_⟩
  intro f hf
  have hp := bounded_mul (abs_nonneg B) hψ.aestronglyMeasurable
    (fun p ↦ (hB p).trans (le_abs_self B)) hf
  have hs : support (fun p ↦ ψ p * f p) ⊆ tsupport ψ :=
    (support_mul_subset_left ψ f).trans (subset_tsupport ψ)
  have hl := (hp.1.restrict (tsupport ψ)).of_measure_le_smul ENNReal.ofReal_ne_top hμ
  have hm : MemLp (fun p ↦ ψ p * f p) 2 (mu1 I μ b rho δ) := by
    have hi := (memLp_indicator_iff_restrict hψc.measurableSet.nullMeasurableSet).mpr hl
    rw [indicator_eq_self.mpr hs] at hi
    exact hi
  have hn : weakLpTerm (fun p ↦ ψ p * f p) (mu1 I μ b rho δ) ≤
      R.toReal * weakLpTerm (fun p ↦ ψ p * f p) (mu0 I μ b rho δ) := by
    have he := eLpNorm_le_of_measure_le_smul (f := fun p ↦ ψ p * f p) (p := 2) hμ
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hR (hp.1.restrict (tsupport ψ)).eLpNorm_ne_top) he
    simpa only [smul_eq_mul, ENNReal.toReal_mul, eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hs,
      eLpNorm_restrict_eq_of_support_subset hp.1.aestronglyMeasurable hs,
      weakLpTerm, R] using ht
  refine ⟨hm, hn.trans ?_⟩
  calc
    R.toReal * weakLpTerm (fun p ↦ ψ p * f p) (mu0 I μ b rho δ) ≤
        R.toReal * (|B| * weakLpTerm f (mu0 I μ b rho δ)) :=
      mul_le_mul_of_nonneg_left hp.2 ENNReal.toReal_nonneg
    _ = (R.toReal * |B|) * weakLpTerm f (mu0 I μ b rho δ) := (mul_assoc _ _ _).symm

end SteklovLean.WeakW12CutoffEstimates

/-- info: 'SteklovLean.WeakW12CutoffEstimates.bounded_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffEstimates.bounded_mul

/-- info: 'SteklovLean.WeakW12CutoffEstimates.mu1_restrict_le_mu0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffEstimates.mu1_restrict_le_mu0

/-- info: 'SteklovLean.WeakW12CutoffEstimates.compact_weighted_mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CutoffEstimates.compact_weighted_mul_bound
