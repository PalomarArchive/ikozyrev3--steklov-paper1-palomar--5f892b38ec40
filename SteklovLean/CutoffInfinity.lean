module

/-
Cutting off at infinity: density of compactly supported functions in `W^{1,2}_δ`.
-/
public import SteklovLean.PartGlue
public import SteklovLean.ChartDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ContGrad

noncomputable section

namespace SteklovLean.CutoffInfinity

/-! ## 0. Two ℝ≥0∞ conveniences -/

theorem enorm_le_enorm_of_abs_le {a c : ℝ} (h : |a| ≤ |c|) : ‖a‖ₑ ≤ ‖c‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal h

/-- **Dominated convergence for a weighted `L²` seminorm.**  Stated with the limit `0` in `ℝ≥0∞`
(never `.toReal`), and with the pointwise hypothesis in the *eventually zero* form, which is what
a cutoff exhaustion actually provides — this dodges both the finite-measure hypothesis of
`MeasureTheory.tendsto_Lp_finite_of_tendsto_ae` and the uniform integrability of
`MeasureTheory.tendsto_Lp_of_tendsto_ae`. -/
theorem tendsto_eLpNorm_two_of_eventually_zero {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {w : α → ℝ≥0∞} (hw : Measurable w) {F : ℕ → α → ℝ} {bd : α → ℝ}
    (hF : ∀ n, Measurable (F n)) (hb : Measurable bd)
    (hle : ∀ n x, |F n x| ≤ |bd x|)
    (hfin : eLpNorm bd 2 (ν.withDensity w) ≠ ⊤)
    (hzero : ∀ x, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n ↦ eLpNorm (F n) 2 (ν.withDensity w)) atTop (𝓝 0) := by
  have hsq : ∀ n, (eLpNorm (F n) 2 (ν.withDensity w)) ^ (2:ℝ)
      = ∫⁻ x, ‖F n x‖ₑ ^ (2:ℝ) * w x ∂ν := fun n ↦ eLpNorm_two_sq ν (hF n) hw
  have hbsq : (eLpNorm bd 2 (ν.withDensity w)) ^ (2:ℝ)
      = ∫⁻ x, ‖bd x‖ₑ ^ (2:ℝ) * w x ∂ν := eLpNorm_two_sq ν hb hw
  have hfin' : ∫⁻ x, ‖bd x‖ₑ ^ (2:ℝ) * w x ∂ν ≠ ⊤ := by
    rw [← hbsq]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne
  have hdct : Tendsto (fun n ↦ ∫⁻ x, ‖F n x‖ₑ ^ (2:ℝ) * w x ∂ν) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (F := fun n x ↦ ‖F n x‖ₑ ^ (2:ℝ) * w x) (f := fun _ ↦ (0:ℝ≥0∞))
      (fun x ↦ ‖bd x‖ₑ ^ (2:ℝ) * w x)
      (fun n ↦ ((hF n).enorm.pow_const _).mul hw)
      (fun n ↦ Eventually.of_forall fun x ↦
        mul_le_mul' (ENNReal.rpow_le_rpow (enorm_le_enorm_of_abs_le (hle n x))
          (by norm_num)) le_rfl)
      hfin'
      (Eventually.of_forall fun x ↦ ?_)
    · simpa using h
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hzero x] with n hn
      rw [hn]
      simp
  have hcont : Tendsto (fun n ↦ ((eLpNorm (F n) 2 (ν.withDensity w)) ^ (2:ℝ)) ^ ((1:ℝ)/2))
      atTop (𝓝 ((0:ℝ≥0∞) ^ ((1:ℝ)/2))) := by
    refine Filter.Tendsto.ennrpow_const _ ?_
    simpa only [hsq] using hdct
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hcont
  refine hcont.congr fun n ↦ ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **A weighted `L²` bound out of a pointwise comparison of the two weighted integrands.**
The constant `c` and the conclusion are `ℝ≥0∞`-valued throughout: no `.toReal`, so a `c` or an
`eLpNorm` that happened to be infinite cannot silently collapse to `0`. -/
theorem eLpNorm_le_of_pointwise_sq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g h : α → ℝ} (hg : Measurable g) (hh : Measurable h)
    {w₁ w₂ : α → ℝ≥0∞} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hpt : ∀ x, ‖g x‖ₑ ^ (2:ℝ) * w₁ x ≤ c ^ (2:ℝ) * (‖h x‖ₑ ^ (2:ℝ) * w₂ x)) :
    eLpNorm g 2 (ν.withDensity w₁) ≤ c * eLpNorm h 2 (ν.withDensity w₂) := by
  have hc2 : c ^ (2:ℝ) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hc).ne
  have key : (eLpNorm g 2 (ν.withDensity w₁)) ^ (2:ℝ)
      ≤ (c * eLpNorm h 2 (ν.withDensity w₂)) ^ (2:ℝ) := by
    rw [eLpNorm_two_sq ν hg hw₁, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      eLpNorm_two_sq ν hh hw₂, ← lintegral_const_mul' _ _ hc2]
    exact lintegral_mono hpt
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 key

/-! ## 1. The hypothesis: an exhaustion by cutoffs whose *weighted* gradients die -/

/-- **A cutoff exhaustion adapted to the weight `rho`.**

The bound in `grad_le` is the *weighted* one, `rho * |d chi_n| -> 0`, not `|d chi_n| -> 0`.
That is the shape the shifted exponent of the `W^{1,2}_delta` norm is designed for, and it is
the shape the *logarithmic* cutoffs of the paper satisfy; a linear cutoff `psi(|x|/R)` has
`rho * |d chi| ~ 1` and does **not** satisfy it. -/
structure CutoffExhaustion {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    (rho : M → ℝ) where
  /-- the cutoffs -/
  chi : ℕ → M → ℝ
  smooth : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 1 (chi n)
  compact : ∀ n, HasCompactSupport (chi n)
  nonneg : ∀ n x, 0 ≤ chi n x
  le_one : ∀ n x, chi n x ≤ 1
  eventually_one : ∀ x, ∀ᶠ n in atTop, chi n x = 1
  /-- the sequence controlling the *weighted* gradient -/
  grad_bound : ℕ → ℝ
  grad_le : ∀ n x, rho x * dfNorm I (chi n) x ≤ grad_bound n
  grad_tendsto : Tendsto grad_bound atTop (𝓝 0)

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-! ## 2. `chi_n * f` is compactly supported and stays in the carrier -/

set_option linter.unusedSectionVars false in
/-- **(1)** -/
theorem hasCompactSupport_mul (X : CutoffExhaustion I rho) (n : ℕ) (f : M → ℝ) :
    HasCompactSupport (fun x ↦ X.chi n x * f x) :=
  HasCompactSupport.mul_right (f' := f) (X.compact n)

set_option linter.unusedSectionVars false in
/-- **(2)** -/
theorem mem_C1d_mul_chi (X : CutoffExhaustion I rho) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ) (n : ℕ) :
    (fun x ↦ X.chi n x * f x) ∈ C1d I μ b rho δ :=
  SteklovLean.Cutoff.mem_C1d_mul I μ b rho δ (X.smooth n) (X.compact n) hrhoc hrhop hf

/-! ## 3. The `j = 0` term goes to zero -/

set_option linter.unusedSectionVars false in
/-- **(3)**  `‖chi_n f - f‖_{L²(mu0)} → 0`.  Stated in `ℝ≥0∞`; no `.toReal`. -/
theorem tendsto_aTerm (X : CutoffExhaustion I rho) (hrhoc : Continuous rho)
    {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ X.chi n x * f x - f x) 2 (mu0 I μ b rho δ))
      atTop (𝓝 0) := by
  have hfC : Continuous f := hf.1.1.continuous
  refine tendsto_eLpNorm_two_of_eventually_zero (riemannianMeasure (M := M) I μ b)
    (measurable_wt hrhoc.measurable _)
    (fun n ↦ (((X.smooth n).continuous.mul hfC).sub hfC).measurable) hfC.measurable
    (fun n x ↦ ?_) hf.2.1.eLpNorm_ne_top (fun x ↦ ?_)
  · have h1 : X.chi n x * f x - f x = (X.chi n x - 1) * f x := by ring
    rw [h1, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_le]
    refine ⟨by linarith [X.nonneg n x], by linarith [X.le_one n x]⟩
  · filter_upwards [X.eventually_one x] with n hn
    rw [hn, one_mul, sub_self]

/-! ## 4. The `j = 1` term: the two-term split -/

set_option linter.unusedSectionVars false in
/-- `|d(g - 1)|_g = |dg|_g`: subtracting a constant does not change the differential. -/
theorem dfNorm_sub_one {g : M → ℝ} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    dfNorm I (fun y ↦ g y - 1) x = dfNorm I g x := by
  show ‖mvfderiv I (fun y ↦ g y - (1:ℝ)) x‖ = ‖mvfderiv I g x‖
  have h1 : (fun y ↦ g y - (1:ℝ)) = g - (fun _ : M ↦ (1:ℝ)) := rfl
  rw [h1, mvfderiv_sub hg mdifferentiableAt_const, mvfderiv_const, sub_zero]

set_option linter.unusedSectionVars false in
/-- **The pointwise two-term split.**  `∇(χ_n f) − ∇f = (χ_n − 1)∇f + f∇χ_n`, after the triangle
inequality.  Obtained from `SteklovLean.Cutoff.dfNorm_mul_le` applied to the product
`(χ_n − 1) · f` — *not* to `χ_n · f`, which would produce a bound that does not tend to `0`. -/
theorem dfNorm_mul_chi_sub_le (X : CutoffExhaustion I rho) {f : M → ℝ}
    (hf : HasContGrad I f) (n : ℕ) (x : M) :
    dfNorm I (fun y ↦ X.chi n y * f y - f y) x
      ≤ |X.chi n x - 1| * dfNorm I f x + |f x| * dfNorm I (X.chi n) x := by
  have hchiG : HasContGrad I (X.chi n) := hasContGrad_of_contMDiff I (X.smooth n)
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ X.chi n y - 1) x :=
    (hchiG.1 x).sub mdifferentiableAt_const
  have heq : (fun y ↦ X.chi n y * f y - f y) = fun y ↦ (X.chi n y - 1) * f y := by
    funext y; ring
  rw [heq]
  have hmul := SteklovLean.Cutoff.dfNorm_mul_le I hd (hf.1 x)
  rw [dfNorm_sub_one I (hchiG.1 x)] at hmul
  exact hmul

set_option maxHeartbeats 1000000 in
set_option linter.unusedSectionVars false in
/-- **(4)**  `‖ |d(χ_n f − f)|_g ‖_{L²(mu1)} → 0`.

The second summand is the whole point: it is controlled by `f` in `L²(mu0)` — the `j = 0` slot of
the very same norm — and **not** by `f` in `L²(mu1)`.  That is what makes the statement usable for
the growing modes (`x_i`, `log r`, `r cos φ`) which are not in `L²(mu1)`. -/
theorem tendsto_bTerm (X : CutoffExhaustion I rho) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ) :
    Tendsto (fun n ↦ eLpNorm (dfNorm I (fun x ↦ X.chi n x * f x - f x)) 2 (mu1 I μ b rho δ))
      atTop (𝓝 0) := by
  have hfg : HasContGrad I f := hf.1
  have hfC : Continuous f := hfg.1.continuous
  have hdffC : Continuous (dfNorm I f) := hfg.continuous_dfNorm I
  have hdfchiC : ∀ n, Continuous (dfNorm I (X.chi n)) := fun n ↦
    continuous_dfNorm_of_contMDiff I (X.smooth n)
  set A : ℕ → M → ℝ := fun n x ↦ |X.chi n x - 1| * dfNorm I f x with hA
  set B : ℕ → M → ℝ := fun n x ↦ |f x| * dfNorm I (X.chi n) x with hB
  have hAc : ∀ n, Continuous (A n) := fun n ↦
    (((X.smooth n).continuous.sub continuous_const).abs).mul hdffC
  have hBc : ∀ n, Continuous (B n) := fun n ↦ hfC.abs.mul (hdfchiC n)
  have hAnn : ∀ n x, 0 ≤ A n x := fun n x ↦ mul_nonneg (abs_nonneg _) (dfNorm_nonneg I _ x)
  have hBnn : ∀ n x, 0 ≤ B n x := fun n x ↦ mul_nonneg (abs_nonneg _) (dfNorm_nonneg I _ x)
  -- the split, at the level of the seminorm
  have hsplit : ∀ n, eLpNorm (dfNorm I (fun x ↦ X.chi n x * f x - f x)) 2 (mu1 I μ b rho δ)
      ≤ eLpNorm (A n) 2 (mu1 I μ b rho δ) + eLpNorm (B n) 2 (mu1 I μ b rho δ) := by
    intro n
    have hsum : HasContGrad I (fun x ↦ X.chi n x * f x - f x) :=
      HasContGrad.add I (HasContGrad.mul I (hasContGrad_of_contMDiff I (X.smooth n)) hfg) (HasContGrad.neg I hfg)
    have hm := hsum.measurable_dfNorm I
    refine le_trans (eLpNorm_mono (g := A n + B n) hm.aestronglyMeasurable (fun x ↦ ?_))
      (eLpNorm_add_le one_le_two)
    rw [Real.norm_of_nonneg (dfNorm_nonneg I _ x), Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (hAnn n x) (hBnn n x))]
    exact dfNorm_mul_chi_sub_le I rho X hfg n x
  -- first summand: dominated convergence, dominated by `|df|_g`
  have hAt : Tendsto (fun n ↦ eLpNorm (A n) 2 (mu1 I μ b rho δ)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_of_eventually_zero (riemannianMeasure (M := M) I μ b)
      (measurable_wt hrhoc.measurable _) (fun n ↦ (hAc n).measurable) hdffC.measurable
      (fun n x ↦ ?_) hf.2.2.eLpNorm_ne_top (fun x ↦ ?_)
    · show |(|X.chi n x - 1| * dfNorm I f x)| ≤ |dfNorm I f x|
      rw [abs_mul, abs_abs, abs_of_nonneg (dfNorm_nonneg I f x)]
      refine mul_le_of_le_one_left (dfNorm_nonneg I f x) ?_
      rw [abs_le]
      exact ⟨by linarith [X.nonneg n x], by linarith [X.le_one n x]⟩
    · filter_upwards [X.eventually_one x] with n hn
      show |X.chi n x - 1| * dfNorm I f x = 0
      rw [hn]
      simp
  -- second summand: the WEIGHTED gradient bound, paid for out of the `j = 0` slot.
  -- `|f|² · |dχ_n|² · ρ^{2δ+2} = |f|² · (ρ·|dχ_n|)² · ρ^{2δ} ≤ (grad_bound n)² · |f|² · ρ^{2δ}`:
  -- the RISING exponent of the `j = 1` slot is exactly what absorbs the factor `ρ` that the
  -- weighted gradient bound spends.
  have hBle : ∀ n, eLpNorm (B n) 2 (mu1 I μ b rho δ)
      ≤ ‖X.grad_bound n‖ₑ * eLpNorm f 2 (mu0 I μ b rho δ) := by
    intro n
    refine eLpNorm_le_of_pointwise_sq (riemannianMeasure (M := M) I μ b)
      (hBc n).measurable hfC.measurable
      (measurable_wt hrhoc.measurable _) (measurable_wt hrhoc.measurable _)
      (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_ne_top) (fun x ↦ ?_)
    have hd : 0 ≤ dfNorm I (X.chi n) x := dfNorm_nonneg I _ x
    have hrne : (ENNReal.ofReal (rho x)) ≠ 0 := (ENNReal.ofReal_pos.2 (hrhop x)).ne'
    have hBe : ‖B n x‖ₑ = ‖f x‖ₑ * ENNReal.ofReal (dfNorm I (X.chi n) x) := by
      show ‖(|f x| * dfNorm I (X.chi n) x)‖ₑ = _
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg hd,
        ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    -- splitting the RISING weight: `ρ^{2δ+2} = ρ^{2δ} · ρ²`
    have hw : wt rho (2 * δ + 2) x
        = wt rho (2 * δ) x * ENNReal.ofReal (rho x) ^ (2:ℝ) := by
      simp only [wt_apply]
      exact ENNReal.rpow_add _ _ hrne ENNReal.ofReal_ne_top
    -- the weighted gradient bound, in `ℝ≥0∞`
    have hkey : ENNReal.ofReal (dfNorm I (X.chi n) x) * ENNReal.ofReal (rho x)
        ≤ ‖X.grad_bound n‖ₑ := by
      rw [← ENNReal.ofReal_mul hd, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      rw [mul_comm]
      exact X.grad_le n x
    calc ‖B n x‖ₑ ^ (2:ℝ) * wt rho (2 * δ + 2) x
        = (‖f x‖ₑ ^ (2:ℝ) * ENNReal.ofReal (dfNorm I (X.chi n) x) ^ (2:ℝ))
            * (wt rho (2 * δ) x * ENNReal.ofReal (rho x) ^ (2:ℝ)) := by
          rw [hBe, hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      _ = (‖f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x)
            * (ENNReal.ofReal (dfNorm I (X.chi n) x) ^ (2:ℝ)
                * ENNReal.ofReal (rho x) ^ (2:ℝ)) := mul_mul_mul_comm _ _ _ _
      _ = (‖f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x)
            * ((ENNReal.ofReal (dfNorm I (X.chi n) x) * ENNReal.ofReal (rho x)) ^ (2:ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ (‖f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x) * (‖X.grad_bound n‖ₑ ^ (2:ℝ)) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hkey (by norm_num))
      _ = ‖X.grad_bound n‖ₑ ^ (2:ℝ) * (‖f x‖ₑ ^ (2:ℝ) * wt rho (2 * δ) x) := mul_comm _ _
  have hBt : Tendsto (fun n ↦ ‖X.grad_bound n‖ₑ * eLpNorm f 2 (mu0 I μ b rho δ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖X.grad_bound n‖ₑ) atTop (𝓝 0) := by
      simpa using X.grad_tendsto.enorm
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr hf.2.1.eLpNorm_ne_top)
    rw [zero_mul] at h1
    exact h1
  have hsum : Tendsto (fun n ↦ eLpNorm (A n) 2 (mu1 I μ b rho δ)
      + ‖X.grad_bound n‖ₑ * eLpNorm f 2 (mu0 I μ b rho δ)) atTop (𝓝 0) := by
    have h1 := hAt.add hBt
    rw [add_zero] at h1
    exact h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n ↦ by simp) (fun n ↦ (hsplit n).trans (add_le_add le_rfl (hBle n)))

/-! ## 5. Assembly: compactly supported approximation -/

set_option linter.unusedSectionVars false in
/-- **(5)  Cutting off at infinity costs nothing.**  Every member of the carrier is approximated,
in BOTH slots of the `W^{1,2}_δ` norm simultaneously, by a compactly supported member of the
carrier.  The bounds are `ℝ≥0∞`-valued: no `.toReal` anywhere, so an infinite seminorm cannot
masquerade as a small one. -/
theorem exists_compactSupport_approx (X : CutoffExhaustion I rho) (hrhoc : Continuous rho)
    (hrhop : ∀ x, 0 < rho x) {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : M → ℝ, g ∈ C1d I μ b rho δ ∧ HasCompactSupport g ∧
      eLpNorm (fun x ↦ g x - f x) 2 (mu0 I μ b rho δ) < ε ∧
      eLpNorm (dfNorm I (fun x ↦ g x - f x)) 2 (mu1 I μ b rho δ) < ε := by
  have h0 := (tendsto_aTerm I μ b rho δ X hrhoc hf).eventually (gt_mem_nhds hε)
  have h1 := (tendsto_bTerm I μ b rho δ X hrhoc hrhop hf).eventually (gt_mem_nhds hε)
  obtain ⟨n, hn0, hn1⟩ := (h0.and h1).exists
  exact ⟨fun x ↦ X.chi n x * f x, mem_C1d_mul_chi I μ b rho δ X hrhoc hrhop hf n,
    hasCompactSupport_mul I rho X n f, hn0, hn1⟩

end Manifold



/-! ## 6. Anti-vacuity: a LOGARITHMIC cutoff exhaustion on the line

The hypothesis structure is useless if nothing satisfies it, and the *weighted* bound
`rho * |d chi_n| -> 0` is not satisfied by the naive linear cutoff `psi(|x|/R)` (for which
`rho * |d chi| ~ 1`).  What does satisfy it is the logarithmic cutoff, and that is what is built
here on `M = ℝ` with `rho x = sqrt(1 + x^2)`. -/

namespace Witness

open SteklovLean.Pointwise

/-- **The differential is bounded by the ordinary derivative on the line.**  Only `≤` is proved,
which is all the gradient bound needs. -/
theorem dfNorm_le_abs_deriv {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℝ) g x ≤ |deriv g x| := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x := hg.mdifferentiableAt
  have e1 : (g ∘ ↑(extChartAt 𝓘(ℝ, ℝ) x).symm) = g := by
    simp [chartAt_self_eq]
  have e2 : (extChartAt 𝓘(ℝ, ℝ) x) x = x := by
    simp [chartAt_self_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w ↦ ?_
  have hw : mvfderiv 𝓘(ℝ, ℝ) g x w
      = fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, ℝ) x).symm) (extChartAt 𝓘(ℝ, ℝ) x x) w :=
    SteklovLean.ChartDeriv.mvfderiv_eq_fderiv 𝓘(ℝ, ℝ) hmd w
  rw [e1, e2] at hw
  have hnw : ‖w‖ = |(show ℝ from w)| := by
    rw [norm_tangentSpace_vectorSpace (F := ℝ)]
    exact Real.norm_eq_abs _
  have hfd : (fderiv ℝ g x) w = (show ℝ from w) * deriv g x :=
    fderiv_eq_smul_deriv (f := g) (x := x) (show ℝ from w)
  show ‖mvfderiv 𝓘(ℝ, ℝ) g x w‖ ≤ |deriv g x| * ‖w‖
  rw [hw, hnw]
  refine le_of_eq ?_
  calc ‖(fderiv ℝ g x) w‖ = |(show ℝ from w)| * |deriv g x| := by
        rw [hfd, Real.norm_eq_abs, abs_mul]
    _ = |deriv g x| * |(show ℝ from w)| := mul_comm _ _


/-! ### the weight and the logarithmic radius -/

/-- the weight `rho(x) = sqrt(1 + x^2)`: smooth, `≥ 1`, comparable to `|x|` at infinity -/
def rhoR (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

theorem pos_one_add_sq (x : ℝ) : (0:ℝ) < 1 + x ^ 2 := by positivity

theorem one_le_rhoR (x : ℝ) : 1 ≤ rhoR x := by
  have h : (1:ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt h

theorem rhoR_pos (x : ℝ) : 0 < rhoR x := lt_of_lt_of_le zero_lt_one (one_le_rhoR x)

theorem rhoR_nonneg (x : ℝ) : 0 ≤ rhoR x := (rhoR_pos x).le

theorem continuous_rhoR : Continuous rhoR :=
  (continuous_const.add (continuous_pow 2)).sqrt

/-- the logarithmic radius `u(x) = (1/2) log (1 + x^2)`; smooth, `≥ 0`, `≥ log |x|` -/
def logR (x : ℝ) : ℝ := (1/2) * Real.log (1 + x ^ 2)

theorem logR_nonneg (x : ℝ) : 0 ≤ logR x :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith [sq_nonneg x]))

theorem hasDerivAt_logR (x : ℝ) : HasDerivAt logR (x / (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (0 + 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_pow 2 x)
  have h1' : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by simpa using h1
  have h2 := h1'.log (pos_one_add_sq x).ne'
  have h3 := h2.const_mul (1/2 : ℝ)
  show HasDerivAt (fun y : ℝ ↦ (1/2) * Real.log (1 + y ^ 2)) (x / (1 + x ^ 2)) x
  have heq : x / (1 + x ^ 2) = 1 / 2 * (2 * x / (1 + x ^ 2)) := by ring
  rw [heq]
  exact h3

theorem contDiff_logR (n : ℕ) : ContDiff ℝ n logR :=
  contDiff_const.mul
    ((contDiff_const.add (contDiff_id.pow 2)).log (fun x ↦ (pos_one_add_sq x).ne'))

/-- **The weighted derivative of the logarithmic radius is bounded by `1`.**  This is the
computation the whole design rests on: `rho * |u'| = |x| / sqrt(1+x^2) ≤ 1`. -/
theorem rhoR_mul_abs_deriv_logR_le (x : ℝ) : rhoR x * |x / (1 + x ^ 2)| ≤ 1 := by
  have hp := pos_one_add_sq x
  have hx : |x| ≤ rhoR x := by
    show |x| ≤ Real.sqrt (1 + x ^ 2)
    rw [show |x| = Real.sqrt (x ^ 2) from (Real.sqrt_sq_eq_abs x).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr : rhoR x * rhoR x = 1 + x ^ 2 := by
    show Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2
    exact Real.mul_self_sqrt hp.le
  rw [abs_div, abs_of_pos hp, mul_div_assoc', div_le_one hp]
  calc rhoR x * |x| ≤ rhoR x * rhoR x := mul_le_mul_of_nonneg_left hx (rhoR_nonneg x)
    _ = 1 + x ^ 2 := hr

/-! ### the fixed smooth profile -/

/-- `psiB = 1` on `[-1,1]`, `= 0` off `(-2,2)`, smooth, values in `[0,1]` -/
noncomputable def psiB : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem psiB_hasCompactSupport : HasCompactSupport (psiB : ℝ → ℝ) := by
  refine HasCompactSupport.intro (K := Metric.closedBall (0:ℝ) 2) (isCompact_closedBall _ _) ?_
  intro x hx
  refine psiB.zero_of_le_dist ?_
  simp only [Metric.mem_closedBall, not_le] at hx
  exact le_of_lt hx

theorem continuous_deriv_psiB : Continuous (deriv (psiB : ℝ → ℝ)) :=
  (psiB.contDiff (n := 2)).continuous_deriv (by norm_num)

/-- a global bound for `psi'` — it exists because `psi'` is continuous with compact support -/
noncomputable def Kpsi : ℝ :=
  (psiB_hasCompactSupport.deriv.exists_bound_of_continuous continuous_deriv_psiB).choose

theorem Kpsi_spec (t : ℝ) : ‖deriv (psiB : ℝ → ℝ) t‖ ≤ Kpsi :=
  (psiB_hasCompactSupport.deriv.exists_bound_of_continuous continuous_deriv_psiB).choose_spec t

theorem Kpsi_nonneg : 0 ≤ Kpsi := le_trans (norm_nonneg _) (Kpsi_spec 0)

/-! ### the logarithmic cutoffs -/

/-- `chi_n(x) = psi( u(x) / (n+1) )` with `u = log`-radius: the LOGARITHMIC cutoff. -/
noncomputable def chiL (n : ℕ) (x : ℝ) : ℝ := psiB (logR x / ((n : ℝ) + 1))

theorem npos (n : ℕ) : (0:ℝ) < (n : ℝ) + 1 := by positivity

theorem chiL_smooth (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (chiL n) := by
  rw [contMDiff_iff_contDiff]
  exact (psiB.contDiff (n := 1)).comp ((contDiff_logR 1).div_const _)

theorem chiL_eq_zero {n : ℕ} {x : ℝ} (hx : Real.exp (2 * ((n:ℝ) + 1)) ≤ |x|) : chiL n x = 0 := by
  have hx0 : 0 < |x| := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : 2 * ((n:ℝ) + 1) ≤ Real.log |x| := by
    rw [← Real.log_exp (2 * ((n:ℝ) + 1))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hx2 : (0:ℝ) < x ^ 2 := by rw [← sq_abs]; exact pow_pos hx0 2
  have hle : Real.log (x ^ 2) ≤ Real.log (1 + x ^ 2) :=
    Real.log_le_log hx2 (by linarith)
  rw [Real.log_pow] at hle
  have h2 : Real.log |x| ≤ logR x := by
    rw [Real.log_abs]
    show Real.log x ≤ (1/2) * Real.log (1 + x ^ 2)
    push_cast at hle
    linarith
  refine psiB.zero_of_le_dist ?_
  show (2:ℝ) ≤ dist (logR x / ((n:ℝ) + 1)) 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logR_nonneg x) (npos n).le), le_div_iff₀ (npos n)]
  linarith

theorem chiL_compactSupport (n : ℕ) : HasCompactSupport (chiL n) := by
  refine HasCompactSupport.intro
    (K := Metric.closedBall (0:ℝ) (Real.exp (2 * ((n:ℝ) + 1)))) (isCompact_closedBall _ _) ?_
  intro x hx
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
  exact chiL_eq_zero (le_of_lt hx)

theorem chiL_eventually_one (x : ℝ) : ∀ᶠ n in atTop, chiL n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (logR x)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine psiB.one_of_mem_closedBall ?_
  show dist (logR x / ((n:ℝ) + 1)) 0 ≤ (1:ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logR_nonneg x) (npos n).le), div_le_one (npos n)]
  have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  linarith

theorem hasDerivAt_chiL (n : ℕ) (x : ℝ) :
    HasDerivAt (chiL n)
      (deriv (psiB : ℝ → ℝ) (logR x / ((n:ℝ) + 1)) * (x / (1 + x ^ 2) / ((n:ℝ) + 1))) x := by
  have hpsi : HasDerivAt (psiB : ℝ → ℝ)
      (deriv (psiB : ℝ → ℝ) (logR x / ((n:ℝ) + 1))) (logR x / ((n:ℝ) + 1)) :=
    (((psiB.contDiff (n := 1)).differentiable (by norm_num)) _).hasDerivAt
  have hinner : HasDerivAt (fun y ↦ logR y / ((n:ℝ) + 1))
      (x / (1 + x ^ 2) / ((n:ℝ) + 1)) x := (hasDerivAt_logR x).div_const _
  exact hpsi.comp x hinner

/-- **The weighted gradient bound.**  `rho * |d chi_n| ≤ K / (n+1) → 0`. -/
theorem grad_le_chiL (n : ℕ) (x : ℝ) :
    rhoR x * dfNorm 𝓘(ℝ, ℝ) (chiL n) x ≤ Kpsi * (1 / ((n:ℝ) + 1)) := by
  set dp := deriv (psiB : ℝ → ℝ) (logR x / ((n:ℝ) + 1)) with hdp
  have hd := hasDerivAt_chiL n x
  have h1 : dfNorm 𝓘(ℝ, ℝ) (chiL n) x ≤ |dp * (x / (1 + x ^ 2) / ((n:ℝ) + 1))| := by
    have := dfNorm_le_abs_deriv hd.differentiableAt
    rwa [hd.deriv] at this
  have habs : |dp * (x / (1 + x ^ 2) / ((n:ℝ) + 1))|
      = |dp| * |x / (1 + x ^ 2)| * (1 / ((n:ℝ) + 1)) := by
    rw [abs_mul, abs_div, abs_of_pos (npos n)]
    ring
  rw [habs] at h1
  have hK : |dp| ≤ Kpsi := by simpa [Real.norm_eq_abs] using Kpsi_spec (logR x / ((n:ℝ) + 1))
  have hw := rhoR_mul_abs_deriv_logR_le x
  have hprod : |dp| * (rhoR x * |x / (1 + x ^ 2)|) ≤ Kpsi * 1 :=
    mul_le_mul hK hw (mul_nonneg (rhoR_nonneg x) (abs_nonneg _)) Kpsi_nonneg
  have hinv : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
  calc rhoR x * dfNorm 𝓘(ℝ, ℝ) (chiL n) x
      ≤ rhoR x * (|dp| * |x / (1 + x ^ 2)| * (1 / ((n:ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h1 (rhoR_nonneg x)
    _ = (|dp| * (rhoR x * |x / (1 + x ^ 2)|)) * (1 / ((n:ℝ) + 1)) := by ring
    _ ≤ (Kpsi * 1) * (1 / ((n:ℝ) + 1)) := mul_le_mul_of_nonneg_right hprod hinv
    _ = Kpsi * (1 / ((n:ℝ) + 1)) := by ring

/-- **THE WITNESS.**  `CutoffExhaustion` is inhabited, on a genuinely non-compact manifold, with
the *weighted* gradient bound. -/
noncomputable def logCutoffExhaustion : CutoffExhaustion 𝓘(ℝ, ℝ) rhoR where
  chi := chiL
  smooth := chiL_smooth
  compact := chiL_compactSupport
  nonneg := fun _ _ ↦ psiB.nonneg
  le_one := fun _ _ ↦ psiB.le_one
  eventually_one := chiL_eventually_one
  grad_bound := fun n ↦ Kpsi * (1 / ((n:ℝ) + 1))
  grad_le := grad_le_chiL
  grad_tendsto := by
    simpa using Filter.Tendsto.const_mul Kpsi
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Witness

end SteklovLean.CutoffInfinity

/-! ## 7. Axiom audit -/

section Audit

open SteklovLean.CutoffInfinity

/-- info: 'SteklovLean.CutoffInfinity.tendsto_eLpNorm_two_of_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.tendsto_eLpNorm_two_of_eventually_zero
/-- info: 'SteklovLean.CutoffInfinity.eLpNorm_le_of_pointwise_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.eLpNorm_le_of_pointwise_sq
/-- info: 'SteklovLean.CutoffInfinity.hasCompactSupport_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.hasCompactSupport_mul
/-- info: 'SteklovLean.CutoffInfinity.mem_C1d_mul_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.mem_C1d_mul_chi
/-- info: 'SteklovLean.CutoffInfinity.tendsto_aTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.tendsto_aTerm
/-- info: 'SteklovLean.CutoffInfinity.dfNorm_mul_chi_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.dfNorm_mul_chi_sub_le
/-- info: 'SteklovLean.CutoffInfinity.tendsto_bTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.tendsto_bTerm
/-- info: 'SteklovLean.CutoffInfinity.exists_compactSupport_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.exists_compactSupport_approx
/-- info: 'SteklovLean.CutoffInfinity.Witness.grad_le_chiL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.Witness.grad_le_chiL
/-- info: 'SteklovLean.CutoffInfinity.Witness.logCutoffExhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CutoffInfinity.Witness.logCutoffExhaustion

end Audit
