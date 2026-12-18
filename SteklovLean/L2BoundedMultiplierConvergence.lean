module

public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace SteklovLean.L2BoundedMultiplierConvergence
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem toLp_iff {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

/-- A genuine L-infinity multiplier preserves convergence of actual L2 readings,
with finite L2 membership retained for the limit and every approximant. -/
theorem tendsto {ψ : X → ℝ} (hψ : MemLp ψ ⊤ μ)
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    MemLp (fun x ↦ ψ x * g x) 2 μ ∧
    (∀ n, MemLp (fun x ↦ ψ x * f n x) 2 μ) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ ψ x * f n x - ψ x * g x) 2 μ).toReal) atTop (𝓝 0) := by
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (hψ.toLp ψ)
  have hP {q : X → ℝ} (hq : MemLp q 2 μ) :
      P (hq.toLp q) = (hψ.fun_mul (r := 2) hq).toLp (fun x ↦ ψ x * q x) := by
    apply Lp.ext
    have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (hψ.toLp ψ) (hq.toLp q) (r := 2)
    filter_upwards [he, hψ.coeFn_toLp, hq.coeFn_toLp, (hψ.fun_mul (r := 2) hq).coeFn_toLp]
      with x hx hψx hqx hpqx
    exact hx.trans (by simp only [hψx, hqx, ContinuousLinearMap.mul_apply', hpqx])
  refine ⟨hψ.fun_mul hg, fun n ↦ hψ.fun_mul (hf n), ?_⟩
  have h := P.continuous.continuousAt.tendsto.comp ((toLp_iff μ hf hg).mpr ht)
  change Tendsto (fun n ↦ P ((hf n).toLp (f n))) atTop (𝓝 (P (hg.toLp g))) at h
  rw [hP hg] at h
  have hh := h.congr (fun n ↦ hP (hf n))
  exact (toLp_iff μ (fun n ↦ hψ.fun_mul (r := 2) (hf n)) (hψ.fun_mul (r := 2) hg)).mp hh

/-- A finite sum of fixed `L∞` multipliers preserves componentwise `L²`
convergence.  This is the closure mechanism for finite coefficient
contractions such as the normalized Rellich source. -/
theorem tendsto_finsetSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ι → X → ℝ} (hψ : ∀ i, MemLp (ψ i) ⊤ μ)
    {f : ℕ → ι → X → ℝ} {g : ι → X → ℝ}
    (hf : ∀ n i, MemLp (f n i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ht : ∀ i, Tendsto (fun n ↦
      (eLpNorm (f n i - g i) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (eLpNorm
        ((fun x ↦ ∑ i, ψ i x * f n i x) -
          fun x ↦ ∑ i, ψ i x * g i x) 2 μ).toReal) atTop (𝓝 0) := by
  classical
  have H (i : ι) := tendsto μ (hψ i) (fun n ↦ hf n i) (hg i) (ht i)
  have hsum : Tendsto (fun n ↦ ∑ i,
      (eLpNorm (fun x ↦ ψ i x * f n i x - ψ i x * g i x) 2 μ).toReal)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      _root_.tendsto_finsetSum Finset.univ (fun i _ ↦ (H i).2.2)
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ hsum
  intro n
  let q : ι → X → ℝ := fun i x ↦ ψ i x * f n i x - ψ i x * g i x
  have hq (i : ι) : MemLp (q i) 2 μ := ((H i).2.1 n).sub (H i).1
  have hineq : eLpNorm (∑ i, q i) 2 μ ≤ ∑ i, eLpNorm (q i) 2 μ :=
    eLpNorm_sum_le one_le_two
  have htop : (∑ i, eLpNorm (q i) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ ↦ (hq i).eLpNorm_ne_top)
  calc
    (eLpNorm
        ((fun x ↦ ∑ i, ψ i x * f n i x) -
          fun x ↦ ∑ i, ψ i x * g i x) 2 μ).toReal =
      (eLpNorm (∑ i, q i) 2 μ).toReal := by
        congr 2
        funext x
        simp only [Pi.sub_apply, Finset.sum_apply, q]
        rw [Finset.sum_sub_distrib]
    _ ≤ (∑ i, eLpNorm (q i) 2 μ).toReal :=
      ENNReal.toReal_mono htop hineq
    _ = ∑ i, (eLpNorm (q i) 2 μ).toReal :=
      ENNReal.toReal_sum (fun i _ ↦ (hq i).eLpNorm_ne_top)
    _ = _ := by rfl

/-- A finite family of fixed `L∞` multipliers has one numerical operator
bound on the sum of the corresponding `L²` products.  The constant is chosen
before the input slots and is the sum of the individual multiplication
operator norms. -/
theorem exists_finsetSum_mul_eLpNorm_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ι → X → ℝ} (hψ : ∀ i, MemLp (ψ i) ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ι → X → ℝ),
      (∀ i, MemLp (f i) 2 μ) →
      (eLpNorm (fun x ↦ ∑ i, ψ i x * f i x) 2 μ).toReal ≤
        C * ∑ i, (eLpNorm (f i) 2 μ).toReal := by
  let P : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun i ↦
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 ((hψ i).toLp (ψ i))
  let C : ℝ := ∑ i, ‖P i‖
  refine ⟨C, Finset.sum_nonneg (fun i _ ↦ norm_nonneg (P i)), ?_⟩
  intro f hf
  have hprod (i : ι) : MemLp (fun x ↦ ψ i x * f i x) 2 μ :=
    (hψ i).fun_mul (hf i)
  have hP (i : ι) :
      P i ((hf i).toLp (f i)) =
        (hprod i).toLp (fun x ↦ ψ i x * f i x) := by
    apply Lp.ext
    have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
      ((hψ i).toLp (ψ i)) ((hf i).toLp (f i)) (r := 2)
    filter_upwards [he, (hψ i).coeFn_toLp, (hf i).coeFn_toLp,
      (hprod i).coeFn_toLp] with x hx hψx hfx hpx
    exact hx.trans (by simp only [hψx, hfx, ContinuousLinearMap.mul_apply', hpx])
  have hsum : (eLpNorm (fun x ↦ ∑ i, ψ i x * f i x) 2 μ).toReal ≤
      ∑ i, (eLpNorm (fun x ↦ ψ i x * f i x) 2 μ).toReal := by
    have heq : (fun x ↦ ∑ i, ψ i x * f i x) =
        ∑ i, fun x ↦ ψ i x * f i x := by
      funext x
      simp only [Finset.sum_apply]
    have hineq := eLpNorm_sum_le (μ := μ) (p := 2)
      (s := Finset.univ) (f := fun i x => ψ i x * f i x) one_le_two
    have htop : (∑ i, eLpNorm (fun x ↦ ψ i x * f i x) 2 μ) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr (fun i _ ↦ (hprod i).eLpNorm_ne_top)
    calc
      _ = (eLpNorm (∑ i, fun x ↦ ψ i x * f i x) 2 μ).toReal := by rw [heq]
      _ ≤ (∑ i, eLpNorm (fun x ↦ ψ i x * f i x) 2 μ).toReal :=
        ENNReal.toReal_mono htop hineq
      _ = _ := ENNReal.toReal_sum (fun i _ ↦ (hprod i).eLpNorm_ne_top)
  refine hsum.trans ?_
  have hterm (i : ι) :
      (eLpNorm (fun x ↦ ψ i x * f i x) 2 μ).toReal ≤
        ‖P i‖ * (eLpNorm (f i) 2 μ).toReal := by
    calc
      _ = ‖(hprod i).toLp (fun x ↦ ψ i x * f i x)‖ := by rw [Lp.norm_toLp]
      _ = ‖P i ((hf i).toLp (f i))‖ := congrArg norm (hP i).symm
      _ ≤ ‖P i‖ * ‖(hf i).toLp (f i)‖ := (P i).le_opNorm _
      _ = _ := by rw [Lp.norm_toLp]
  calc
    (∑ i, (eLpNorm (fun x ↦ ψ i x * f i x) 2 μ).toReal) ≤
        ∑ i, ‖P i‖ * (eLpNorm (f i) 2 μ).toReal :=
      Finset.sum_le_sum (fun i _ ↦ hterm i)
    _ ≤ ∑ i, ‖P i‖ * (∑ j, (eLpNorm (f j) 2 μ).toReal) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.single_le_sum
        (f := fun j ↦ (eLpNorm (f j) 2 μ).toReal)
        (fun j _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
    _ = C * ∑ i, (eLpNorm (f i) 2 μ).toReal := by
      simp only [C, Finset.sum_mul]

/-- A finite family of finite multiplier contractions has one bound for the
sum of all output `L²` norms. -/
theorem exists_finsetFamily_mul_eLpNorm_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {ψ : ι → κ → X → ℝ} (hψ : ∀ i k, MemLp (ψ i k) ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : κ → X → ℝ),
      (∀ k, MemLp (f k) 2 μ) →
      (∑ i, (eLpNorm (fun x ↦ ∑ k, ψ i k x * f k x) 2 μ).toReal) ≤
        C * ∑ k, (eLpNorm (f k) 2 μ).toReal := by
  classical
  choose C hC hbound using fun i ↦
    exists_finsetSum_mul_eLpNorm_bound μ (hψ i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), ?_⟩
  intro f hf
  calc
    (∑ i, (eLpNorm (fun x ↦ ∑ k, ψ i k x * f k x) 2 μ).toReal) ≤
        ∑ i, C i * ∑ k, (eLpNorm (f k) 2 μ).toReal :=
      Finset.sum_le_sum (fun i _ ↦ hbound i f hf)
    _ = (∑ i, C i) * ∑ k, (eLpNorm (f k) 2 μ).toReal := by
      rw [Finset.sum_mul]

end SteklovLean.L2BoundedMultiplierConvergence

/-- info: 'SteklovLean.L2BoundedMultiplierConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2BoundedMultiplierConvergence.tendsto

/-- info: 'SteklovLean.L2BoundedMultiplierConvergence.tendsto_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2BoundedMultiplierConvergence.tendsto_finsetSum

/-- info: 'SteklovLean.L2BoundedMultiplierConvergence.exists_finsetSum_mul_eLpNorm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2BoundedMultiplierConvergence.exists_finsetSum_mul_eLpNorm_bound

/-- info: 'SteklovLean.L2BoundedMultiplierConvergence.exists_finsetFamily_mul_eLpNorm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2BoundedMultiplierConvergence.exists_finsetFamily_mul_eLpNorm_bound
