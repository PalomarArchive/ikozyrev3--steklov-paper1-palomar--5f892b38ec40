module

public import SteklovLean.ProductCollarH32PoissonLift
public import SteklovLean.DenseI32FiniteTruncation

@[expose] public section

/-!
# Finite Fourier approximation of the product-collar Poisson lift

The explicit Poisson lift is realised here as the full-`H²` energy limit of finite symmetric
Fourier lifts.  The finite lifts are the smooth collar objects to be transported into the raw
geometric `W²,²` carrier; the Cauchy estimate proved here is what permits passage to its completion.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate BigOperators Topology

noncomputable section

namespace SteklovLean.ProductCollarH32PoissonApproximation

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.DenseI32FiniteTruncation

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- Symmetric finite-frequency truncation of an actual `B32` datum, remaining in `B32`. -/
def poissonTrunc (f : B32 κ) (N : ℕ) : B32 κ := truncCS (i32 f) N

theorem poissonTrunc_coeff (f : B32 κ) (N : ℕ) (p : κ × ℤ) :
    (poissonTrunc f N).1 p = if p ∈ boxSet (κ := κ) N then f.1 p else 0 := by
  rw [poissonTrunc, truncCS_coeff, i32_apply_coeff]

/-- The `H^(3/2)` tail energy omitted by a symmetric frequency box. -/
def tail32 (f : B32 κ) (p : κ × ℤ) : ℝ :=
  (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2

theorem summable_tail32 (f : B32 κ) : Summable (tail32 f) :=
  summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1

/-- The squared `B32` truncation error is exactly the omitted weighted Fourier tail. -/
theorem norm_sub_poissonTrunc_sq (f : B32 κ) (N : ℕ) :
    ‖f - poissonTrunc f N‖ ^ 2 =
      ∑' p : ↑((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ, tail32 f p := by
  change ‖(f - poissonTrunc f N).1‖ ^ 2 = _
  rw [norm_sq_finiteHs_eq_tsum]
  rw [tsum_subtype ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ (tail32 f)]
  refine tsum_congr (fun p => ?_)
  have hcoe : (f - poissonTrunc f N).1 p =
      f.1 p - (if p ∈ boxSet (κ := κ) N then f.1 p else 0) := by
    rw [csf_coeff_sub]
    congr 1
    exact poissonTrunc_coeff f N p
  rw [hcoe, Set.indicator_apply]
  by_cases hp : p ∈ boxSet (κ := κ) N
  · simp only [if_pos hp, sub_self, norm_zero]
    have : p ∉ ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ := by simp [hp]
    rw [if_neg this]
    ring
  · simp only [if_neg hp, sub_zero]
    have : p ∈ ((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ := by simp [hp]
    rw [if_pos this, tail32]

/-- Finite symmetric Fourier truncations converge in the genuine `B32` norm. -/
theorem tendsto_poissonTrunc (f : B32 κ) :
    Tendsto (poissonTrunc f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := summable_tail32 f
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  obtain ⟨F0, hF0⟩ := (Metric.tendsto_atTop.1 hsum.hasSum) (ε ^ 2) hε2
  let N0 : ℕ := F0.sup (fun p => p.2.natAbs)
  refine ⟨N0, fun N hN => ?_⟩
  have hsubset : F0 ⊆ boxSet (κ := κ) N := by
    intro p hp
    rw [mem_boxSet, Finset.mem_Icc]
    have hpN0 : p.2.natAbs ≤ N0 := Finset.le_sup (f := fun q => q.2.natAbs) hp
    omega
  have hdist := hF0 (boxSet (κ := κ) N) hsubset
  rw [dist_eq_norm]
  have hsq : ‖f - poissonTrunc f N‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_poissonTrunc_sq]
    have hsplit := hsum.sum_add_tsum_compl (s := boxSet (κ := κ) N)
    have heq : (∑' p : ↑((boxSet (κ := κ) N : Set (κ × ℤ)))ᶜ, tail32 f p) =
        (∑' p, tail32 f p) - ∑ p ∈ boxSet (κ := κ) N, tail32 f p := by
      rw [← hsplit]
      ring
    rw [heq]
    rw [Real.dist_eq] at hdist
    have hle : (∑' p, tail32 f p) - ∑ p ∈ boxSet (κ := κ) N, tail32 f p ≤
        |(∑ p ∈ boxSet (κ := κ) N, tail32 f p) - (∑' p, tail32 f p)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  rw [norm_sub_rev]
  nlinarith [norm_nonneg (f - poissonTrunc f N)]

/-- The full collar `H²` energy of the omitted Poisson tail tends to zero.  Consequently the
finite smooth Poisson lifts form the canonical Cauchy approximation required by the geometric
completion step. -/
theorem tendsto_fullEnergy_poissonTrunc_error {a : ℝ} (ha : 0 ≤ a) (f : B32 κ) :
    Tendsto (fun N => ∑' p : κ × ℤ,
      fullProductCollarH2ModeEnergy a
        (poissonCoeff (f - poissonTrunc f N) p.1) p.2) atTop (𝓝 0) := by
  apply squeeze_zero
  · intro N
    exact tsum_nonneg fun p => fullProductCollarH2ModeEnergy_nonneg ha _ _
  · intro N
    exact tsum_fullProductCollarH2ModeEnergy_poissonCoeff_le ha (f - poissonTrunc f N)
  · have hd : Tendsto (fun N => f - poissonTrunc f N) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => f) atTop (𝓝 f) := tendsto_const_nhds
      simpa using hc.sub (tendsto_poissonTrunc f)
    have hn := hd.norm
    have hs := hn.pow 2
    simpa using hs.const_mul (3 / 2 : ℝ)

end SteklovLean.ProductCollarH32PoissonApproximation

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarH32PoissonApproximation.tendsto_poissonTrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarH32PoissonApproximation.tendsto_poissonTrunc

/-- info: 'SteklovLean.ProductCollarH32PoissonApproximation.tendsto_fullEnergy_poissonTrunc_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarH32PoissonApproximation.tendsto_fullEnergy_poissonTrunc_error

end AxiomCheck
