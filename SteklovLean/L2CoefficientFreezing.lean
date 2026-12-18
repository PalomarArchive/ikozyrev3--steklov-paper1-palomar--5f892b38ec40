module

public import SteklovLean.FrozenEllipticDistributionH2
public import SteklovLean.LocalEllipticAbsorption

@[expose] public section

/-! # L2 error produced by freezing a two-dimensional coefficient matrix -/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace SteklovLean.L2CoefficientFreezing

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Pointwise product of one coefficient difference with one L2 Hessian component. -/
def differenceProduct (a : E → ℝ) (a₀ : ℝ) (u : Lp ℝ 2 μ) : E → ℝ :=
  fun x ↦ (a x - a₀) * u x

theorem differenceProduct_aestronglyMeasurable (a : E → ℝ)
    (ha : AEStronglyMeasurable a μ) (a₀ : ℝ) (u : Lp ℝ 2 μ) :
    AEStronglyMeasurable (differenceProduct a a₀ u) μ :=
  (ha.sub aestronglyMeasurable_const).mul (Lp.aestronglyMeasurable u)

theorem differenceProduct_memLp (a : E → ℝ) (ha : AEStronglyMeasurable a μ)
    (a₀ ε : ℝ) (_hε : 0 ≤ ε) (u : Lp ℝ 2 μ)
    (hbound : ∀ᵐ x ∂μ, u x = 0 ∨ ‖a x - a₀‖ ≤ ε) :
    MemLp (differenceProduct a a₀ u) 2 μ := by
  apply (Lp.memLp u).of_le_mul (differenceProduct_aestronglyMeasurable a ha a₀ u)
  filter_upwards [hbound] with x hx
  rcases hx with hx | hx
  · simp [differenceProduct, hx]
  · rw [differenceProduct, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The L2 class of one coefficient-freezing error term. -/
def differenceClass (a : E → ℝ) (ha : AEStronglyMeasurable a μ)
    (a₀ ε : ℝ) (hε : 0 ≤ ε) (u : Lp ℝ 2 μ)
    (hbound : ∀ᵐ x ∂μ, u x = 0 ∨ ‖a x - a₀‖ ≤ ε) : Lp ℝ 2 μ :=
  (differenceProduct_memLp a ha a₀ ε hε u hbound).toLp (differenceProduct a a₀ u)

theorem differenceClass_coe_ae (a : E → ℝ) (ha : AEStronglyMeasurable a μ)
    (a₀ ε : ℝ) (hε : 0 ≤ ε) (u : Lp ℝ 2 μ)
    (hbound : ∀ᵐ x ∂μ, u x = 0 ∨ ‖a x - a₀‖ ≤ ε) :
    (differenceClass a ha a₀ ε hε u hbound : E → ℝ) =ᵐ[μ]
      differenceProduct a a₀ u :=
  (differenceProduct_memLp a ha a₀ ε hε u hbound).coeFn_toLp

/-- Multiplication by a coefficient oscillating by at most `ε` has L2 norm at most
`ε * ‖u‖`. -/
theorem norm_differenceClass_le (a : E → ℝ) (ha : AEStronglyMeasurable a μ)
    (a₀ ε : ℝ) (hε : 0 ≤ ε) (u : Lp ℝ 2 μ)
    (hbound : ∀ᵐ x ∂μ, u x = 0 ∨ ‖a x - a₀‖ ≤ ε) :
    ‖differenceClass a ha a₀ ε hε u hbound‖ ≤ ε * ‖u‖ := by
  rw [differenceClass, Lp.norm_toLp, Lp.norm_def]
  have hnorm : eLpNorm (differenceProduct a a₀ u) 2 μ ≤
      eLpNorm (ε • (u : E → ℝ)) 2 μ := by
    apply eLpNorm_mono_ae (differenceProduct_aestronglyMeasurable a ha a₀ u)
    filter_upwards [hbound] with x hx
    rcases hx with hx | hx
    · simp [differenceProduct, hx]
    · rw [differenceProduct, Pi.smul_apply, norm_mul, norm_smul,
        show ‖ε‖ = ε by simp [Real.norm_eq_abs, hε]]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  calc
    _ ≤ (eLpNorm (ε • (u : E → ℝ)) 2 μ).toReal :=
      ENNReal.toReal_mono (by
        rw [eLpNorm_const_smul]
        exact ENNReal.mul_ne_top enorm_ne_top (Lp.eLpNorm_ne_top u)) hnorm
    _ = ε * ‖u‖ := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Lp.norm_def]
      change ‖ε‖ * (eLpNorm (u : E → ℝ) 2 μ).toReal = _
      rw [Real.norm_eq_abs, abs_of_nonneg hε]

/-- Sum of the four L2 errors made by replacing a variable matrix by its frozen value. -/
def matrixError
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) : Lp ℝ 2 μ :=
  ∑ ij : Fin 2 × Fin 2,
    differenceClass (a ij.1 ij.2) (ha ij.1 ij.2) (A ij.1 ij.2) ε hε
      (second ij.1 ij.2) (hbound ij.1 ij.2)

/-- The complete freezing error is bounded by `ε` times the sum of the four Hessian-component
norms, in the exact form needed by numerical absorption. -/
theorem norm_matrixError_le
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) :
    ‖matrixError a ha A ε hε second hbound‖ ≤
      ε * ∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖ := by
  calc
    _ ≤ ∑ ij : Fin 2 × Fin 2,
        ‖differenceClass (a ij.1 ij.2) (ha ij.1 ij.2) (A ij.1 ij.2) ε hε
          (second ij.1 ij.2) (hbound ij.1 ij.2)‖ := norm_sum_le _ _
    _ ≤ ∑ ij : Fin 2 × Fin 2, ε * ‖second ij.1 ij.2‖ :=
      Finset.sum_le_sum fun ij _ ↦ norm_differenceClass_le
        (a ij.1 ij.2) (ha ij.1 ij.2) (A ij.1 ij.2) ε hε
        (second ij.1 ij.2) (hbound ij.1 ij.2)
    _ = _ := by rw [← Finset.mul_sum]

/-- Frozen real matrix contraction of the Hessian slots. -/
def frozenRealReading (A : Matrix (Fin 2) (Fin 2) ℝ)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 • second ij.1 ij.2

/-- The variable-coefficient principal part, constructed as frozen part plus its L2 error. -/
def variableReading
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) : Lp ℝ 2 μ :=
  frozenRealReading A second + matrixError a ha A ε hε second hbound

/-- A finite sum of Lp classes has the expected pointwise representative. -/
theorem coeFn_finset_sum_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (u : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, u i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, u i x := by
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact hx
  | @insert i s hi ih =>
      filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hadd hsum
      simp only [Finset.sum_insert hi, hadd, Pi.add_apply, hsum]

/-- The constructed variable reading is pointwise the genuine contraction
`Σ aᵢⱼ(x) secondᵢⱼ(x)`. -/
theorem variableReading_coe_ae
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) :
    (variableReading a ha A ε hε second hbound : E → ℝ) =ᵐ[μ]
      fun x ↦ ∑ ij : Fin 2 × Fin 2, a ij.1 ij.2 x * second ij.1 ij.2 x := by
  have hfrozen := coeFn_finset_sum_ae (μ := μ) Finset.univ
    (fun ij : Fin 2 × Fin 2 ↦ A ij.1 ij.2 • second ij.1 ij.2)
  have herror := coeFn_finset_sum_ae (μ := μ) Finset.univ
    (fun ij : Fin 2 × Fin 2 ↦ differenceClass (a ij.1 ij.2) (ha ij.1 ij.2)
      (A ij.1 ij.2) ε hε (second ij.1 ij.2) (hbound ij.1 ij.2))
  have hterms : ∀ᵐ x ∂μ, ∀ ij : Fin 2 × Fin 2,
      differenceClass (a ij.1 ij.2) (ha ij.1 ij.2)
        (A ij.1 ij.2) ε hε (second ij.1 ij.2) (hbound ij.1 ij.2) x =
          differenceProduct (a ij.1 ij.2) (A ij.1 ij.2) (second ij.1 ij.2) x :=
    ae_all_iff.mpr fun ij ↦ differenceClass_coe_ae (a ij.1 ij.2) (ha ij.1 ij.2)
      (A ij.1 ij.2) ε hε (second ij.1 ij.2) (hbound ij.1 ij.2)
  have hscaled : ∀ᵐ x ∂μ, ∀ ij : Fin 2 × Fin 2,
      (A ij.1 ij.2 • second ij.1 ij.2 : Lp ℝ 2 μ) x =
        A ij.1 ij.2 * second ij.1 ij.2 x :=
    ae_all_iff.mpr fun ij ↦ by
      filter_upwards [Lp.coeFn_smul (A ij.1 ij.2) (second ij.1 ij.2)] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_add (frozenRealReading A second)
      (matrixError a ha A ε hε second hbound), hfrozen, herror, hterms, hscaled]
    with x hadd hf he ht hs
  rw [variableReading, hadd]
  change ((∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 • second ij.1 ij.2 :
      Lp ℝ 2 μ) : E → ℝ) x +
    ((∑ ij : Fin 2 × Fin 2,
      differenceClass (a ij.1 ij.2) (ha ij.1 ij.2) (A ij.1 ij.2) ε hε
        (second ij.1 ij.2) (hbound ij.1 ij.2) : Lp ℝ 2 μ) : E → ℝ) x = _
  rw [hf, he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  rw [hs ij, ht ij, differenceProduct]
  ring

/-- Subtracting the frozen contraction from the variable one leaves exactly the matrix error. -/
theorem variableReading_sub_frozenRealReading
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) :
    variableReading a ha A ε hε second hbound - frozenRealReading A second =
      matrixError a ha A ε hε second hbound := by
  simp only [variableReading, add_sub_cancel_left]

/-- Norm form of the exact freezing decomposition. -/
theorem norm_variableReading_sub_frozenRealReading_le
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε) :
    ‖variableReading a ha A ε hε second hbound - frozenRealReading A second‖ ≤
      ε * ∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖ := by
  rw [variableReading_sub_frozenRealReading]
  exact norm_matrixError_le a ha A ε hε second hbound

/-- Apply the half-smallness absorption lemma directly to a variable/frozen matrix
decomposition. -/
theorem absorb_matrixError_of_mul_le_half
    (a : Fin 2 → Fin 2 → E → ℝ)
    (ha : ∀ i j, AEStronglyMeasurable (a i j) μ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hbound : ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨ ‖a i j x - A i j‖ ≤ ε)
    (C V P : ℝ) (hC : 0 ≤ C) (hsmall : C * ε ≤ 1 / 2)
    (hestimate : (∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖) ≤ C *
      (V + P + ‖variableReading a ha A ε hε second hbound -
        frozenRealReading A second‖)) :
    (∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖) ≤ 2 * C * (V + P) := by
  let H := ∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have herr : ‖variableReading a ha A ε hε second hbound -
      frozenRealReading A second‖ ≤ ε * H :=
    norm_variableReading_sub_frozenRealReading_le a ha A ε hε second hbound
  have hinside : V + P + ‖variableReading a ha A ε hε second hbound -
      frozenRealReading A second‖ ≤ V + P + ε * H :=
    by simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left herr (V + P)
  have hestimate' : H ≤ C * (V + P + ε * H) :=
    hestimate.trans (mul_le_mul_of_nonneg_left hinside hC)
  exact LocalEllipticAbsorption.absorb_of_mul_le_half hH hsmall hestimate'

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E]

/-- Complexifying the real frozen contraction agrees with the complex frozen reading used by
the Fourier multiplier theorem. -/
theorem complexify_frozenRealReading
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E)) :
    RealLaplacianH2.complexifyL2 (frozenRealReading A second) =
      FrozenEllipticDistributionH2.frozenReading A
        (fun i j ↦ RealLaplacianH2.complexifyL2 (second i j)) := by
  unfold frozenRealReading FrozenEllipticDistributionH2.frozenReading
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [map_smul]
  rfl

end SteklovLean.L2CoefficientFreezing

section AxiomCheck

/-- info: 'SteklovLean.L2CoefficientFreezing.differenceProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.differenceProduct

/-- info: 'SteklovLean.L2CoefficientFreezing.differenceProduct_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.differenceProduct_aestronglyMeasurable

/-- info: 'SteklovLean.L2CoefficientFreezing.differenceProduct_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.differenceProduct_memLp

/-- info: 'SteklovLean.L2CoefficientFreezing.differenceClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.differenceClass

/-- info: 'SteklovLean.L2CoefficientFreezing.differenceClass_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.differenceClass_coe_ae

/-- info: 'SteklovLean.L2CoefficientFreezing.norm_differenceClass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.norm_differenceClass_le

/-- info: 'SteklovLean.L2CoefficientFreezing.matrixError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.matrixError

/-- info: 'SteklovLean.L2CoefficientFreezing.norm_matrixError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.norm_matrixError_le

/-- info: 'SteklovLean.L2CoefficientFreezing.frozenRealReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.frozenRealReading

/-- info: 'SteklovLean.L2CoefficientFreezing.variableReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.variableReading

/-- info: 'SteklovLean.L2CoefficientFreezing.coeFn_finset_sum_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.coeFn_finset_sum_ae

/-- info: 'SteklovLean.L2CoefficientFreezing.variableReading_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.variableReading_coe_ae

/-- info: 'SteklovLean.L2CoefficientFreezing.variableReading_sub_frozenRealReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.variableReading_sub_frozenRealReading

/-- info: 'SteklovLean.L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le

/-- info: 'SteklovLean.L2CoefficientFreezing.absorb_matrixError_of_mul_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.absorb_matrixError_of_mul_le_half

/-- info: 'SteklovLean.L2CoefficientFreezing.complexify_frozenRealReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2CoefficientFreezing.complexify_frozenRealReading

end AxiomCheck
