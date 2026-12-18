module

public import SteklovLean.BoundaryLipschitzMultiplier
public import SteklovLean.IntrinsicBoundarySobolevHsFractional
public import SteklovLean.BoundaryFourierCompleteness

@[expose] public section

/-!
# Real bounded multiplication on the installed local H¹/² carrier

The coefficient operator is constructed from literal multiplication of the
synthesized real L² field. Its regularity and bound come from the proved
Lipschitz/Gagliardo estimate. It can therefore be applied to the genuine local
first traces; the geometric metric coefficient is still to be constructed.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace SteklovLean.BoundaryH12MultiplierOperator

open CircleFourierL2 BoundaryCircle BoundaryRealL2 BoundaryCircle.Gagliardo
open BoundaryCircle.ActualBoundarySobolevScale BoundaryCircle.IntrinsicHsFractional
open BoundaryLipschitzMultiplier

public def source : B12 Unit →L[ℝ] BoundaryLp :=
  complexify.comp ((PiLp.proj 2 (fun _ : Unit ↦ CircleL2) ()).comp i12)

private theorem source_coeff (f : B12 Unit) (n : ℤ) : fourierCoeff (source f) n = f.1 ((), n) := by
  change fourierCoeff (complexify ((i12 f) ())) n = _
  rw [i12_apply_synthesis]
  exact fourierCoeff_realField _ f ((), n)

private theorem source_summable (f : B12 Unit) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (source f) n‖ ^ 2 := by
  simp_rw [source_coeff]
  exact (Equiv.uniqueProd ℤ Unit).summable_iff.mp (summable_finiteHs_weight f.1)

private theorem source_energy (f : B12 Unit) :
    (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (source f) n‖ ^ 2) = ‖f‖ ^ 2 := by
  simp_rw [source_coeff]
  change _ = ‖f.1‖ ^ 2
  rw [norm_sq_finiteHs_eq_tsum]
  exact (Equiv.uniqueProd ℤ Unit).tsum_eq
    (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f.1 ((), n)‖ ^ 2) |>.symm

variable {m : AddCircle boundaryPeriod → ℝ} {L : ℝ≥0} (hm : LipschitzWith L m)
  {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B)

include hm in
public theorem complex_lipschitz : LipschitzWith L (fun x ↦ (m x : ℂ)) := by
  have H := Complex.isometry_ofReal.lipschitzWith.comp hm
  simp only [one_mul] at H
  exact H

include hB in
public theorem complex_bound (x : AddCircle boundaryPeriod) : ‖(m x : ℂ)‖ ≤ B := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hB x

public def productField (f : B12 Unit) : BoundaryLp :=
  product (complex_lipschitz hm) (complex_bound hB) (source f)

private theorem productField_coe_ae (f : B12 Unit) :
    (productField hm hB f : AddCircle boundaryPeriod → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ((m x * (i12 f () : AddCircle boundaryPeriod → ℝ) x : ℝ) : ℂ) := by
  have hi : (source f : AddCircle boundaryPeriod → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (((i12 f ()) : AddCircle boundaryPeriod → ℝ) x : ℂ) :=
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (i12 f ())
  filter_upwards [product_coe_ae (complex_lipschitz hm) (complex_bound hB) (source f), hi]
    with x hp hx
  exact hp.trans (by rw [hx, Complex.ofReal_mul])

private theorem productField_real_coeff (f : B12 Unit) (n : ℤ) :
    fourierCoeff (productField hm hB f) (-n) = conj (fourierCoeff (productField hm hB f) n) := by
  have H := fourierCoeff_congr_ae (productField_coe_ae hm hB f)
  rw [congrFun H (-n), congrFun H n]
  exact fourierCoeff_neg_eq_conj_of_real _ n

public theorem productField_summable (f : B12 Unit) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (productField hm hB f) n‖ ^ 2 :=
  product_summable_half (complex_lipschitz hm) (complex_bound hB) (source f) (source_summable f)

public def weightedProduct (f : B12 Unit) : FiniteHs Unit (1 / 2) :=
  (memLp_of_summable_weight (fun p : Unit × ℤ ↦ fourierCoeff (productField hm hB f) p.2)
    ((Equiv.uniqueProd ℤ Unit).summable_iff.mpr (productField_summable hm hB f))).toLp
      (fun p : Unit × ℤ ↦ fourierCoeff (productField hm hB f) p.2)

private theorem weightedProduct_coeff (f : B12 Unit) (p : Unit × ℤ) :
    weightedProduct hm hB f p = fourierCoeff (productField hm hB f) p.2 :=
  finiteHs_ae_eq_pointwise_functions (MemLp.coeFn_toLp _) p

/-- The actual product as an element of the same real H¹/² carrier as the traces. -/
def multiply (f : B12 Unit) : B12 Unit :=
  ⟨weightedProduct hm hB f, by
    intro p
    rw [weightedProduct_coeff, weightedProduct_coeff]
    exact productField_real_coeff hm hB f p.2⟩

/-- The output coefficients are read from literal multiplication on the real boundary circle. -/
theorem multiply_coeff (f : B12 Unit) (n : ℤ) :
    (multiply hm hB f).1 ((), n) =
      fourierCoeff (fun x ↦ ((m x * (i12 f () : AddCircle boundaryPeriod → ℝ) x : ℝ) : ℂ)) n := by
  change weightedProduct hm hB f ((), n) = _
  rw [weightedProduct_coeff]
  exact congrFun (fourierCoeff_congr_ae (productField_coe_ae hm hB f)) n

private theorem multiply_energy (f : B12 Unit) :
    ‖multiply hm hB f‖ ^ 2 = ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
      ‖fourierCoeff (productField hm hB f) n‖ ^ 2 := by
  change ‖weightedProduct hm hB f‖ ^ 2 = _
  rw [norm_sq_finiteHs_eq_tsum]
  simp_rw [weightedProduct_coeff]
  exact (Equiv.uniqueProd ℤ Unit).tsum_eq (fun n : ℤ ↦
    (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖fourierCoeff (productField hm hB f) n‖ ^ 2)

theorem exists_multiply_norm_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B12 Unit,
    ‖multiply hm hB f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_product_sobolev_energy_bound (complex_lipschitz hm) (complex_bound hB)
  refine ⟨C, hC, fun f ↦ ?_⟩
  rw [multiply_energy, ← source_energy f]
  exact hb (source f) (source_summable f)

private theorem coeff_add (g h : BoundaryLp) (n : ℤ) :
    fourierCoeff (g + h) n = fourierCoeff g n + fourierCoeff h n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_add g h)) n]
  exact congrFun (fourierCoeff.add ((Lp.memLp g).integrable (by norm_num))
    ((Lp.memLp h).integrable (by norm_num))) n

private theorem coeff_smul (r : ℝ) (g : BoundaryLp) (n : ℤ) :
    fourierCoeff (r • g) n = r • fourierCoeff g n := by
  rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul r g)) n]
  change fourierCoeff (fun x ↦ r • g x) n = _
  simp only [Complex.real_smul]
  exact fourierCoeff.const_mul (g : AddCircle boundaryPeriod → ℂ) (r : ℂ) n

def multiplyLinear : B12 Unit →ₗ[ℝ] B12 Unit where
  toFun := multiply hm hB
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    change weightedProduct hm hB (f + g) p = (weightedProduct hm hB f + weightedProduct hm hB g) p
    rw [weightedProduct_coeff, finiteHs_ae_eq_pointwise_functions (Lp.coeFn_add _ _) p]
    simp only [Pi.add_apply, weightedProduct_coeff]
    change fourierCoeff (product _ _ (source (f + g))) p.2 = _
    rw [map_add, product_add, coeff_add]
    rfl
  map_smul' r f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    change weightedProduct hm hB (r • f) p = (r • weightedProduct hm hB f) p
    rw [weightedProduct_coeff, finiteHs_ae_eq_pointwise_functions (Lp.coeFn_smul r _) p]
    simp only [Pi.smul_apply, weightedProduct_coeff]
    change fourierCoeff (product _ _ (source (r • f))) p.2 = _
    rw [map_smul, product_smul, coeff_smul]
    rfl

/-- The real H¹/² multiplication operator, bounded by the derived integral estimate. -/
def multiplier : B12 Unit →L[ℝ] B12 Unit :=
  let C := (exists_multiply_norm_bound hm hB).choose
  let hC := (exists_multiply_norm_bound hm hB).choose_spec.1
  (multiplyLinear hm hB).mkContinuous (Real.sqrt C) (fun f ↦ by
    have H := (exists_multiply_norm_bound hm hB).choose_spec.2 f
    have hs : ‖multiply hm hB f‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC]
      exact H
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f))).mp hs)

theorem multiplier_coeff (f : B12 Unit) (n : ℤ) :
    (multiplier hm hB f).1 ((), n) =
      fourierCoeff (fun x ↦ ((m x * (i12 f () : AddCircle boundaryPeriod → ℝ) x : ℝ) : ℂ)) n :=
  multiply_coeff hm hB f n

/-- After actual L² synthesis the operator is literal multiplication,
almost everywhere with respect to the normalized boundary-circle measure. -/
theorem multiplier_field_ae (f : B12 Unit) :
    (i12 (multiplier hm hB f) () : AddCircle boundaryPeriod → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ m x * (i12 f () : AddCircle boundaryPeriod → ℝ) x := by
  have he : source (multiplier hm hB f) = productField hm hB f := by
    apply circleFourierEquiv.injective
    ext n
    simp only [circleFourierEquiv_apply, source_coeff]
    change weightedProduct hm hB f ((), n) = _
    exact weightedProduct_coeff hm hB f ((), n)
  have H := productField_coe_ae hm hB f
  rw [← he] at H
  have hi : (source (multiplier hm hB f) : AddCircle boundaryPeriod → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun x ↦
        ((i12 (multiplier hm hB f) () : AddCircle boundaryPeriod → ℝ) x : ℂ) :=
    ContinuousLinearMap.coeFn_compLpL (@RCLike.ofRealCLM ℂ _) (i12 (multiplier hm hB f) ())
  filter_upwards [hi, H] with x hx hprod
  exact Complex.ofReal_injective (hx.symm.trans hprod)

include hm in
/-- Every real Lipschitz coefficient on the compact circle yields an actual
bounded H¹/² multiplication operator. A supremum bound is constructed. -/
theorem exists_multiplier : ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : B12 Unit, ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
      (i12 (T f) () : AddCircle boundaryPeriod → ℝ) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ m x * (i12 f () : AddCircle boundaryPeriod → ℝ) x := by
  obtain ⟨B, hbound⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuous.continuousOn
  have hB : ∀ x, ‖m x‖ ≤ B := fun x ↦ hbound x (mem_univ x)
  obtain ⟨C, hC, hb⟩ := exists_multiply_norm_bound hm hB
  exact ⟨multiplier hm hB, C, hC, fun f ↦ ⟨hb f, multiplier_field_ae hm hB f⟩⟩

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiply_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply_coeff

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.exists_multiply_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_multiply_norm_bound

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiplyLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplyLinear

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplier

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiplier_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplier_coeff

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.multiplier_field_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplier_field_ae

/-- info: 'SteklovLean.BoundaryH12MultiplierOperator.exists_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_multiplier

end SteklovLean.BoundaryH12MultiplierOperator
