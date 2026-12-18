module

public import SteklovLean.ProductCollarH32Trace
public import SteklovLean.BoundaryRellichEmbedding
public import SteklovLean.FiniteCurvedProductCollarConormalFromW22

@[expose] public section

/-!
# A Poisson lift for `H^(3/2)` Fourier boundary data

This file constructs the scalar Fourier profiles needed for a right inverse to the boundary trace
on a product collar.  At frequency `n` the boundary coefficient `b` is extended by
`exp (-sqrt (1+n²) t) b`.  The profile has the prescribed value at `t = 0`, respects the real
Fourier symmetry, and its trace-controlling `H²` energy is bounded by exactly the `H^(3/2)`
boundary weight.

The construction here is coefficient-level.  The subsequent geometric step packages these
profiles as a collar Sobolev element, cuts them off before the inner collar edge, and transports
them into the global completed `W²,²` space.
-/

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.BoundaryCircle

/-- The positive Poisson decay rate at Fourier frequency `n`. -/
def poissonRate (n : ℤ) : ℝ := Real.sqrt (1 + (n : ℝ) ^ 2)

theorem poissonRate_pos (n : ℤ) : 0 < poissonRate n := by
  unfold poissonRate
  positivity

theorem poissonRate_sq (n : ℤ) : poissonRate n ^ 2 = 1 + (n : ℝ) ^ 2 := by
  unfold poissonRate
  rw [Real.sq_sqrt]
  positivity

/-- The exponentially decaying extension of one complex Fourier coefficient. -/
def poissonMode (n : ℤ) (b : ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-poissonRate n * t) : ℂ) * b

@[simp] theorem poissonMode_zero (n : ℤ) (b : ℂ) : poissonMode n b 0 = b := by
  simp [poissonMode]

theorem poissonMode_neg_frequency (n : ℤ) (b : ℂ) (t : ℝ) :
    poissonMode (-n) (conj b) t = conj (poissonMode n b t) := by
  have hr : poissonRate (-n) = poissonRate n := by simp [poissonRate]
  rw [poissonMode, poissonMode, hr]
  rw [map_mul, Complex.conj_ofReal]

theorem poissonMode_hasDerivAt (n : ℤ) (b : ℂ) (t : ℝ) :
    HasDerivAt (poissonMode n b)
      ((-poissonRate n : ℝ) • poissonMode n b t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-poissonRate n * s))
      (-poissonRate n * Real.exp (-poissonRate n * t)) t := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      ((hasDerivAt_id t).const_mul (-poissonRate n)).exp
  have hc := he.ofReal_comp.mul_const b
  change HasDerivAt (fun s : ℝ => (Real.exp (-poissonRate n * s) : ℂ) * b) _ t
  simpa only [poissonMode, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul,
    neg_mul, mul_assoc] using hc

theorem poissonMode_deriv (n : ℤ) (b : ℂ) :
    deriv (poissonMode n b) = fun t => (-poissonRate n : ℝ) • poissonMode n b t := by
  funext t
  exact (poissonMode_hasDerivAt n b t).deriv

theorem poissonMode_second_deriv (n : ℤ) (b : ℂ) :
    deriv (deriv (poissonMode n b)) =
      fun t => (poissonRate n ^ 2 : ℝ) • poissonMode n b t := by
  rw [poissonMode_deriv]
  funext t
  have h := (poissonMode_hasDerivAt n b t).const_smul (-poissonRate n)
  change deriv ((-poissonRate n : ℝ) • poissonMode n b) t = _
  rw [h.deriv]
  simp only [smul_smul]
  congr 1
  ring

theorem poissonMode_contDiff (n : ℤ) (b : ℂ) : ContDiff ℝ 1 (poissonMode n b) := by
  exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))).mul contDiff_const)

private theorem poisson_exp_sq_integral_le (n : ℤ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) ≤
      1 / (2 * poissonRate n) := by
  have hr : 0 < poissonRate n := poissonRate_pos n
  have hfun : (fun t : ℝ => Real.exp (-poissonRate n * t) ^ 2) =
      fun t => Real.exp ((-2 * poissonRate n) * t) := by
    funext t
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hfun, intervalIntegral.integral_of_le ha]
  have hi : IntegrableOn (fun t : ℝ => Real.exp ((-2 * poissonRate n) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  calc
    (∫ t in Ioc (0 : ℝ) a, Real.exp ((-2 * poissonRate n) * t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp ((-2 * poissonRate n) * t) := by
      apply setIntegral_mono_set hi
      · filter_upwards [] with t
        positivity
      · exact Filter.Eventually.of_forall (fun t ht => Set.Ioc_subset_Ioi_self ht)
    _ = 1 / (2 * poissonRate n) := by
      rw [integral_exp_mul_Ioi (by linarith) 0]
      simp

private theorem poissonMode_norm_sq (n : ℤ) (b : ℂ) (t : ℝ) :
    ‖poissonMode n b t‖ ^ 2 = Real.exp (-poissonRate n * t) ^ 2 * ‖b‖ ^ 2 := by
  rw [poissonMode, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]

private theorem poissonMode_deriv_norm_sq (n : ℤ) (b : ℂ) (t : ℝ) :
    ‖deriv (poissonMode n b) t‖ ^ 2 =
      poissonRate n ^ 2 * (Real.exp (-poissonRate n * t) ^ 2 * ‖b‖ ^ 2) := by
  rw [poissonMode_deriv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (le_of_lt (poissonRate_pos n)), mul_pow, poissonMode_norm_sq]

private theorem poissonMode_second_deriv_norm_sq (n : ℤ) (b : ℂ) (t : ℝ) :
    ‖deriv (deriv (poissonMode n b)) t‖ ^ 2 =
      poissonRate n ^ 4 * (Real.exp (-poissonRate n * t) ^ 2 * ‖b‖ ^ 2) := by
  rw [poissonMode_second_deriv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), mul_pow, poissonMode_norm_sq]
  ring

private theorem poissonRate_cube_eq_weight (n : ℤ) :
    poissonRate n ^ 3 = (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
  have hb : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  rw [show poissonRate n ^ 3 = (poissonRate n ^ 2) * poissonRate n by ring,
    poissonRate_sq, poissonRate]
  rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hb]
  simp only [Real.rpow_one]
  rw [Real.sqrt_eq_rpow]

/-- Each Poisson mode costs at most its exact `H^(3/2)` boundary weight in the
trace-controlling product-collar `H²` energy. -/
theorem productCollarH2ModeEnergy_poissonMode_le {a : ℝ} (ha : 0 ≤ a)
    (n : ℤ) (b : ℂ) :
    productCollarH2ModeEnergy a (fun m => poissonMode m (if m = n then b else 0)) n ≤
      (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖b‖ ^ 2 := by
  have hr : 0 < poissonRate n := poissonRate_pos n
  have hint := poisson_exp_sq_integral_le n ha
  simp only [productCollarH2ModeEnergy, if_pos, poissonMode_norm_sq,
    poissonMode_deriv_norm_sq]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  calc
    (1 + (n : ℝ) ^ 2) ^ 2 *
          ((∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2) +
        (1 + (n : ℝ) ^ 2) *
          (poissonRate n ^ 2 *
            ((∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2)) =
        2 * poissonRate n ^ 4 *
          (∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2 := by
      rw [← poissonRate_sq]
      ring
    _ ≤ 2 * poissonRate n ^ 4 * (1 / (2 * poissonRate n)) * ‖b‖ ^ 2 := by
      gcongr
    _ = (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖b‖ ^ 2 := by
      rw [← poissonRate_cube_eq_weight]
      field_simp

/-- The complete mode energy, including the second normal derivative, costs at most `3/2` times
the exact `H^(3/2)` boundary weight. -/
theorem fullProductCollarH2ModeEnergy_poissonMode_le {a : ℝ} (ha : 0 ≤ a)
    (n : ℤ) (b : ℂ) :
    fullProductCollarH2ModeEnergy a
        (fun m => poissonMode m (if m = n then b else 0)) n ≤
      (3 / 2 : ℝ) * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖b‖ ^ 2 := by
  have hr : 0 < poissonRate n := poissonRate_pos n
  have hint := poisson_exp_sq_integral_le n ha
  simp only [fullProductCollarH2ModeEnergy, productCollarH2ModeEnergy, if_pos,
    poissonMode_norm_sq, poissonMode_deriv_norm_sq, poissonMode_second_deriv_norm_sq]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  calc
    (1 + (n : ℝ) ^ 2) ^ 2 *
          ((∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2) +
        (1 + (n : ℝ) ^ 2) *
          (poissonRate n ^ 2 *
            ((∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2)) +
        poissonRate n ^ 4 *
          ((∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2) =
      3 * poissonRate n ^ 4 *
        (∫ t in (0 : ℝ)..a, Real.exp (-poissonRate n * t) ^ 2) * ‖b‖ ^ 2 := by
      rw [← poissonRate_sq]
      ring
    _ ≤ 3 * poissonRate n ^ 4 * (1 / (2 * poissonRate n)) * ‖b‖ ^ 2 := by
      gcongr
    _ = (3 / 2 : ℝ) * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖b‖ ^ 2 := by
      rw [← poissonRate_cube_eq_weight]
      field_simp

section FiniteBoundary

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- Apply the Poisson profile to every coefficient of genuine real `H^(3/2)` boundary data. -/
def poissonCoeff (f : ActualBoundarySobolevScale.B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) : ℂ := poissonMode n (f.1 (k, n)) t

@[simp] theorem poissonCoeff_zero (f : ActualBoundarySobolevScale.B32 κ) (k : κ) (n : ℤ) :
    poissonCoeff f k n 0 = f.1 (k, n) := poissonMode_zero _ _

theorem poissonCoeff_reality (f : ActualBoundarySobolevScale.B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    poissonCoeff f k (-n) t = conj (poissonCoeff f k n t) := by
  rw [poissonCoeff, poissonCoeff, f.property (k, n)]
  exact poissonMode_neg_frequency n (f.1 (k, n)) t

theorem poissonCoeff_contDiff (f : ActualBoundarySobolevScale.B32 κ) (k : κ) (n : ℤ) :
    ContDiff ℝ 1 (poissonCoeff f k n) := poissonMode_contDiff _ _

theorem productCollarH2ModeEnergy_poissonCoeff_le {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) (p : κ × ℤ) :
    productCollarH2ModeEnergy a (poissonCoeff f p.1) p.2 ≤
      (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 := by
  unfold poissonCoeff
  simpa [productCollarH2ModeEnergy] using
    productCollarH2ModeEnergy_poissonMode_le ha p.2 (f.1 p)

theorem productCollarH2ModeEnergy_poissonCoeff_nonneg {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) (p : κ × ℤ) :
    0 ≤ productCollarH2ModeEnergy a (poissonCoeff f p.1) p.2 := by
  unfold productCollarH2ModeEnergy
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖poissonCoeff f p.1 p.2 t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖deriv (poissonCoeff f p.1 p.2) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  positivity

theorem fullProductCollarH2ModeEnergy_poissonCoeff_le {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) (p : κ × ℤ) :
    fullProductCollarH2ModeEnergy a (poissonCoeff f p.1) p.2 ≤
      (3 / 2 : ℝ) * (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 := by
  unfold poissonCoeff
  simpa [fullProductCollarH2ModeEnergy, productCollarH2ModeEnergy] using
    fullProductCollarH2ModeEnergy_poissonMode_le ha p.2 (f.1 p)

/-- The complete six-slot `H²` mode energy of the Poisson family is summable. -/
theorem summable_fullProductCollarH2ModeEnergy_poissonCoeff {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    Summable fun p : κ × ℤ =>
      fullProductCollarH2ModeEnergy a (poissonCoeff f p.1) p.2 := by
  have hs : Summable fun p : κ × ℤ =>
      (3 / 2 : ℝ) * (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 :=
    ((summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).mul_left (3 / 2 : ℝ)).congr
      (fun p => by ring)
  refine hs.of_nonneg_of_le
    (fun p => fullProductCollarH2ModeEnergy_nonneg ha (poissonCoeff f p.1) p.2)
    (fullProductCollarH2ModeEnergy_poissonCoeff_le ha f)

/-- The total complete six-slot collar energy is bounded by `3/2` times the squared boundary
norm.  This is the estimate used to make finite Fourier Poisson lifts Cauchy. -/
theorem tsum_fullProductCollarH2ModeEnergy_poissonCoeff_le {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    (∑' p : κ × ℤ, fullProductCollarH2ModeEnergy a (poissonCoeff f p.1) p.2) ≤
      (3 / 2 : ℝ) * ‖f‖ ^ 2 := by
  change _ ≤ (3 / 2 : ℝ) * ‖f.1‖ ^ 2
  rw [finiteHs_norm_sq_eq_tsum]
  calc
    _ ≤ ∑' p : κ × ℤ,
        (3 / 2 : ℝ) * (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 :=
      Summable.tsum_le_tsum (fullProductCollarH2ModeEnergy_poissonCoeff_le ha f)
        (summable_fullProductCollarH2ModeEnergy_poissonCoeff ha f)
        (((summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).mul_left (3 / 2 : ℝ)).congr
          (fun p => by ring))
    _ = (3 / 2 : ℝ) * ∑' p : κ × ℤ,
        (1 + (p.2 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 p‖ ^ 2 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      ring

/-- The complete family of Poisson profiles has summable product-collar `H²` energy. -/
theorem summable_productCollarH2ModeEnergy_poissonCoeff {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    Summable fun p : κ × ℤ => productCollarH2ModeEnergy a (poissonCoeff f p.1) p.2 := by
  refine (summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1).of_nonneg_of_le
    (productCollarH2ModeEnergy_poissonCoeff_nonneg ha f)
    (productCollarH2ModeEnergy_poissonCoeff_le ha f)

/-- Global coefficient-level lift estimate: the collar energy of all Poisson profiles is bounded
by the squared norm of the original `B32` boundary datum. -/
theorem productCollarH2Energy_poissonCoeff_le {a : ℝ} (ha : 0 ≤ a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    productCollarH2Energy a (poissonCoeff f) ≤ ‖f‖ ^ 2 := by
  unfold productCollarH2Energy
  change (∑' p : κ × ℤ, productCollarH2ModeEnergy a (poissonCoeff f p.1) p.2) ≤ _
  change _ ≤ ‖f.1‖ ^ 2
  rw [finiteHs_norm_sq_eq_tsum]
  exact Summable.tsum_le_tsum (productCollarH2ModeEnergy_poissonCoeff_le ha f)
    (summable_productCollarH2ModeEnergy_poissonCoeff ha f)
    (summable_finiteHs_weight (s := (3 / 2 : ℝ)) f.1)

theorem poissonCoeff_add (f g : ActualBoundarySobolevScale.B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    poissonCoeff (f + g) k n t = poissonCoeff f k n t + poissonCoeff g k n t := by
  have hadd := finiteHs_ae_eq_pointwise_functions
    (s := (3 / 2 : ℝ)) (Lp.coeFn_add f.1 g.1) (k, n)
  have hadd' : (f + g).1 (k, n) = f.1 (k, n) + g.1 (k, n) := by
    change (f.1 + g.1) (k, n) = f.1 (k, n) + g.1 (k, n)
    simpa only [Pi.add_apply] using hadd
  unfold poissonCoeff poissonMode
  rw [hadd']
  ring

theorem poissonCoeff_smul (r : ℝ) (f : ActualBoundarySobolevScale.B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    poissonCoeff (r • f) k n t = r • poissonCoeff f k n t := by
  have hsmul := finiteHs_ae_eq_pointwise_functions
    (s := (3 / 2 : ℝ)) (Lp.coeFn_smul r f.1) (k, n)
  have hsmul' : (r • f).1 (k, n) = r • f.1 (k, n) := by
    change (r • f.1) (k, n) = r • f.1 (k, n)
    simpa only [Pi.smul_apply] using hsmul
  unfold poissonCoeff poissonMode
  rw [hsmul']
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The Poisson coefficient construction as a genuine real-linear map. -/
noncomputable def poissonCoeffLinear :
    ActualBoundarySobolevScale.B32 κ →ₗ[ℝ] κ → ℤ → ℝ → ℂ where
  toFun := poissonCoeff
  map_add' f g := by
    funext k n t
    exact poissonCoeff_add f g k n t
  map_smul' r f := by
    funext k n t
    exact poissonCoeff_smul r f k n t

@[simp] theorem poissonCoeffLinear_apply (f : ActualBoundarySobolevScale.B32 κ)
    (k : κ) (n : ℤ) (t : ℝ) :
    poissonCoeffLinear f k n t = poissonCoeff f k n t := rfl

/-- Coefficient-level product-collar trace data supplied entirely by the explicit Poisson lift.
Its energy constant is one.  This package is the local analytic input needed to realise the lift
inside an actual collar Sobolev carrier. -/
noncomputable def poissonTraceData {a : ℝ} (ha : 0 < a) :
    ProductCollarFourierTraceData (ActualBoundarySobolevScale.B32 κ) κ a where
  width_pos := ha
  coeff := poissonCoeffLinear
  coeff_contDiff := fun f k n => poissonCoeff_contDiff f k n
  coeff_reality := fun f k n t => poissonCoeff_reality f k n t
  energy_summable := fun f => summable_productCollarH2ModeEnergy_poissonCoeff ha.le f
  energyConstant := 1
  energyConstant_nonneg := zero_le_one
  energy_bound := fun f => by
    change productCollarH2Energy a (poissonCoeff f) ≤ 1 ^ 2 * ‖f‖ ^ 2
    simpa using productCollarH2Energy_poissonCoeff_le ha.le f

/-- Taking the constructed boundary trace of the Poisson coefficient lift returns the original
`H^(3/2)` datum exactly. -/
theorem poissonTraceData_boundaryB32 {a : ℝ} (ha : 0 < a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    (poissonTraceData (κ := κ) ha).boundaryB32 f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  rw [(poissonTraceData (κ := κ) ha).boundaryB32_apply]
  exact poissonCoeff_zero f p.1 p.2

/-- The continuous trace assembled from the explicit Poisson data is the identity on `B32`.
Equivalently, the coefficient lift is an exact right inverse before geometric collar transport. -/
theorem poissonTraceData_boundaryTrace {a : ℝ} (ha : 0 < a)
    (f : ActualBoundarySobolevScale.B32 κ) :
    (poissonTraceData (κ := κ) ha).boundaryTrace f = f := by
  rw [(poissonTraceData (κ := κ) ha).boundaryTrace_apply]
  exact poissonTraceData_boundaryB32 ha f

end FiniteBoundary

end SteklovLean.BoundaryCircle

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.productCollarH2ModeEnergy_poissonMode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.productCollarH2ModeEnergy_poissonMode_le

/-- info: 'SteklovLean.BoundaryCircle.fullProductCollarH2ModeEnergy_poissonMode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.fullProductCollarH2ModeEnergy_poissonMode_le

/-- info: 'SteklovLean.BoundaryCircle.productCollarH2Energy_poissonCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.productCollarH2Energy_poissonCoeff_le

/-- info: 'SteklovLean.BoundaryCircle.summable_fullProductCollarH2ModeEnergy_poissonCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.summable_fullProductCollarH2ModeEnergy_poissonCoeff

/-- info: 'SteklovLean.BoundaryCircle.tsum_fullProductCollarH2ModeEnergy_poissonCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.tsum_fullProductCollarH2ModeEnergy_poissonCoeff_le

/-- info: 'SteklovLean.BoundaryCircle.poissonTraceData_boundaryTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.poissonTraceData_boundaryTrace

end AxiomCheck
