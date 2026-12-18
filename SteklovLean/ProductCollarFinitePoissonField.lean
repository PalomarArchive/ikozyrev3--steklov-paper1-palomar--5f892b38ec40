module

public import SteklovLean.ProductCollarH32PoissonApproximation

@[expose] public section

/-!
# Physical finite Fourier representatives of the product-collar Poisson lift

The coefficient-level Poisson lift is realized here, at every finite symmetric cutoff, by an
actual pointwise function on the product collar.  Its angular Fourier coefficients are computed
exactly.  These functions are the concrete smooth approximants needed for the subsequent passage
to the geometric `W²,²` completion.
-/

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.ProductCollarFinitePoissonField

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The symmetric integer frequency window used by the finite Poisson representatives. -/
def frequencyWindow (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The actual finite Fourier Poisson field on one boundary component of the flat product collar. -/
def finitePoissonField (f : B32 κ) (k : κ) (N : ℕ)
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ n ∈ frequencyWindow N, poissonCoeff f k n t * fourier n θ

theorem finitePoissonField_continuous_angular (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) :
    Continuous (finitePoissonField f k N t) := by
  unfold finitePoissonField
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul (fourier n).continuous

theorem mem_frequencyWindow_neg (N : ℕ) (n : ℤ) :
    -n ∈ frequencyWindow N ↔ n ∈ frequencyWindow N := by
  simp only [frequencyWindow, Finset.mem_Icc]
  omega

/-- Conjugate-symmetric boundary coefficients synthesize an actually real-valued finite field. -/
theorem finitePoissonField_reality (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    conj (finitePoissonField f k N t θ) = finitePoissonField f k N t θ := by
  classical
  unfold finitePoissonField
  rw [map_sum]
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro n
    simpa using (mem_frequencyWindow_neg N n).symm
  · intro n hn
    simp only [Equiv.neg_apply, map_mul]
    rw [← poissonCoeff_reality f k n t, ← fourier_neg]

/-- The real scalar on the product circle underlying the conjugate-symmetric complex sum. -/
def finitePoissonRealField (f : B32 κ) (k : κ) (N : ℕ)
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (finitePoissonField f k N t θ).re

theorem ofReal_finitePoissonRealField (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (finitePoissonRealField f k N t θ : ℂ) = finitePoissonField f k N t θ := by
  exact Complex.conj_eq_iff_re.mp (finitePoissonField_reality f k N t θ)

/-- The finite physical field has exactly the truncated Poisson coefficients. -/
theorem fourierCoeff_finitePoissonField (f : B32 κ) (k : κ) (N : ℕ)
    (t : ℝ) (m : ℤ) :
    fourierCoeff (finitePoissonField f k N t) m =
      if m ∈ frequencyWindow N then poissonCoeff f k m t else 0 := by
  classical
  unfold finitePoissonField
  have hint : ∀ n ∈ frequencyWindow N,
      Integrable (fun θ : AddCircle (2 * Real.pi) =>
        poissonCoeff f k n t * fourier n θ) AddCircle.haarAddCircle := by
    intro n hn
    have hc : Continuous (fun θ : AddCircle (2 * Real.pi) =>
        poissonCoeff f k n t * fourier n θ) :=
      continuous_const.mul (fourier n).continuous
    have hi := hc.continuousOn.integrableOn_compact
      (μ := AddCircle.haarAddCircle)
      (isCompact_univ : IsCompact (univ : Set (AddCircle (2 * Real.pi))))
    rwa [integrableOn_univ] at hi
  have hsum := fourierCoeff.sum (frequencyWindow N)
    (fun (n : ℤ) (θ : AddCircle (2 * Real.pi)) =>
      poissonCoeff f k n t * fourier n θ) hint
  have hmcoeff := congrFun hsum m
  simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier,
    Pi.single_apply] at hmcoeff
  rw [show (fun θ : AddCircle (2 * Real.pi) =>
      ∑ n ∈ frequencyWindow N, poissonCoeff f k n t * fourier n θ) =
      ∑ n ∈ frequencyWindow N,
        (fun θ : AddCircle (2 * Real.pi) => poissonCoeff f k n t * fourier n θ) by
    funext θ
    simp only [Finset.sum_apply]]
  rw [hmcoeff]
  by_cases hm : m ∈ frequencyWindow N
  · simp [hm]
  · simp [hm]

/-- At the boundary, the physical finite field reads the symmetric truncation of the datum. -/
theorem fourierCoeff_finitePoissonField_zero (f : B32 κ) (k : κ) (N : ℕ) (m : ℤ) :
    fourierCoeff (finitePoissonField f k N 0) m =
      if m ∈ frequencyWindow N then f.1 (k, m) else 0 := by
  rw [fourierCoeff_finitePoissonField, poissonCoeff_zero]

/-- The genuine real scalar representative has the same exact truncated complex Fourier data. -/
theorem fourierCoeff_finitePoissonRealField (f : B32 κ) (k : κ) (N : ℕ)
    (t : ℝ) (m : ℤ) :
    fourierCoeff (fun θ => (finitePoissonRealField f k N t θ : ℂ)) m =
      if m ∈ frequencyWindow N then poissonCoeff f k m t else 0 := by
  rw [show (fun θ => (finitePoissonRealField f k N t θ : ℂ)) =
      finitePoissonField f k N t by
    funext θ
    exact ofReal_finitePoissonRealField f k N t θ]
  exact fourierCoeff_finitePoissonField f k N t m

/-- The real-angle representative of the finite Poisson field.  Unlike an `L²` representative,
this is an honest pointwise function on the coordinate plane. -/
def finitePoissonPlaneField (f : B32 κ) (k : κ) (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ frequencyWindow N,
    poissonCoeff f k n p.1 * Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))

/-- The actual real smooth scalar on the coordinate plane. -/
def finitePoissonRealPlaneField (f : B32 κ) (k : κ) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  (finitePoissonPlaneField f k N p).re

/-- Every finite Poisson coordinate-plane representative is smooth in both collar variables. -/
theorem finitePoissonPlaneField_contDiff (f : B32 κ) (k : κ) (N : ℕ) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (finitePoissonPlaneField f k N) := by
  unfold finitePoissonPlaneField poissonCoeff poissonMode
  apply ContDiff.sum
  intro n hn
  have ht : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => (Real.exp (-poissonRate n * p.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))
  have hθ : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => Complex.exp (Complex.I * (n : ℂ) * (p.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  exact (ht.mul contDiff_const).mul hθ

theorem finitePoissonRealPlaneField_contDiff (f : B32 κ) (k : κ) (N : ℕ) :
    ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) (finitePoissonRealPlaneField f k N) :=
  Complex.reCLM.contDiff.comp (finitePoissonPlaneField_contDiff f k N)

/-- The coordinate-plane formula descends to the same pointwise field on the period-`2π` circle. -/
theorem finitePoissonPlaneField_eq_circle (f : B32 κ) (k : κ) (N : ℕ)
    (t θ : ℝ) :
    finitePoissonPlaneField f k N (t, θ) =
      finitePoissonField f k N t (θ : AddCircle (2 * Real.pi)) := by
  unfold finitePoissonPlaneField finitePoissonField
  apply Finset.sum_congr rfl
  intro n hn
  rw [fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- The smooth coordinate-plane representative is pointwise the complexification of its real
part, so it defines a genuine real scalar field. -/
theorem ofReal_re_finitePoissonPlaneField (f : B32 κ) (k : κ) (N : ℕ) (p : ℝ × ℝ) :
    ((finitePoissonPlaneField f k N p).re : ℂ) = finitePoissonPlaneField f k N p := by
  rw [Complex.conj_eq_iff_re.symm]
  rw [finitePoissonPlaneField_eq_circle]
  exact finitePoissonField_reality f k N p.1 (p.2 : AddCircle (2 * Real.pi))

end SteklovLean.ProductCollarFinitePoissonField

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarFinitePoissonField.fourierCoeff_finitePoissonField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFinitePoissonField.fourierCoeff_finitePoissonField

/-- info: 'SteklovLean.ProductCollarFinitePoissonField.finitePoissonPlaneField_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFinitePoissonField.finitePoissonPlaneField_contDiff

/-- info: 'SteklovLean.ProductCollarFinitePoissonField.fourierCoeff_finitePoissonRealField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFinitePoissonField.fourierCoeff_finitePoissonRealField

end AxiomCheck
