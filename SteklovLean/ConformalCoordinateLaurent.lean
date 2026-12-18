module

public import SteklovLean.ConformalPunctureCoordinateInvariance
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-!
# Laurent expansion under a holomorphic puncture-coordinate change

This module supplies the local complex-analysis certificate behind coordinate
independence.  A holomorphic change fixing the puncture factors as
`tau z = z * dslope tau 0 z`; if its derivative is nonzero, negative powers of
the analytic factor admit finite Taylor expansions with analytic remainders.
-/

noncomputable section

open Filter Metric Set
open scoped ComplexConjugate
open scoped Topology

namespace SteklovLean.ConformalCoordinateLaurent

open HigherOrderPuncturePrincipalParts
open ConformalPunctureCoordinateInvariance

private theorem re_fin_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  simpa using map_sum Complex.reCLM f Finset.univ

private theorem im_fin_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).im = ∑ i, (f i).im := by
  simpa using map_sum Complex.imCLM f Finset.univ

/-- An analytic function is uniformly norm-bounded on some positive ball
about its analytic point. -/
theorem AnalyticAt.exists_ball_norm_le {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ C := by
  have hevent : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ ball (f 0) 1 :=
    hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨r, hr, ‖f 0‖ + 1, ?_⟩
  intro z hz
  have hdist : dist (f z) (f 0) < 1 := hball hz
  have hnorm : ‖f z - f 0‖ < 1 := by simpa [dist_eq_norm] using hdist
  calc
    ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + ‖f 0‖ := by linarith
    _ = ‖f 0‖ + 1 := by ring

/-- A continuous real function is bounded in absolute value near a point. -/
theorem ContinuousAt.eventually_abs_le {f : ℂ → ℝ} (hf : ContinuousAt f 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), |f z| ≤ |f 0| + 1 := by
  have hevent : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ ball (f 0) 1 :=
    hf.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  filter_upwards [hevent] with z hz
  have hdist : |f z - f 0| < 1 := by simpa [Real.dist_eq] using hz
  calc
    |f z| = |(f z - f 0) + f 0| := by congr 1; ring
    _ ≤ |f z - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + 1 := by linarith

/-- The divided slope of a holomorphic germ is again holomorphic at the
centre. -/
theorem analyticAt_dslope_zero {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ 0) :
    AnalyticAt ℂ (dslope τ 0) 0 := by
  obtain ⟨R, hR, hτR⟩ := hτ.exists_ball_analyticOnNhd
  have hs : AnalyticOnNhd ℂ (dslope τ 0) (ball 0 R) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr
      hτR.differentiableOn).analyticOnNhd isOpen_ball
  exact hs 0 (mem_ball_self hR)

/-- Exact factorization of a germ fixing the puncture. -/
theorem eq_mul_dslope_zero {τ : ℂ → ℂ} (hτ0 : τ 0 = 0) (z : ℂ) :
    τ z = z * dslope τ 0 z := by
  have h := sub_smul_dslope τ 0 z
  simpa [hτ0, smul_eq_mul] using h.symm

/-- The nonvanishing factor in a conformal coordinate change has analytic
negative powers. -/
theorem analyticAt_inv_pow_dslope {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ 0)
    (hderiv : deriv τ 0 ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z ↦ ((dslope τ 0 z) ^ j)⁻¹) 0 := by
  exact ((analyticAt_dslope_zero hτ).pow j).inv
    (pow_ne_zero j (by simpa only [dslope_same] using hderiv))

/-- Multiplying an order-`j` pole by a lower nonnegative power lowers its
pole order by that power. -/
theorem complexPole_mul_pow {i j : ℕ} (hij : i ≤ j) {z : ℂ} (hz : z ≠ 0) :
    complexPole j z * z ^ i = complexPole (j - i) z := by
  rw [complexPole, show (z ^ j)⁻¹ = z ^ (-(j : ℤ)) by simp [zpow_neg],
    ← zpow_natCast, ← zpow_add₀ hz]
  have hexp : -(j : ℤ) + (i : ℤ) = -((j - i : ℕ) : ℤ) := by omega
  rw [hexp]
  simp [complexPole, zpow_neg]

/-- A pole transforms as the same pole in the old coordinate times the
inverse power of the holomorphic nonvanishing factor. -/
theorem complexPole_comp_eq {τ : ℂ → ℂ} (hτ0 : τ 0 = 0) (j : ℕ) (z : ℂ) :
    complexPole j (τ z) =
      complexPole j z * ((dslope τ 0 z) ^ j)⁻¹ := by
  rw [complexPole, eq_mul_dslope_zero hτ0, mul_pow, mul_inv]
  rfl

/-- Taylor expansion of the inverse analytic factor to precisely the order
needed by an order-`j` pole.  The remainder is analytic and hence locally
bounded. -/
theorem exists_inv_pow_factor_taylor {τ : ℂ → ℂ} (hτ : AnalyticAt ℂ τ 0)
    (hderiv : deriv τ 0 ≠ 0) (j : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ z, ((dslope τ 0 z) ^ j)⁻¹ =
        (∑ i ∈ Finset.range j,
          (z ^ i / i.factorial) * iteratedDeriv i
            (fun w ↦ ((dslope τ 0 w) ^ j)⁻¹) 0) + z ^ j * F z) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ C := by
  obtain ⟨F, hF, hshape⟩ :=
    (analyticAt_inv_pow_dslope hτ hderiv j).exists_eq_sum_add_pow_mul j
  refine ⟨F, hF, ?_, AnalyticAt.exists_ball_norm_le hF⟩
  intro z
  simpa only [smul_eq_mul] using hshape z

/-- A holomorphic order-`j` pole in the new coordinate is a finite Laurent
principal part in the old coordinate plus an analytic remainder. -/
theorem exists_complexPole_comp_laurent {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) (j : ℕ) :
    ∃ a : ℕ → ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ z ≠ 0, complexPole j (τ z) =
        (∑ i ∈ Finset.range j, a i * complexPole (j - i) z) + F z) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ C := by
  obtain ⟨F, hF, hshape, hFbounded⟩ :=
    exists_inv_pow_factor_taylor hτ hderiv j
  let a : ℕ → ℂ := fun i ↦
    iteratedDeriv i (fun w ↦ ((dslope τ 0 w) ^ j)⁻¹) 0 / i.factorial
  refine ⟨a, F, hF, ?_, hFbounded⟩
  intro z hz
  rw [complexPole_comp_eq hτ0, hshape, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≤ j := (Finset.mem_range.mp hi).le
    rw [← complexPole_mul_pow hij hz]
    dsimp [a]
    ring
  · rw [complexPole]
    exact inv_mul_cancel_left₀ (pow_ne_zero j hz) (F z)

@[simp] theorem realIndex_ne_zero {N : ℕ} (j : Fin N) :
    realIndex j ≠ (0 : Fin (2 * N + 1)) := by
  intro h
  have := congrArg Fin.val h
  simp [realIndex] at this

@[simp] theorem imaginaryIndex_ne_zero {N : ℕ} (j : Fin N) :
    imaginaryIndex j ≠ (0 : Fin (2 * N + 1)) := by
  intro h
  have := congrArg Fin.val h
  simp [imaginaryIndex] at this

@[simp] theorem zero_ne_realIndex {N : ℕ} (j : Fin N) :
    (0 : Fin (2 * N + 1)) ≠ realIndex j := (realIndex_ne_zero j).symm

@[simp] theorem zero_ne_imaginaryIndex {N : ℕ} (j : Fin N) :
    (0 : Fin (2 * N + 1)) ≠ imaginaryIndex j := (imaginaryIndex_ne_zero j).symm

@[simp] theorem realIndex_inj {N : ℕ} {j k : Fin N} :
    realIndex j = realIndex k ↔ j = k := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    simp [realIndex] at this
    omega
  · exact congrArg realIndex

@[simp] theorem imaginaryIndex_inj {N : ℕ} {j k : Fin N} :
    imaginaryIndex j = imaginaryIndex k ↔ j = k := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    simp [imaginaryIndex] at this
    omega
  · exact congrArg imaginaryIndex

@[simp] theorem realIndex_ne_imaginaryIndex {N : ℕ} (j k : Fin N) :
    realIndex j ≠ imaginaryIndex k := by
  intro h
  have := congrArg Fin.val h
  simp [realIndex, imaginaryIndex] at this
  omega

@[simp] theorem imaginaryIndex_ne_realIndex {N : ℕ} (j k : Fin N) :
    imaginaryIndex j ≠ realIndex k := by
  exact fun h ↦ realIndex_ne_imaginaryIndex k j h.symm

/-- Real coefficient vector corresponding to the real part of a complex
Laurent polynomial. -/
def realCoefficientsOfComplex {N : ℕ} (b : Fin N → ℂ) :
    Fin (2 * N + 1) → ℝ := fun q ↦
  ∑ k : Fin N,
    ((if q = realIndex k then (b k).re else 0) +
      (if q = imaginaryIndex k then -(b k).im else 0))

@[simp] theorem realCoefficientsOfComplex_zero {N : ℕ} (b : Fin N → ℂ) :
    realCoefficientsOfComplex b 0 = 0 := by
  simp [realCoefficientsOfComplex]

@[simp] theorem realCoefficientsOfComplex_realIndex {N : ℕ}
    (b : Fin N → ℂ) (j : Fin N) :
    realCoefficientsOfComplex b (realIndex j) = (b j).re := by
  simp [realCoefficientsOfComplex]

@[simp] theorem realCoefficientsOfComplex_imaginaryIndex {N : ℕ}
    (b : Fin N → ℂ) (j : Fin N) :
    realCoefficientsOfComplex b (imaginaryIndex j) = -(b j).im := by
  simp [realCoefficientsOfComplex]

/-- The coefficient conversion is exact, including the sign in
`Re ((A+iB)z⁻ᵏ) = A Re(z⁻ᵏ) - B Im(z⁻ᵏ)`. -/
theorem principalPart_realCoefficientsOfComplex {N : ℕ} (b : Fin N → ℂ)
    (z : ℂ) :
    principalPart N (realCoefficientsOfComplex b) z =
      ∑ k : Fin N, (b k * complexPole (k.1 + 1) z).re := by
  simp only [principalPart, realCoefficientsOfComplex_zero, zero_mul,
    realCoefficientsOfComplex_realIndex,
    realCoefficientsOfComplex_imaginaryIndex, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  simp [realPole, imaginaryPole, Complex.mul_re]
  ring

/-- Real coefficient vector corresponding to the imaginary part of a complex
Laurent polynomial. -/
def imaginaryCoefficientsOfComplex {N : ℕ} (b : Fin N → ℂ) :
    Fin (2 * N + 1) → ℝ := fun q ↦
  ∑ k : Fin N,
    ((if q = realIndex k then (b k).im else 0) +
      (if q = imaginaryIndex k then (b k).re else 0))

@[simp] theorem imaginaryCoefficientsOfComplex_zero {N : ℕ} (b : Fin N → ℂ) :
    imaginaryCoefficientsOfComplex b 0 = 0 := by
  simp [imaginaryCoefficientsOfComplex]

@[simp] theorem imaginaryCoefficientsOfComplex_realIndex {N : ℕ}
    (b : Fin N → ℂ) (j : Fin N) :
    imaginaryCoefficientsOfComplex b (realIndex j) = (b j).im := by
  simp [imaginaryCoefficientsOfComplex]

@[simp] theorem imaginaryCoefficientsOfComplex_imaginaryIndex {N : ℕ}
    (b : Fin N → ℂ) (j : Fin N) :
    imaginaryCoefficientsOfComplex b (imaginaryIndex j) = (b j).re := by
  simp [imaginaryCoefficientsOfComplex]

theorem principalPart_imaginaryCoefficientsOfComplex {N : ℕ} (b : Fin N → ℂ)
    (z : ℂ) :
    principalPart N (imaginaryCoefficientsOfComplex b) z =
      ∑ k : Fin N, (b k * complexPole (k.1 + 1) z).im := by
  simp only [principalPart, imaginaryCoefficientsOfComplex_zero, zero_mul,
    imaginaryCoefficientsOfComplex_realIndex,
    imaginaryCoefficientsOfComplex_imaginaryIndex, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  simp [realPole, imaginaryPole, Complex.mul_im]
  ring

/-- Extend complex Laurent coefficients by zero from orders at most `j` to
orders at most `N`. -/
def extendComplexCoefficients {j N : ℕ} (_h : j ≤ N) (b : Fin j → ℂ) :
    Fin N → ℂ := fun k ↦ if hk : k.1 < j then b ⟨k.1, hk⟩ else 0

@[simp] theorem extendComplexCoefficients_castLE {j N : ℕ} (h : j ≤ N)
    (b : Fin j → ℂ) (k : Fin j) :
    extendComplexCoefficients h b (Fin.castLE h k) = b k := by
  simp [extendComplexCoefficients]

theorem sum_extendComplexCoefficients {j N : ℕ} (h : j ≤ N)
    (b : Fin j → ℂ) (z : ℂ) :
    (∑ k : Fin N, extendComplexCoefficients h b k *
        complexPole (k.1 + 1) z) =
      ∑ k : Fin j, b k * complexPole (k.1 + 1) z := by
  let e : Fin j ↪ Fin N := Fin.castLEEmb h
  let f : Fin N → ℂ := fun k ↦
    extendComplexCoefficients h b k * complexPole (k.1 + 1) z
  have hsubset : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin N)) := by simp
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      k ∉ Finset.univ.map e → f k = 0 := by
    intro k _ hk
    have hnot : ¬k.1 < j := by
      intro hkj
      let q : Fin j := ⟨k.1, hkj⟩
      have heq : e q = k := by apply Fin.ext; rfl
      exact hk (by rw [← heq]; simp)
    simp [f, extendComplexCoefficients, hnot]
  calc
    (∑ k : Fin N, extendComplexCoefficients h b k *
        complexPole (k.1 + 1) z) = (∑ k ∈ Finset.univ, f k) := by simp [f]
    _ = (∑ k ∈ Finset.univ.map e, f k) := by
      simpa only [Finset.sum_const_zero, add_zero] using
        (Finset.sum_subset hsubset hzero).symm
    _ = (∑ k ∈ Finset.univ, f (e k)) := Finset.sum_map _ _ _
    _ = ∑ k : Fin j, b k * complexPole (k.1 + 1) z := by
      apply Finset.sum_congr rfl
      intro k _
      simp [f, e]

/-- Reverse the Taylor indices into increasing Laurent pole order. -/
theorem sum_range_descending_complexPole (a : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.range j, a i * complexPole (j - i) z) =
      ∑ k : Fin j, a (Fin.rev k).1 * complexPole (k.1 + 1) z := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin j, a i.1 * complexPole (j - i.1) z) =
        ∑ i : Fin j,
          a (Fin.rev (Fin.rev i)).1 * complexPole ((Fin.rev i).1 + 1) z := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Fin.rev_rev]
            congr 2
            change j - i.1 = j - (i.1 + 1) + 1
            omega
    _ = ∑ k : Fin j, a (Fin.rev k).1 * complexPole (k.1 + 1) z :=
      (Equiv.sum_comp Fin.revPerm
        (fun k : Fin j ↦ a (Fin.rev k).1 * complexPole (k.1 + 1) z))

/-- The transformed order-`j` complex pole is the real-part-compatible
Laurent polynomial of orders `1,...,j` plus a bounded analytic remainder. -/
theorem exists_complexPole_comp_fin_laurent {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) (j : ℕ) :
    ∃ b : Fin j → ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ z ≠ 0, complexPole j (τ z) =
        (∑ k : Fin j, b k * complexPole (k.1 + 1) z) + F z) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ C := by
  obtain ⟨a, F, hF, hshape, hbounded⟩ :=
    exists_complexPole_comp_laurent hτ hτ0 hderiv j
  refine ⟨fun k ↦ a (Fin.rev k).1, F, hF, ?_, hbounded⟩
  intro z hz
  rw [hshape z hz, sum_range_descending_complexPole]

/-- Each real pole mode of order `j ≤ N` transforms into an order-`N`
real principal part plus a uniformly bounded remainder on a positive disk. -/
theorem exists_realPole_comp_principalPart {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) {j N : ℕ} (hj : j ≤ N) :
    ∃ d : Fin (2 * N + 1) → ℝ, ∃ R : ℂ → ℝ,
      (∀ z ≠ 0, realPole j (τ z) = principalPart N d z + R z) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
        ∀ z ∈ ball (0 : ℂ) r, |R z| ≤ C := by
  obtain ⟨b, F, hF, hshape, r, hr, C, hbound⟩ :=
    exists_complexPole_comp_fin_laurent hτ hτ0 hderiv j
  let bN : Fin N → ℂ := extendComplexCoefficients hj b
  let d := realCoefficientsOfComplex bN
  let R : ℂ → ℝ := fun z ↦ (F z).re
  refine ⟨d, R, ?_, r, hr, C, ?_⟩
  · intro z hz
    have hs := congrArg Complex.re (hshape z hz)
    rw [Complex.add_re] at hs
    change realPole j (τ z) = principalPart N d z + R z
    rw [principalPart_realCoefficientsOfComplex]
    rw [← re_fin_sum]
    rw [sum_extendComplexCoefficients hj b z]
    exact hs
  · intro z hz
    exact (Complex.abs_re_le_norm (F z)).trans (hbound z hz)

/-- Each imaginary pole mode has the analogous bounded-remainder
transformation law. -/
theorem exists_imaginaryPole_comp_principalPart {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) {j N : ℕ} (hj : j ≤ N) :
    ∃ d : Fin (2 * N + 1) → ℝ, ∃ R : ℂ → ℝ,
      (∀ z ≠ 0, imaginaryPole j (τ z) = principalPart N d z + R z) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
        ∀ z ∈ ball (0 : ℂ) r, |R z| ≤ C := by
  obtain ⟨b, F, hF, hshape, r, hr, C, hbound⟩ :=
    exists_complexPole_comp_fin_laurent hτ hτ0 hderiv j
  let bN : Fin N → ℂ := extendComplexCoefficients hj b
  let d := imaginaryCoefficientsOfComplex bN
  let R : ℂ → ℝ := fun z ↦ (F z).im
  refine ⟨d, R, ?_, r, hr, C, ?_⟩
  · intro z hz
    have hs := congrArg Complex.im (hshape z hz)
    rw [Complex.add_im] at hs
    change imaginaryPole j (τ z) = principalPart N d z + R z
    rw [principalPart_imaginaryCoefficientsOfComplex]
    rw [← im_fin_sum]
    rw [sum_extendComplexCoefficients hj b z]
    exact hs
  · intro z hz
    exact (Complex.abs_im_le_norm (F z)).trans (hbound z hz)

/-- Coefficients of the pure logarithmic principal part. -/
def logarithmicCoefficients (N : ℕ) : Fin (2 * N + 1) → ℝ :=
  fun q ↦ if q = 0 then 1 else 0

theorem principalPart_logarithmicCoefficients (N : ℕ) :
    principalPart N (logarithmicCoefficients N) =
      PuncturePrincipalParts.logarithmic := by
  funext z
  simp [principalPart, logarithmicCoefficients]

theorem principalPart_zero (N : ℕ) :
    principalPart N (0 : Fin (2 * N + 1) → ℝ) = 0 := by
  funext z
  simp [principalPart]

theorem principalPart_finset_sum {ι : Type*} (N : ℕ) (s : Finset ι)
    (d : ι → Fin (2 * N + 1) → ℝ) :
    principalPart N (∑ i ∈ s, d i) = ∑ i ∈ s, principalPart N (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [principalPart_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert, ha, not_false_eq_true]
      rw [principalPart_add, ih]

/-- The logarithmic mode changes only by the bounded logarithm of the
nonvanishing analytic factor. -/
theorem exists_logarithmic_comp_principalPart {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) (N : ℕ) :
    ∃ d : Fin (2 * N + 1) → ℝ, ∃ R : ℂ → ℝ,
      (∃ r : ℝ, 0 < r ∧
        (∀ z ∈ ball (0 : ℂ) r, z ≠ 0 →
          PuncturePrincipalParts.logarithmic (τ z) =
            principalPart N d z + R z) ∧
        ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) r, |R z| ≤ C) := by
  let h : ℂ → ℂ := dslope τ 0
  have hh : AnalyticAt ℂ h 0 := analyticAt_dslope_zero hτ
  have hh0 : h 0 ≠ 0 := by
    simpa only [h, dslope_same] using hderiv
  let R : ℂ → ℝ := fun z ↦ -Real.log ‖h z‖
  have hRcont : ContinuousAt R 0 := by
    have hnorm : ContinuousAt (fun z ↦ ‖h z‖) 0 := hh.continuousAt.norm
    have hlog : ContinuousAt (fun z : ℂ ↦ Real.log ‖h z‖) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) (f := fun z : ℂ ↦ ‖h z‖)
        (g := Real.log) (Real.continuousAt_log (norm_ne_zero_iff.mpr hh0)) hnorm
    change ContinuousAt (fun z : ℂ ↦ -Real.log ‖h z‖) 0
    exact hlog.neg
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 ∧ |R z| ≤ |R 0| + 1 :=
    (hh.continuousAt.eventually_ne hh0).and
      (ContinuousAt.eventually_abs_le hRcont)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨logarithmicCoefficients N, R, r, hr, ?_, |R 0| + 1, ?_⟩
  · intro z hz hz0
    have hhne := (hball hz).1
    rw [principalPart_logarithmicCoefficients]
    rw [PuncturePrincipalParts.logarithmic, eq_mul_dslope_zero hτ0,
      norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz0)
        (norm_ne_zero_iff.mpr hhne)]
    change -(Real.log ‖z‖ + Real.log ‖h z‖) =
      -Real.log ‖z‖ + -Real.log ‖h z‖
    ring
  · intro z hz
    exact (hball hz).2

/-- Every real principal part of order `N` transforms into another principal
part of the same order plus a bounded remainder on a sufficiently small
punctured disk.  This is the analytic content required by
`TransportsPrincipalParts`. -/
theorem exists_principalPart_comp_bounded {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ d : Fin (2 * N + 1) → ℝ, ∃ C : ℝ,
      ∀ z ∈ ball (0 : ℂ) r \ {0},
        |principalPart N c (τ z) - principalPart N d z| ≤ C := by
  have hmodes : ∀ k : Fin N,
      ∃ b : Fin (k.1 + 1) → ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
        (∀ z ≠ 0, complexPole (k.1 + 1) (τ z) =
          (∑ q : Fin (k.1 + 1), b q * complexPole (q.1 + 1) z) + F z) ∧
        ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
          ∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ C := by
    intro k
    exact exists_complexPole_comp_fin_laurent hτ hτ0 hderiv (k.1 + 1)
  choose b F hF hshape hFbounded using hmodes
  let bN : (k : Fin N) → Fin N → ℂ := fun k ↦
    extendComplexCoefficients (Nat.succ_le_of_lt k.isLt) (b k)
  let dR : Fin N → Fin (2 * N + 1) → ℝ := fun k ↦
    realCoefficientsOfComplex (bN k)
  let dI : Fin N → Fin (2 * N + 1) → ℝ := fun k ↦
    imaginaryCoefficientsOfComplex (bN k)
  let modeD : Fin N → Fin (2 * N + 1) → ℝ := fun k ↦
    c (realIndex k) • dR k + c (imaginaryIndex k) • dI k
  let d : Fin (2 * N + 1) → ℝ :=
    c 0 • logarithmicCoefficients N + ∑ k : Fin N, modeD k
  let h : ℂ → ℂ := dslope τ 0
  have hh : AnalyticAt ℂ h 0 := analyticAt_dslope_zero hτ
  have hh0 : h 0 ≠ 0 := by simpa only [h, dslope_same] using hderiv
  let Rlog : ℂ → ℝ := fun z ↦ -Real.log ‖h z‖
  have hRlog : ContinuousAt Rlog 0 := by
    have hnorm : ContinuousAt (fun z ↦ ‖h z‖) 0 := hh.continuousAt.norm
    have hlog : ContinuousAt (fun z : ℂ ↦ Real.log ‖h z‖) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) (f := fun z : ℂ ↦ ‖h z‖)
        (g := Real.log) (Real.continuousAt_log (norm_ne_zero_iff.mpr hh0)) hnorm
    change ContinuousAt (fun z : ℂ ↦ -Real.log ‖h z‖) 0
    exact hlog.neg
  let gamma : Fin N → ℂ := fun k ↦
    (c (realIndex k) : ℂ) - Complex.I * (c (imaginaryIndex k) : ℂ)
  let G : ℂ → ℂ := fun z ↦ ∑ k : Fin N, gamma k * F k z
  have hG : AnalyticAt ℂ G 0 := by
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
      analyticAt_const.mul (hF k)
  let R : ℂ → ℝ := fun z ↦ c 0 * Rlog z + (G z).re
  have hR : ContinuousAt R 0 := by
    have hGre : ContinuousAt (fun z ↦ (G z).re) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) (f := G) (g := fun w : ℂ ↦ w.re)
        Complex.continuous_re.continuousAt hG.continuousAt
    exact (hRlog.const_mul (c 0)).add hGre
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 ∧ |R z| ≤ |R 0| + 1 :=
    (hh.continuousAt.eventually_ne hh0).and
      (ContinuousAt.eventually_abs_le hR)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨r, hr, d, |R 0| + 1, ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hhne : h z ≠ 0 := (hball hz.1).1
  have hlog : PuncturePrincipalParts.logarithmic (τ z) =
      PuncturePrincipalParts.logarithmic z + Rlog z := by
    rw [PuncturePrincipalParts.logarithmic, eq_mul_dslope_zero hτ0,
      norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz0)
        (norm_ne_zero_iff.mpr hhne)]
    change -(Real.log ‖z‖ + Real.log ‖h z‖) =
      -Real.log ‖z‖ + -Real.log ‖h z‖
    ring
  have hreal (k : Fin N) : realPole (k.1 + 1) (τ z) =
      principalPart N (dR k) z + (F k z).re := by
    have hs := congrArg Complex.re (hshape k z hz0)
    rw [Complex.add_re] at hs
    rw [principalPart_realCoefficientsOfComplex]
    change _ = (∑ q : Fin N, (bN k q * complexPole (q.1 + 1) z).re) + _
    rw [← re_fin_sum, sum_extendComplexCoefficients
      (Nat.succ_le_of_lt k.isLt) (b k) z]
    exact hs
  have himag (k : Fin N) : imaginaryPole (k.1 + 1) (τ z) =
      principalPart N (dI k) z + (F k z).im := by
    have hs := congrArg Complex.im (hshape k z hz0)
    rw [Complex.add_im] at hs
    rw [principalPart_imaginaryCoefficientsOfComplex]
    change _ = (∑ q : Fin N, (bN k q * complexPole (q.1 + 1) z).im) + _
    rw [← im_fin_sum, sum_extendComplexCoefficients
      (Nat.succ_le_of_lt k.isLt) (b k) z]
    exact hs
  have hdshape : principalPart N d z =
      c 0 * PuncturePrincipalParts.logarithmic z +
        ∑ k : Fin N,
          (c (realIndex k) * principalPart N (dR k) z +
            c (imaginaryIndex k) * principalPart N (dI k) z) := by
    dsimp [d]
    rw [principalPart_add, principalPart_smul,
      principalPart_logarithmicCoefficients, principalPart_finset_sum]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro k _
    dsimp [modeD]
    rw [principalPart_add, principalPart_smul, principalPart_smul]
    rfl
  have hGshape : (G z).re =
      ∑ k : Fin N,
        (c (realIndex k) * (F k z).re +
          c (imaginaryIndex k) * (F k z).im) := by
    rw [re_fin_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [gamma, Complex.mul_re]
  have hsumsplit :
      (∑ k : Fin N,
        (c (realIndex k) * (principalPart N (dR k) z + (F k z).re) +
          c (imaginaryIndex k) * (principalPart N (dI k) z + (F k z).im))) =
        (∑ k : Fin N,
          (c (realIndex k) * principalPart N (dR k) z +
            c (imaginaryIndex k) * principalPart N (dI k) z)) +
        ∑ k : Fin N,
          (c (realIndex k) * (F k z).re +
            c (imaginaryIndex k) * (F k z).im) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hdiff : principalPart N c (τ z) - principalPart N d z = R z := by
    rw [show principalPart N c (τ z) =
        c 0 * PuncturePrincipalParts.logarithmic (τ z) +
          ∑ k : Fin N,
            (c (realIndex k) * realPole (k.1 + 1) (τ z) +
              c (imaginaryIndex k) * imaginaryPole (k.1 + 1) (τ z)) by rfl]
    rw [hdshape, hlog]
    simp_rw [hreal, himag]
    rw [hsumsplit, ← hGshape]
    change _ = c 0 * Rlog z + (G z).re
    ring
  rw [hdiff]
  exact (hball hz.1).2

/-- Standard coordinate vector in the real coefficient block. -/
def coefficientBasis {m : ℕ} (q : Fin m) : Fin m → ℝ :=
  fun p ↦ if p = q then 1 else 0

theorem coefficient_eq_sum_basis {m : ℕ} (c : Fin m → ℝ) :
    c = ∑ q : Fin m, c q • coefficientBasis q := by
  classical
  funext p
  simp [coefficientBasis]

theorem principalPart_eq_sum_basis (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) (z : ℂ) :
    principalPart N c z =
      ∑ q : Fin (2 * N + 1), c q * principalPart N (coefficientBasis q) z := by
  calc
    principalPart N c z =
        principalPart N (∑ q : Fin (2 * N + 1), c q • coefficientBasis q) z := by
          rw [← coefficient_eq_sum_basis c]
    _ = (∑ q : Fin (2 * N + 1),
        principalPart N (c q • coefficientBasis q)) z := by
          rw [principalPart_finset_sum]
    _ = ∑ q : Fin (2 * N + 1), c q * principalPart N (coefficientBasis q) z := by
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro q _
      rw [principalPart_smul]
      rfl

/-- A single positive radius works simultaneously for every coefficient
vector of a fixed finite order. -/
theorem exists_uniform_principalPart_comp_bounded {τ : ℂ → ℂ}
    (hτ : AnalyticAt ℂ τ 0) (hτ0 : τ 0 = 0)
    (hderiv : deriv τ 0 ≠ 0) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ c : Fin (2 * N + 1) → ℝ,
        ∃ d : Fin (2 * N + 1) → ℝ, ∃ C : ℝ,
          ∀ z ∈ ball (0 : ℂ) r \ {0},
            |principalPart N c (τ z) - principalPart N d z| ≤ C := by
  have hbasis : ∀ q : Fin (2 * N + 1),
      ∃ r : ℝ, 0 < r ∧ ∃ d : Fin (2 * N + 1) → ℝ, ∃ C : ℝ,
        ∀ z ∈ ball (0 : ℂ) r \ {0},
          |principalPart N (coefficientBasis q) (τ z) -
            principalPart N d z| ≤ C := by
    intro q
    exact exists_principalPart_comp_bounded hτ hτ0 hderiv N (coefficientBasis q)
  choose rq hrq dq Cq hq using hbasis
  let r : ℝ := Finset.univ.fold min 1 rq
  have hr : 0 < r := by
    dsimp [r]
    rw [Finset.lt_fold_min]
    exact ⟨zero_lt_one, fun q _ ↦ hrq q⟩
  have hr_le (q : Fin (2 * N + 1)) : r ≤ rq q := by
    dsimp [r]
    rw [Finset.fold_min_le]
    exact Or.inr ⟨q, Finset.mem_univ q, le_rfl⟩
  refine ⟨r, hr, ?_⟩
  intro c
  let d : Fin (2 * N + 1) → ℝ :=
    ∑ q : Fin (2 * N + 1), c q • dq q
  let C : ℝ := ∑ q : Fin (2 * N + 1), |c q| * |Cq q|
  refine ⟨d, C, ?_⟩
  intro z hz
  have hqz (q : Fin (2 * N + 1)) :
      |principalPart N (coefficientBasis q) (τ z) -
        principalPart N (dq q) z| ≤ |Cq q| := by
    exact (hq q z ⟨ball_subset_ball (hr_le q) hz.1, hz.2⟩).trans
      (le_abs_self (Cq q))
  have hd : principalPart N d z =
      ∑ q : Fin (2 * N + 1), c q * principalPart N (dq q) z := by
    dsimp [d]
    rw [principalPart_finset_sum]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [principalPart_smul]
    rfl
  rw [principalPart_eq_sum_basis, hd]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ q : Fin (2 * N + 1),
        (c q * principalPart N (coefficientBasis q) (τ z) -
          c q * principalPart N (dq q) z)| ≤
        ∑ q : Fin (2 * N + 1),
          |c q * principalPart N (coefficientBasis q) (τ z) -
            c q * principalPart N (dq q) z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin (2 * N + 1),
        |c q| * |principalPart N (coefficientBasis q) (τ z) -
          principalPart N (dq q) z| := by
          apply Finset.sum_congr rfl
          intro q _
          rw [← mul_sub, abs_mul]
    _ ≤ ∑ q : Fin (2 * N + 1), |c q| * |Cq q| := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left (hqz q) (abs_nonneg _)
    _ = C := rfl

/-- Holomorphic coordinate germs with nonzero derivative supply the full
one-way principal-part transport certificate, simultaneously for a finite
family of ends with varying orders. -/
theorem exists_radii_transportsPrincipalParts
    {J : Type*} [Fintype J] (order : J → ℕ) (S : J → ℝ)
    (hS : ∀ l, 0 < S l) (change : J → ℂ → ℂ)
    (hanalytic : ∀ l, AnalyticAt ℂ (change l) 0)
    (hzero : ∀ l, change l 0 = 0)
    (hderiv : ∀ l, deriv (change l) 0 ≠ 0) :
    ∃ R : J → ℝ, (∀ l, 0 < R l) ∧
      TransportsPrincipalParts order R S change := by
  have hlocal : ∀ l : J,
      ∃ r : ℝ, 0 < r ∧
        MapsTo (change l) (ball (0 : ℂ) r \ {0})
          (ball (0 : ℂ) (S l) \ {0}) ∧
        ∀ c : Fin (2 * order l + 1) → ℝ,
          ∃ d : Fin (2 * order l + 1) → ℝ, ∃ C : ℝ,
            ∀ z ∈ ball (0 : ℂ) r \ {0},
              |principalPart (order l) c (change l z) -
                principalPart (order l) d z| ≤ C := by
    intro l
    obtain ⟨rp, hrp, hpoles⟩ :=
      exists_uniform_principalPart_comp_bounded
        (hanalytic l) (hzero l) (hderiv l) (order l)
    let h : ℂ → ℂ := dslope (change l) 0
    have hh : AnalyticAt ℂ h 0 := analyticAt_dslope_zero (hanalytic l)
    have hh0 : h 0 ≠ 0 := by
      simpa only [h, dslope_same] using hderiv l
    have htgt : ∀ᶠ z in 𝓝 (0 : ℂ), change l z ∈ ball 0 (S l) := by
      have := (hanalytic l).continuousAt.preimage_mem_nhds
        (ball_mem_nhds (change l 0) (hS l))
      change change l ⁻¹' ball 0 (S l) ∈ 𝓝 (0 : ℂ)
      simpa only [hzero l] using this
    have hfactor : ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
      hh.continuousAt.eventually_ne hh0
    obtain ⟨rm, hrm, hm⟩ := Metric.mem_nhds_iff.mp (htgt.and hfactor)
    let r := min rp rm
    have hr : 0 < r := lt_min hrp hrm
    refine ⟨r, hr, ?_, ?_⟩
    · intro z hz
      have hzm : z ∈ ball (0 : ℂ) rm :=
        ball_subset_ball (min_le_right _ _) hz.1
      refine ⟨(hm hzm).1, ?_⟩
      rw [eq_mul_dslope_zero (hzero l)]
      exact mul_ne_zero hz.2 (hm hzm).2
    · intro c
      obtain ⟨d, C, hd⟩ := hpoles c
      exact ⟨d, C, fun z hz ↦
        hd z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩⟩
  choose R hR hmaps hparts using hlocal
  exact ⟨R, hR, ⟨hmaps, hparts⟩⟩

/-- Change the sign of every imaginary pole coefficient while leaving the
logarithmic and real pole coefficients unchanged. -/
def conjugateCoefficients (N : ℕ) (c : Fin (2 * N + 1) → ℝ) :
    Fin (2 * N + 1) → ℝ := fun q ↦
  c q - 2 * ∑ k : Fin N, if q = imaginaryIndex k then c q else 0

@[simp] theorem conjugateCoefficients_zero (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) :
    conjugateCoefficients N c 0 = c 0 := by
  simp [conjugateCoefficients]

@[simp] theorem conjugateCoefficients_realIndex {N : ℕ}
    (c : Fin (2 * N + 1) → ℝ) (k : Fin N) :
    conjugateCoefficients N c (realIndex k) = c (realIndex k) := by
  simp [conjugateCoefficients]

@[simp] theorem conjugateCoefficients_imaginaryIndex {N : ℕ}
    (c : Fin (2 * N + 1) → ℝ) (k : Fin N) :
    conjugateCoefficients N c (imaginaryIndex k) = -c (imaginaryIndex k) := by
  simp [conjugateCoefficients]
  ring

@[simp] theorem conjugateCoefficients_involutive (N : ℕ)
    (c : Fin (2 * N + 1) → ℝ) :
    conjugateCoefficients N (conjugateCoefficients N c) = c := by
  funext q
  by_cases hi : ∃ k : Fin N, q = imaginaryIndex k
  · obtain ⟨k, rfl⟩ := hi
    simp
  · have hne : ∀ k : Fin N, q ≠ imaginaryIndex k := by
      intro k h
      exact hi ⟨k, h⟩
    simp [conjugateCoefficients, hne]

/-- Complex conjugation preserves real pole modes and reverses imaginary
pole modes. -/
theorem principalPart_conj (N : ℕ) (c : Fin (2 * N + 1) → ℝ) (z : ℂ) :
    principalPart N c (conj z) =
      principalPart N (conjugateCoefficients N c) z := by
  simp only [principalPart, conjugateCoefficients_zero,
    conjugateCoefficients_realIndex, conjugateCoefficients_imaginaryIndex]
  rw [show PuncturePrincipalParts.logarithmic (conj z) =
      PuncturePrincipalParts.logarithmic z by
        simp [PuncturePrincipalParts.logarithmic]]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro k _
  have hpole : complexPole (k.1 + 1) (conj z) =
      conj (complexPole (k.1 + 1) z) := by
    simp [complexPole, map_inv₀]
  rw [show realPole (k.1 + 1) (conj z) = realPole (k.1 + 1) z by
      simp [realPole, hpole],
    show imaginaryPole (k.1 + 1) (conj z) = -imaginaryPole (k.1 + 1) z by
      simp [imaginaryPole, hpole]]
  ring

/-- Antiholomorphic coordinate germs reduce to the holomorphic certificate
by conjugating the source. -/
theorem exists_radii_antiholomorphic_transportsPrincipalParts
    {J : Type*} [Fintype J] (order : J → ℕ) (S : J → ℝ)
    (hS : ∀ l, 0 < S l) (change : J → ℂ → ℂ)
    (hanalytic : ∀ l, AnalyticAt ℂ (fun z ↦ change l (conj z)) 0)
    (hzero : ∀ l, change l 0 = 0)
    (hderiv : ∀ l, deriv (fun z ↦ change l (conj z)) 0 ≠ 0) :
    ∃ R : J → ℝ, (∀ l, 0 < R l) ∧
      TransportsPrincipalParts order R S change := by
  let reflected : J → ℂ → ℂ := fun l z ↦ change l (conj z)
  have hreflectedZero (l : J) : reflected l 0 = 0 := by
    simp [reflected, hzero l]
  obtain ⟨R, hR, hreflected⟩ := exists_radii_transportsPrincipalParts
    order S hS reflected hanalytic hreflectedZero hderiv
  refine ⟨R, hR, ?_, ?_⟩
  · intro l z hz
    have hconj : conj z ∈ ball (0 : ℂ) (R l) \ {0} := by
      simpa using hz
    have hm := hreflected.1 l hconj
    simpa [reflected] using hm
  · intro l c
    obtain ⟨d, C, hd⟩ := hreflected.2 l c
    refine ⟨conjugateCoefficients (order l) d, C, ?_⟩
    intro z hz
    have hconj : conj z ∈ ball (0 : ℂ) (R l) \ {0} := by
      simpa using hz
    have hb := hd (conj z) hconj
    rw [principalPart_conj] at hb
    simpa [reflected] using hb

end SteklovLean.ConformalCoordinateLaurent

section AxiomCheck

open SteklovLean.ConformalCoordinateLaurent

/-- info: 'SteklovLean.ConformalCoordinateLaurent.exists_inv_pow_factor_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_inv_pow_factor_taylor

/-- info: 'SteklovLean.ConformalCoordinateLaurent.exists_uniform_principalPart_comp_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniform_principalPart_comp_bounded

/-- info: 'SteklovLean.ConformalCoordinateLaurent.exists_radii_transportsPrincipalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_radii_transportsPrincipalParts

/-- info: 'SteklovLean.ConformalCoordinateLaurent.exists_radii_antiholomorphic_transportsPrincipalParts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_radii_antiholomorphic_transportsPrincipalParts

end AxiomCheck
