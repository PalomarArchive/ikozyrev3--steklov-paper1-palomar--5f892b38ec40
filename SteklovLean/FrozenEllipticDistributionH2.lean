module

public import SteklovLean.FrozenEllipticH2Multiplier
public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.RealLaplacianH2
public import SteklovLean.GlobalH2SpatialReading
public import SteklovLean.DetOneQuadratic

@[expose] public section

/-! # Distributional input for a frozen elliptic H2 estimate -/

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped Real SchwartzMap LineDeriv ContDiff

namespace SteklovLean.FrozenEllipticDistributionH2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped BigOperators

/-- The real quadratic symbol of a frozen matrix in an orthonormal frame. -/
def quadraticSymbol (o : OrthonormalBasis (Fin 2) ℝ E)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E) : ℝ :=
  ∑ ij : Fin 2 × Fin 2,
    A ij.1 ij.2 * inner ℝ ξ (o ij.1) * inner ℝ ξ (o ij.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_quadraticSymbol (o : OrthonormalBasis (Fin 2) ℝ E)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (quadraticSymbol o A) := by
  unfold quadraticSymbol
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasTemperateGrowth_quadraticSymbol (o : OrthonormalBasis (Fin 2) ℝ E)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun ξ : E ↦ (quadraticSymbol o A ξ : ℂ)).HasTemperateGrowth := by
  unfold quadraticSymbol
  fun_prop

private theorem hasTemperateGrowth_rpow_comp_of_one_le
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : D → ℝ) (hf : f.HasTemperateGrowth) (hfone : ∀ x, 1 ≤ f x) (r : ℝ) :
    (fun x ↦ (f x) ^ r).HasTemperateGrowth := by
  let t : Set ℝ := {y | 1 / 2 < y}
  have ht : Set.range f ⊆ t := by
    rintro _ ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hfone x)
  have hdiff : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦
      (lt_trans (by norm_num) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  apply Function.HasTemperateGrowth.comp' ht hunique hdiff _ hf
  intro N
  obtain ⟨k, hk⟩ := exists_nat_ge
    (max r ((N - r) * Real.log 2 / Real.log (3 / 2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N - r) ≤ Real.log (3 / 2) * k := by
    have h := le_sup_right.trans hk
    field_simp at h
    grind
  refine ⟨k, ∑ k ∈ Finset.range (N + 1),
    ‖Polynomial.eval r (descPochhammer ℝ k)‖, by positivity, ?_⟩
  intro n hn x hx
  have hcont : ContDiffAt ℝ n (fun x : ℝ ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const <| Or.inl (lt_trans (by norm_num) hx).ne'
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique hcont hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · have hmem : n ∈ Finset.range (N + 1) := by grind
    exact Finset.single_le_sum
      (s := Finset.range (N + 1))
      (f := fun m : ℕ ↦ ‖Polynomial.eval r (descPochhammer ℝ m)‖)
      (fun m hm ↦ norm_nonneg _) hmem
  have hx' : 1 / 2 < x := by simpa [t] using hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  by_cases! h : 0 ≤ r - n
  · have hrk : r - n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) hrk)
  · have hnr : 0 < n - r := by grind
    calc
      _ = x ^ (-(n - r)) := by rw [neg_sub]; congr; simpa using hx''.le
      _ ≤ (2 : ℝ) ^ (n - r) := by
        simp only [one_div, Set.mem_ofPred_eq, t] at hx
        rw [Real.rpow_neg_eq_inv_rpow]
        gcongr
        exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
      _ = Real.exp (Real.log 2 * (n - r)) := by
        rw [Real.rpow_def_of_pos]
        norm_num
      _ ≤ Real.exp (Real.log (3 / 2) * k) := by
        gcongr 1
        apply le_trans _ hk₂
        gcongr
      _ ≤ (3 / 2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos]
        norm_num
      _ ≤ (1 + |x|) ^ k := by
        gcongr
        grind

/-- The reciprocal Bessel symbol attached to any nonnegative quadratic
symbol is an admissible tempered multiplier. -/
theorem inverseBesselSymbol_hasTemperateGrowth
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hq0 : ∀ ξ, 0 ≤ quadraticSymbol o A ξ) :
    (fun ξ : E ↦ (1 + quadraticSymbol o A ξ : ℂ)⁻¹).HasTemperateGrowth := by
  rw [show instInnerProductSpaceRealComplex.toNormedSpace =
    (NormedSpace.complexToReal : NormedSpace ℝ ℂ) from rfl]
  let q : E → ℝ := quadraticSymbol o A
  have hqreal : q.HasTemperateGrowth := by
    have h := Complex.reCLM.hasTemperateGrowth.comp
      (hasTemperateGrowth_quadraticSymbol o A)
    convert h using 1
    funext ξ
    simp [q]
  have hbase : (fun ξ ↦ 1 + q ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℝ)).add hqreal
  have hreal : (fun ξ ↦ (1 + q ξ) ^ (-1 : ℝ)).HasTemperateGrowth :=
    hasTemperateGrowth_rpow_comp_of_one_le (fun ξ ↦ 1 + q ξ) hbase
      (fun ξ ↦ by nlinarith [hq0 ξ]) (-1)
  have hcomplex := Complex.hasTemperateGrowth_ofReal.comp hreal
  convert hcomplex using 1
  funext ξ
  simp only [Function.comp_apply, Real.rpow_neg_one, q]
  rw [Complex.ofReal_inv]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Coordinate form used by the determinant-one algebraic estimate. -/
theorem quadraticSymbol_eq_iterated_sum (o : OrthonormalBasis (Fin 2) ℝ E)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E) :
    quadraticSymbol o A ξ =
      ∑ i, ∑ j, inner ℝ ξ (o i) * A i j * inner ℝ ξ (o j) := by
  rw [quadraticSymbol, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A symmetric determinant-one frozen matrix controls the ambient squared norm by its trace. -/
theorem norm_sq_le_trace_mul_quadraticSymbol
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1) (ξ : E) :
    ‖ξ‖ ^ 2 ≤ (A 0 0 + A 1 1) * quadraticSymbol o A ξ := by
  have hl := DetOneQuadratic.lower A hs hd (fun i ↦ inner ℝ ξ (o i))
  rw [← quadraticSymbol_eq_iterated_sum o A ξ] at hl
  have hp := o.sum_sq_inner_left ξ
  rw [Fin.sum_univ_two] at hp
  rw [← hp]
  exact hl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Positivity of the determinant-one quadratic symbol follows once the trace is positive. -/
theorem quadraticSymbol_nonneg_of_det_one
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : A 1 0 = A 0 1) (hd : A.det = 1)
    (htrace : 1 ≤ A 0 0 + A 1 1) (ξ : E) :
    0 ≤ quadraticSymbol o A ξ := by
  have hl := norm_sq_le_trace_mul_quadraticSymbol o A hs hd ξ
  by_contra hneg
  have ht : 0 < A 0 0 + A 1 1 := lt_of_lt_of_le zero_lt_one htrace
  have : (A 0 0 + A 1 1) * quadraticSymbol o A ξ < 0 :=
    mul_neg_of_pos_of_neg ht (lt_of_not_ge hneg)
  nlinarith [sq_nonneg ‖ξ‖]

/-- The frozen matrix contraction of four complex L2 second-derivative slots. -/
def frozenReading (A : Matrix (Fin 2) (Fin 2) ℝ)
    (second : Fin 2 → Fin 2 → Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) :=
  ∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) • second ij.1 ij.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplication by the quadratic symbol is the finite sum of its four directional
multiplier components. -/
theorem smulLeftCLM_quadraticSymbol
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (T : 𝓢'(E, ℂ)) :
    smulLeftCLM ℂ (fun ξ : E ↦ (quadraticSymbol o A ξ : ℂ)) T =
      ∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) •
        smulLeftCLM ℂ
          (fun ξ : E ↦ (inner ℝ ξ (o ij.1) : ℂ) *
            (inner ℝ ξ (o ij.2) : ℂ)) T := by
  rw [show (fun ξ : E ↦ (quadraticSymbol o A ξ : ℂ)) =
      fun ξ : E ↦ ∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) •
        ((inner ℝ ξ (o ij.1) : ℂ) * (inner ℝ ξ (o ij.2) : ℂ)) by
    funext ξ
    simp only [quadraticSymbol, Complex.ofReal_sum, Complex.ofReal_mul,
      smul_eq_mul, mul_assoc]]
  rw [smulLeftCLM_sum (fun ij _ ↦ by fun_prop)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro ij _
  exact congrArg (fun L : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) ↦ L T)
    (smulLeftCLM_smul (F := ℂ) (by fun_prop) (A ij.1 ij.2 : ℂ))

/-- Fourier symbol of a genuine iterated distributional directional derivative. -/
theorem fourier_secondLineDeriv_eq
    (f g : 𝓢'(E, ℂ)) (m n : E)
    (h : ∂_{n} (∂_{m} f) = g) :
    𝓕 g = (-((2 * Real.pi) ^ 2 : ℂ)) •
      smulLeftCLM ℂ
        (fun ξ : E ↦ (inner ℝ ξ m : ℂ) * (inner ℝ ξ n : ℂ)) (𝓕 f) := by
  rw [← h, fourier_lineDerivOp_eq, fourier_lineDerivOp_eq]
  rw [map_smul, smul_smul]
  rw [smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
  change ((2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I)) •
      smulLeftCLM ℂ
        ((fun ξ : E ↦ (inner ℝ ξ m : ℂ)) *
          fun ξ : E ↦ (inner ℝ ξ n : ℂ)) (𝓕 f) = _
  have hc : (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I) =
      (-((2 * Real.pi) ^ 2 : ℂ)) := by
    calc
      _ = ((2 * Real.pi : ℂ) ^ 2) * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hc]
  congr 2

/-- Contracting four genuine second derivatives with a constant matrix has the expected
quadratic Fourier symbol. -/
theorem fourier_frozenReading_eq
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (f : Lp ℂ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → Lp ℂ 2 (volume : Measure E))
    (hsecond : ∀ i j, ∂_{o j} (∂_{o i} (f : 𝓢'(E, ℂ))) =
      (second i j : 𝓢'(E, ℂ))) :
    𝓕 (frozenReading A second : 𝓢'(E, ℂ)) =
      (-((2 * Real.pi) ^ 2 : ℂ)) •
        smulLeftCLM ℂ (fun ξ : E ↦ (quadraticSymbol o A ξ : ℂ))
          (𝓕 (f : 𝓢'(E, ℂ))) := by
  have hcoe : (frozenReading A second : 𝓢'(E, ℂ)) =
      ∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) •
        (second ij.1 ij.2 : 𝓢'(E, ℂ)) := by
    change (Lp.toTemperedDistributionCLM ℂ volume 2)
      (∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) • second ij.1 ij.2) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro ij _
    rw [map_smul]
    rfl
  rw [hcoe]
  change (FourierTransform.fourierEquiv ℂ (𝓢'(E, ℂ)))
      (∑ ij : Fin 2 × Fin 2, (A ij.1 ij.2 : ℂ) •
        (second ij.1 ij.2 : 𝓢'(E, ℂ))) = _
  rw [map_sum]
  conv_lhs =>
    enter [2, ij]
    rw [map_smul]
    rw [show (FourierTransform.fourierEquiv ℂ (𝓢'(E, ℂ)))
        (second ij.1 ij.2 : 𝓢'(E, ℂ)) =
        (-((2 * Real.pi) ^ 2 : ℂ)) •
          smulLeftCLM ℂ
            (fun ξ : E ↦ (inner ℝ ξ (o ij.1) : ℂ) *
              (inner ℝ ξ (o ij.2) : ℂ)) (𝓕 (f : 𝓢'(E, ℂ))) by
      have hij := fourier_secondLineDeriv_eq (f : 𝓢'(E, ℂ))
        (second ij.1 ij.2 : 𝓢'(E, ℂ)) (o ij.1) (o ij.2)
        (hsecond ij.1 ij.2)
      change (FourierTransform.fourierEquiv ℂ (𝓢'(E, ℂ)))
        (second ij.1 ij.2 : 𝓢'(E, ℂ)) = _ at hij
      exact hij]
  rw [smulLeftCLM_quadraticSymbol]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Complexification carries one compactly supported real weak directional derivative to the
corresponding tempered-distribution derivative. -/
theorem weak_line_distribution {K : Set E} (hK : IsCompact K)
    (f g : Lp ℝ 2 (volume : Measure E)) (m : E)
    (hz : ∀ᵐ y ∂volume, y ∉ K → f y = 0 ∧ g y = 0)
    (hw : WeakDeriv.HasWeakLineDerivAt volume f g m) :
    ∂_{m} (RealLaplacianH2.complexifyL2 f : 𝓢'(E, ℂ)) =
      (RealLaplacianH2.complexifyL2 g : 𝓢'(E, ℂ)) := by
  have hcomplex (v : Lp ℝ 2 (volume : Measure E)) :
      (RealLaplacianH2.complexifyL2 v : 𝓢'(E, ℂ)) =
        CompactWeakSchwartz.complexDistribution (Lp.memLp v) := by
    exact congrArg (fun r : Lp ℂ 2 (volume : Measure E) ↦ (r : 𝓢'(E, ℂ)))
      (RealLaplacianH2.complexifyL2_eq_ofReal_toLp v)
  rw [hcomplex]
  rw [CompactWeakSchwartz.lineDeriv_complexDistribution (Lp.memLp f)
    (Lp.memLp g) hK hz hw]
  exact (hcomplex g).symm

/-- A compactly supported genuine real weak two-jet supplies all four complex distributional
second derivatives required by the frozen matrix symbol theorem. -/
theorem weak_second_distribution
    (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E))
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      value y = 0 ∧ (∀ i, first i y = 0) ∧ ∀ i j, second i j y = 0)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt volume
      value (first i) (second i j) (o i) (o j)) (i j : Fin 2) :
    ∂_{o j} (∂_{o i} (RealLaplacianH2.complexifyL2 value : 𝓢'(E, ℂ))) =
      (RealLaplacianH2.complexifyL2 (second i j) : 𝓢'(E, ℂ)) := by
  rw [weak_line_distribution hK value (first i) (o i)
    (hz.mono fun y hy hyK ↦ ⟨(hy hyK).1, (hy hyK).2.1 i⟩) (hw i j).1]
  exact weak_line_distribution hK (first i) (second i j) (o j)
    (hz.mono fun y hy hyK ↦ ⟨(hy hyK).2.1 i, (hy hyK).2.2 i j⟩) (hw i j).2

/-- A real compact weak two-jet contracted with a frozen matrix has the exact quadratic
Fourier symbol after complexification. -/
theorem fourier_frozenReading_complexified_weakJet
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {K : Set E} (hK : IsCompact K)
    (value : Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E))
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      value y = 0 ∧ (∀ i, first i y = 0) ∧ ∀ i j, second i j y = 0)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt volume
      value (first i) (second i j) (o i) (o j)) :
    𝓕 (frozenReading A (fun i j ↦ RealLaplacianH2.complexifyL2 (second i j)) :
        𝓢'(E, ℂ)) =
      (-((2 * Real.pi) ^ 2 : ℂ)) •
        smulLeftCLM ℂ (fun ξ : E ↦ (quadraticSymbol o A ξ : ℂ))
          (𝓕 (RealLaplacianH2.complexifyL2 value : 𝓢'(E, ℂ))) := by
  exact fourier_frozenReading_eq o A (RealLaplacianH2.complexifyL2 value)
    (fun i j ↦ RealLaplacianH2.complexifyL2 (second i j))
    (fun i j ↦ weak_second_distribution o hK value first second hz hw i j)

/-- The Fourier symbol identity for a frozen second-order operator turns the explicit
`f-(2π)⁻²L₀f` multiplier construction into the original physical L2 class. -/
theorem toSpatialL2_inverseClass_of_frozen_fourier
    (q : E → ℝ) (hqcont : Continuous q) (hq0 : ∀ ξ, 0 ≤ q ξ)
    (C : ℝ) (hC : 1 ≤ C) (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C * q ξ)
    (f frozen : Lp ℂ 2 (volume : Measure E))
    (ha : (fun ξ : E ↦ (1 + q ξ : ℂ)).HasTemperateGrowth)
    (hainv : (fun ξ : E ↦ (1 + q ξ : ℂ)⁻¹).HasTemperateGrowth)
    (hqgrowth : (fun ξ : E ↦ (q ξ : ℂ)).HasTemperateGrowth)
    (hFrozen : 𝓕 (frozen : 𝓢'(E, ℂ)) =
      (-((2 * Real.pi) ^ 2 : ℂ)) •
        smulLeftCLM ℂ (fun ξ : E ↦ (q ξ : ℂ)) (𝓕 (f : 𝓢'(E, ℂ)))) :
    GlobalH2FrequencyMeasure.toSpatialL2 E
      (FrozenEllipticH2Multiplier.inverseClass q hqcont hq0 C hC hell
        (𝓕 (f - ExplicitLaplacianH2.laplacianCoefficient • frozen))) = f := by
  apply FrozenEllipticH2Multiplier.toSpatialL2_inverseClass_eq_of_distribution
    q hqcont hq0 C hC hell _ f ha hainv
  rw [← Lp.fourier_toTemperedDistribution_eq]
  change smulLeftCLM ℂ (fun ξ : E ↦ (1 + q ξ : ℂ)) (𝓕 (f : 𝓢'(E, ℂ))) =
    𝓕 ((f - ExplicitLaplacianH2.laplacianCoefficient • frozen :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))
  rw [show ((f - ExplicitLaplacianH2.laplacianCoefficient • frozen :
      Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (f : 𝓢'(E, ℂ)) - ExplicitLaplacianH2.laplacianCoefficient •
        (frozen : 𝓢'(E, ℂ)) by
      change (Lp.toTemperedDistributionCLM ℂ volume 2)
        (f - ExplicitLaplacianH2.laplacianCoefficient • frozen) = _
      rw [map_sub, map_smul]
      rfl]
  rw [show 𝓕 ((f : 𝓢'(E, ℂ)) - ExplicitLaplacianH2.laplacianCoefficient •
        (frozen : 𝓢'(E, ℂ))) =
      𝓕 (f : 𝓢'(E, ℂ)) - ExplicitLaplacianH2.laplacianCoefficient •
        𝓕 (frozen : 𝓢'(E, ℂ)) by
      change (FourierTransform.fourierEquiv ℂ (𝓢'(E, ℂ)))
        ((f : 𝓢'(E, ℂ)) - ExplicitLaplacianH2.laplacianCoefficient •
          (frozen : 𝓢'(E, ℂ))) = _
      rw [map_sub, map_smul]
      rfl]
  rw [hFrozen]
  rw [show (fun ξ : E ↦ (1 + q ξ : ℂ)) =
      (fun _ : E ↦ (1 : ℂ)) + fun ξ : E ↦ (q ξ : ℂ) by funext ξ; simp]
  rw [smulLeftCLM_add (by fun_prop) hqgrowth]
  simp only [add_apply, smulLeftCLM_const, one_smul]
  change 𝓕 (f : 𝓢'(E, ℂ)) +
      smulLeftCLM ℂ (fun ξ : E ↦ (q ξ : ℂ)) (𝓕 (f : 𝓢'(E, ℂ))) =
    𝓕 (f : 𝓢'(E, ℂ)) -
      ExplicitLaplacianH2.laplacianCoefficient •
        (-((2 * Real.pi) ^ 2 : ℂ)) •
          smulLeftCLM ℂ (fun ξ : E ↦ (q ξ : ℂ)) (𝓕 (f : 𝓢'(E, ℂ)))
  rw [smul_smul]
  have hc : ExplicitLaplacianH2.laplacianCoefficient *
      (-((2 * Real.pi) ^ 2 : ℂ)) = -1 := by
    norm_num [ExplicitLaplacianH2.laplacianCoefficient]
  rw [hc, neg_one_smul, sub_neg_eq_add]

/-- Quantitative H2 bound for the same frozen construction. -/
theorem norm_inverseClass_fourier_combination_le
    (q : E → ℝ) (hqcont : Continuous q) (hq0 : ∀ ξ, 0 ≤ q ξ)
    (C : ℝ) (hC : 1 ≤ C) (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C * q ξ)
    (f frozen : Lp ℂ 2 (volume : Measure E)) :
    ‖FrozenEllipticH2Multiplier.inverseClass q hqcont hq0 C hC hell
        (𝓕 (f - ExplicitLaplacianH2.laplacianCoefficient • frozen))‖ ≤
      C * (‖f‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ * ‖frozen‖) := by
  refine (FrozenEllipticH2Multiplier.norm_inverseClass_le
    q hqcont hq0 C hC hell _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hC.trans' zero_le_one)
  rw [show ‖𝓕 (f - ExplicitLaplacianH2.laplacianCoefficient • frozen)‖ =
      ‖f - ExplicitLaplacianH2.laplacianCoefficient • frozen‖ from
    LinearIsometryEquiv.norm_map (Lp.fourierTransformₗᵢ E ℂ) _]
  calc
    _ ≤ ‖f‖ + ‖ExplicitLaplacianH2.laplacianCoefficient • frozen‖ :=
      norm_sub_le _ _
    _ = _ := by rw [norm_smul]

/-- Frozen constant-coefficient elliptic estimate for every component of a compact real weak
two-jet. This is the matrix analogue of the earlier diagonal Laplacian estimate. -/
theorem norm_second_le_frozen_matrix
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {K : Set E} (hK : IsCompact K)
    (value : Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E))
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      value y = 0 ∧ (∀ i, first i y = 0) ∧ ∀ i j, second i j y = 0)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt volume
      value (first i) (second i j) (o i) (o j))
    (hq0 : ∀ ξ, 0 ≤ quadraticSymbol o A ξ)
    (C : ℝ) (hC : 1 ≤ C)
    (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C * quadraticSymbol o A ξ)
    (hainv : (fun ξ : E ↦ (1 + quadraticSymbol o A ξ : ℂ)⁻¹).HasTemperateGrowth)
    (i j : Fin 2) :
    ‖second i j‖ ≤ (2 * Real.pi) ^ 2 * C *
      (‖value‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
        ‖frozenReading A (fun k l ↦ RealLaplacianH2.complexifyL2 (second k l))‖) := by
  let q : E → ℝ := quadraticSymbol o A
  let f : Lp ℂ 2 (volume : Measure E) := RealLaplacianH2.complexifyL2 value
  let frozen : Lp ℂ 2 (volume : Measure E) :=
    frozenReading A (fun k l ↦ RealLaplacianH2.complexifyL2 (second k l))
  let F := FrozenEllipticH2Multiplier.inverseClass q
    (continuous_quadraticSymbol o A) hq0 C hC hell
    (𝓕 (f - ExplicitLaplacianH2.laplacianCoefficient • frozen))
  have hphysical : GlobalH2FrequencyMeasure.toSpatialL2 E F = f := by
    exact toSpatialL2_inverseClass_of_frozen_fourier q
      (continuous_quadraticSymbol o A) hq0 C hC hell
      f frozen (by
        exact (Function.HasTemperateGrowth.const (E := E) (1 : ℂ)).add
          (hasTemperateGrowth_quadraticSymbol o A)) hainv
      (hasTemperateGrowth_quadraticSymbol o A)
        (fourier_frozenReading_complexified_weakJet o A hK value first second hz hw)
  have hfirst : ∂_{o i} (f : 𝓢'(E, ℂ)) =
      (RealLaplacianH2.complexifyL2 (first i) : 𝓢'(E, ℂ)) :=
    weak_line_distribution hK value (first i) (o i)
      (hz.mono fun y hy hyK ↦ ⟨(hy hyK).1, (hy hyK).2.1 i⟩) (hw i j).1
  have hsecond : ∂_{o j}
      (RealLaplacianH2.complexifyL2 (first i) : 𝓢'(E, ℂ)) =
        (RealLaplacianH2.complexifyL2 (second i j) : 𝓢'(E, ℂ)) :=
    weak_line_distribution hK (first i) (second i j) (o j)
      (hz.mono fun y hy hyK ↦ ⟨(hy hyK).2.1 i, (hy hyK).2.2 i j⟩) (hw i j).2
  have hreading : GlobalH2SpatialReading.secondSpatial (o i) (o j)
      (by simp) (by simp) F = RealLaplacianH2.complexifyL2 (second i j) :=
    GlobalH2SpatialReading.secondSpatial_eq_of_distribution F f
      (RealLaplacianH2.complexifyL2 (first i))
      (RealLaplacianH2.complexifyL2 (second i j)) (o i) (o j)
      (by simp) (by simp) hphysical hfirst hsecond
  rw [← RealLaplacianH2.norm_complexifyL2 (second i j), ← hreading]
  calc
    _ ≤ (2 * Real.pi) ^ 2 * ‖F‖ :=
      GlobalH2SpatialReading.norm_secondSpatial_le (o i) (o j) (by simp) (by simp) F
    _ ≤ (2 * Real.pi) ^ 2 *
        (C * (‖f‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ * ‖frozen‖)) :=
      mul_le_mul_of_nonneg_left
        (norm_inverseClass_fourier_combination_le q
          (continuous_quadraticSymbol o A) hq0 C hC hell f frozen)
        (sq_nonneg _)
    _ = _ := by
      rw [RealLaplacianH2.norm_complexifyL2 value]
      ring

/-- The sum of all four Hessian-component norms satisfies the same frozen elliptic estimate,
with the explicit factor four needed for coefficient-error absorption. -/
theorem sum_norm_second_le_frozen_matrix
    (o : OrthonormalBasis (Fin 2) ℝ E) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {K : Set E} (hK : IsCompact K)
    (value : Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E))
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      value y = 0 ∧ (∀ i, first i y = 0) ∧ ∀ i j, second i j y = 0)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAt volume
      value (first i) (second i j) (o i) (o j))
    (hq0 : ∀ ξ, 0 ≤ quadraticSymbol o A ξ)
    (C : ℝ) (hC : 1 ≤ C)
    (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C * quadraticSymbol o A ξ)
    (hainv : (fun ξ : E ↦ (1 + quadraticSymbol o A ξ : ℂ)⁻¹).HasTemperateGrowth) :
    (∑ ij : Fin 2 × Fin 2, ‖second ij.1 ij.2‖) ≤
      4 * ((2 * Real.pi) ^ 2 * C) *
        (‖value‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
          ‖frozenReading A (fun k l ↦ RealLaplacianH2.complexifyL2 (second k l))‖) := by
  have hcomponent (i j : Fin 2) := norm_second_le_frozen_matrix
    o A hK value first second hz hw hq0 C hC hell hainv i j
  have hnonneg : 0 ≤ (2 * Real.pi) ^ 2 * C *
      (‖value‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
        ‖frozenReading A (fun k l ↦ RealLaplacianH2.complexifyL2 (second k l))‖) := by
    positivity
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  nlinarith [hcomponent 0 0, hcomponent 0 1, hcomponent 1 0, hcomponent 1 1]

end SteklovLean.FrozenEllipticDistributionH2

section AxiomCheck

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.continuous_quadraticSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.continuous_quadraticSymbol

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.hasTemperateGrowth_quadraticSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.hasTemperateGrowth_quadraticSymbol

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol_eq_iterated_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol_eq_iterated_sum

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.norm_sq_le_trace_mul_quadraticSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.norm_sq_le_trace_mul_quadraticSymbol

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol_nonneg_of_det_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.quadraticSymbol_nonneg_of_det_one

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.frozenReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.frozenReading

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.smulLeftCLM_quadraticSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.smulLeftCLM_quadraticSymbol

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.fourier_secondLineDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.fourier_secondLineDeriv_eq

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.fourier_frozenReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.fourier_frozenReading_eq

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.weak_line_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.weak_line_distribution

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.weak_second_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.weak_second_distribution

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.fourier_frozenReading_complexified_weakJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.fourier_frozenReading_complexified_weakJet

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.toSpatialL2_inverseClass_of_frozen_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.toSpatialL2_inverseClass_of_frozen_fourier

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.norm_inverseClass_fourier_combination_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.norm_inverseClass_fourier_combination_le

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.norm_second_le_frozen_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.norm_second_le_frozen_matrix

/-- info: 'SteklovLean.FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix

end AxiomCheck
