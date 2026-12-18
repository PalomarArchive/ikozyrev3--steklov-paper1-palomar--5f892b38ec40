module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import SteklovLean.HigherOrderPuncturePrincipalParts

@[expose] public section

/-!
# Canonical regular coefficients of a harmonic puncture remainder

For a real harmonic function `v` near the puncture, the conformal paper uses

`d₀ = v(0)` and `d₂ₖ₋₁ + i d₂ₖ = 2 / (k-1)! * ∂_z^k v(0)`.

Mathlib's complex partial derivative is exactly `2 ∂_z v`.  Hence the
frequency-`k` complex coefficient is the `(k-1)`st complex derivative of
that partial, divided by `(k-1)!`.  This file turns that formula into a
canonical coefficient vector with exactly the paper's indexing.
-/

noncomputable section

open Complex InnerProductSpace Metric Set

namespace SteklovLean.ConformalRegularCoefficientExtraction

open HigherOrderPuncturePrincipalParts

/-- The complex partial used by Mathlib's harmonic analyticity theorem.  For
a real-valued function this is `2 ∂_z v`. -/
def complexPartial (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ v z 1 : ℂ) - I * (fderiv ℝ v z I : ℂ)

/-- Harmonicity makes the complex partial analytic at the same point. -/
theorem analyticAt_complexPartial {v : ℂ → ℝ} {z : ℂ}
    (hv : HarmonicAt v z) :
    @AnalyticAt ℂ ℂ ℂ _ _ RCLike.innerProductSpace.toNormedSpace _
      RCLike.innerProductSpace.toNormedSpace (complexPartial v) z := by
  unfold complexPartial
  exact HarmonicAt.analyticAt_complex_partial hv

/-- The complex regular coefficient at zero-based frequency `j`.  Its real
and imaginary parts are the paper's coordinates `d_{2j+1}` and `d_{2j+2}`. -/
def regularJet (j : ℕ) (v : ℂ → ℝ) : ℂ :=
  (@iteratedDeriv ℂ _ ℂ _ RCLike.innerProductSpace.toNormedSpace
      j (complexPartial v) 0) / (j.factorial : ℂ)

@[simp] theorem realIndex_injective {N : ℕ} (j k : Fin N) :
    realIndex j = realIndex k ↔ j = k := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [realIndex] at this
    omega
  · exact congrArg realIndex

@[simp] theorem imaginaryIndex_injective {N : ℕ} (j k : Fin N) :
    imaginaryIndex j = imaginaryIndex k ↔ j = k := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [imaginaryIndex] at this
    omega
  · exact congrArg imaginaryIndex

@[simp] theorem realIndex_ne_imaginaryIndex {N : ℕ} (j k : Fin N) :
    realIndex j ≠ imaginaryIndex k := by
  intro h
  have := congrArg Fin.val h
  simp only [realIndex, imaginaryIndex] at this
  omega

@[simp] theorem imaginaryIndex_ne_realIndex {N : ℕ} (j k : Fin N) :
    imaginaryIndex j ≠ realIndex k := by
  exact ne_comm.mp (realIndex_ne_imaginaryIndex k j)

@[simp] theorem realIndex_ne_zero {N : ℕ} (j : Fin N) :
    realIndex j ≠ (0 : Fin (2 * N + 1)) := by
  intro h
  have hval : 2 * j.1 + 1 = 0 := congrArg Fin.val h
  omega

@[simp] theorem imaginaryIndex_ne_zero {N : ℕ} (j : Fin N) :
    imaginaryIndex j ≠ (0 : Fin (2 * N + 1)) := by
  intro h
  have hval : 2 * j.1 + 2 = 0 := congrArg Fin.val h
  omega

/-- The exact finite vector of regular asymptotic coefficients through order
`N`.  `Pi.single` makes the paper's coordinate ordering explicit. -/
def regularCoefficients (N : ℕ) (v : ℂ → ℝ) : Fin (2 * N + 1) → ℝ :=
  Pi.single 0 (v 0) +
    ∑ j : Fin N,
      (Pi.single (realIndex j) (regularJet j v).re +
        Pi.single (imaginaryIndex j) (regularJet j v).im)

@[simp] theorem regularCoefficients_zero (N : ℕ) (v : ℂ → ℝ) :
    regularCoefficients N v 0 = v 0 := by
  classical
  simp [regularCoefficients]

@[simp] theorem regularCoefficients_real {N : ℕ} (j : Fin N) (v : ℂ → ℝ) :
    regularCoefficients N v (realIndex j) = (regularJet j v).re := by
  classical
  simp only [regularCoefficients, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : realIndex k ≠ realIndex j := by
      intro h
      exact hkj ((realIndex_injective k j).mp h)
    simp [hne]
  · simp

@[simp] theorem regularCoefficients_imaginary {N : ℕ} (j : Fin N) (v : ℂ → ℝ) :
    regularCoefficients N v (imaginaryIndex j) = (regularJet j v).im := by
  classical
  simp only [regularCoefficients, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : imaginaryIndex k ≠ imaginaryIndex j := by
      intro h
      exact hkj ((imaginaryIndex_injective k j).mp h)
    simp [hne]
  · simp

/-- On a harmonic disk containing the origin, every complex partial jet used
by the coefficient extractor is analytic at the puncture. -/
theorem analyticAt_complexPartial_of_harmonicOn_ball {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R)) :
    @AnalyticAt ℂ ℂ ℂ _ _ RCLike.innerProductSpace.toNormedSpace _
      RCLike.innerProductSpace.toNormedSpace (complexPartial v) 0 := by
  exact analyticAt_complexPartial (hv 0 (by simpa using hR))

/-- The complex partial respects addition at every point where both summands
are real differentiable. -/
theorem complexPartial_add {v w : ℂ → ℝ} {z : ℂ}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    complexPartial (v + w) z = complexPartial v z + complexPartial w z := by
  simp only [complexPartial, fderiv_add hv hw, add_apply]
  push_cast
  ring

/-- The complex partial respects multiplication of a real harmonic function
by a real scalar; on the complex partial the scalar is viewed in `ℂ`. -/
theorem complexPartial_smul {v : ℂ → ℝ} {z : ℂ} (a : ℝ)
    (hv : DifferentiableAt ℝ v z) :
    complexPartial (a • v) z = (a : ℂ) • complexPartial v z := by
  simp only [complexPartial, fderiv_const_smul hv a,
    smul_apply]
  simp only [Complex.ofReal_mul, smul_eq_mul]
  ring

/-- Every regular complex jet is additive on functions harmonic in a disk
about the puncture.  Thus the finite coefficient extraction is not merely a
choice of Taylor data: it has the linearity required by the paper's
asymptotic data map. -/
theorem regularJet_add {v w : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v (ball 0 R))
    (hw : HarmonicOnNhd w (ball 0 R)) (j : ℕ) :
    regularJet j (v + w) = regularJet j v + regularJet j w := by
  let _ : NormedSpace ℂ ℂ := RCLike.innerProductSpace.toNormedSpace
  have heq : complexPartial (v + w) =ᶠ[nhds 0]
      complexPartial v + complexPartial w := by
    filter_upwards [Metric.ball_mem_nhds 0 hR] with z hz
    exact complexPartial_add
      ((hv z hz).1.differentiableAt (by norm_num))
      ((hw z hz).1.differentiableAt (by norm_num))
  have hvA := analyticAt_complexPartial_of_harmonicOn_ball hR hv
  have hwA := analyticAt_complexPartial_of_harmonicOn_ball hR hw
  unfold regularJet
  rw [Filter.EventuallyEq.iteratedDeriv_eq j heq,
    iteratedDeriv_add hvA.contDiffAt hwA.contDiffAt]
  ring

/-- The entire finite regular coefficient vector is additive on harmonic
remainders. -/
theorem regularCoefficients_add (N : ℕ) {v w : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R))
    (hw : HarmonicOnNhd w (ball 0 R)) :
    regularCoefficients N (v + w) =
      regularCoefficients N v + regularCoefficients N w := by
  classical
  ext i
  simp only [regularCoefficients, Pi.add_apply, Finset.sum_apply,
    regularJet_add hR hv hw, Complex.add_re, Complex.add_im]
  simp_rw [Pi.single_add]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  abel

/-- Every regular complex jet is homogeneous for real scalars on functions
harmonic in a disk about the puncture. -/
theorem regularJet_smul {v : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v (ball 0 R)) (a : ℝ) (j : ℕ) :
    regularJet j (a • v) = (a : ℂ) • regularJet j v := by
  let _ : NormedSpace ℂ ℂ := RCLike.innerProductSpace.toNormedSpace
  have heq : complexPartial (a • v) =ᶠ[nhds 0]
      (a : ℂ) • complexPartial v := by
    filter_upwards [Metric.ball_mem_nhds 0 hR] with z hz
    exact complexPartial_smul a
      ((hv z hz).1.differentiableAt (by norm_num))
  have hvA := analyticAt_complexPartial_of_harmonicOn_ball hR hv
  unfold regularJet
  rw [Filter.EventuallyEq.iteratedDeriv_eq j heq,
    iteratedDeriv_const_smul hvA.contDiffAt (a : ℂ)]
  simp only [smul_eq_mul]
  ring

/-- A regular jet depends only on the germ of the regular extension at the
filled puncture. -/
theorem regularJet_congr {v w : ℂ → ℝ} (hvw : v =ᶠ[nhds 0] w) (j : ℕ) :
    regularJet j v = regularJet j w := by
  let _ : NormedSpace ℂ ℂ := RCLike.innerProductSpace.toNormedSpace
  have hfderiv : fderiv ℝ v =ᶠ[nhds 0] fderiv ℝ w :=
    hvw.fderiv
  have hpartial : complexPartial v =ᶠ[nhds 0] complexPartial w := by
    filter_upwards [hfderiv] with z hz
    simp only [complexPartial, hz]
  unfold regularJet
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hpartial]

/-- The whole coefficient block depends only on the germ at the filled
puncture.  In particular it is independent of the radius on which a fixed
removable extension is presented. -/
theorem regularCoefficients_congr (N : ℕ) {v w : ℂ → ℝ}
    (hvw : v =ᶠ[nhds 0] w) :
    regularCoefficients N v = regularCoefficients N w := by
  classical
  unfold regularCoefficients
  rw [hvw.eq_of_nhds]
  simp_rw [regularJet_congr hvw]

/-- Two harmonic extensions of the same function on a punctured disk agree
as germs at the filled puncture. -/
theorem harmonic_extension_eventuallyEq {R : ℝ} {v w : ℂ → ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R))
    (hw : HarmonicOnNhd w (ball 0 R))
    (heq : (ball 0 R \ {0}).EqOn v w) :
    v =ᶠ[nhds 0] w := by
  have hzero : (0 : ℂ) ∈ closure (ball 0 R \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (R / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (div_pos hR (by norm_num))
      (div_pos hε (by norm_num))
    have hδR : δ < R :=
      (min_le_left (R / 2) (ε / 2)).trans_lt (half_lt_self hR)
    have hδε : δ < ε :=
      (min_le_right (R / 2) (ε / 2)).trans_lt (half_lt_self hε)
    refine ⟨(δ : ℂ), ?_, ?_⟩
    · constructor
      · simpa [mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ] using hδR
      · simp [hδ.ne']
    · simpa [dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ] using hδε
  have hsubset : ball (0 : ℂ) R ⊆ closure (ball 0 R \ {0}) := by
    intro z hz
    by_cases hz0 : z = 0
    · simpa [hz0] using hzero
    · exact subset_closure ⟨hz, hz0⟩
  have hall : (ball (0 : ℂ) R).EqOn v w :=
    heq.of_subset_closure hv.continuousOn hw.continuousOn
      (fun _ hz ↦ hz.1) hsubset
  exact hall.eventuallyEq_of_mem (ball_mem_nhds 0 hR)

/-- Consequently, the regular coefficient block is independent of the
chosen harmonic removable extension of a fixed punctured-disk remainder. -/
theorem regularCoefficients_eq_of_harmonic_extensions (N : ℕ) {R : ℝ}
    {v w f : ℂ → ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v (ball 0 R))
    (hw : HarmonicOnNhd w (ball 0 R))
    (hvf : (ball 0 R \ {0}).EqOn v f)
    (hwf : (ball 0 R \ {0}).EqOn w f) :
    regularCoefficients N v = regularCoefficients N w := by
  apply regularCoefficients_congr N
  apply harmonic_extension_eventuallyEq hR hv hw
  intro z hz
  exact (hvf hz).trans (hwf hz).symm

/-- The entire finite regular coefficient vector is homogeneous for real
scalars on harmonic remainders. -/
theorem regularCoefficients_smul (N : ℕ) {v : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hv : HarmonicOnNhd v (ball 0 R)) (a : ℝ) :
    regularCoefficients N (a • v) = a • regularCoefficients N v := by
  classical
  ext i
  simp only [regularCoefficients, Pi.add_apply, Finset.sum_apply,
    regularJet_smul hR hv a, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hsingle (k : Fin (2 * N + 1)) (x : ℝ) :
      (Pi.single k (a * x) : Fin (2 * N + 1) → ℝ) i =
        a * (Pi.single k x : Fin (2 * N + 1) → ℝ) i := by
    by_cases h : i = k <;> simp [h]
  simp_rw [hsingle]
  rw [mul_add, Finset.mul_sum]
  simp_rw [mul_add]

/-- Real harmonic functions on the puncture disk form the natural domain of
the regular-coefficient operator. -/
def harmonicOnBall (R : ℝ) : Submodule ℝ (ℂ → ℝ) where
  carrier := {v | HarmonicOnNhd v (ball 0 R)}
  zero_mem' := by
    change HarmonicOnNhd (fun _ : ℂ ↦ (0 : ℝ)) (ball 0 R)
    exact harmonicOnNhd_const 0
  add_mem' hv hw := hv.add hw
  smul_mem' a _ hv := hv.const_smul (c := a)

/-- Canonical linear extraction of the paper's regular asymptotic block from
a harmonic remainder on a disk containing the puncture. -/
def regularCoefficientLinearMap (N : ℕ) {R : ℝ} (hR : 0 < R) :
    harmonicOnBall R →ₗ[ℝ] (Fin (2 * N + 1) → ℝ) where
  toFun v := regularCoefficients N v.1
  map_add' v w := regularCoefficients_add N hR v.2 w.2
  map_smul' a v := regularCoefficients_smul N hR v.2 a

@[simp] theorem regularCoefficientLinearMap_apply (N : ℕ) {R : ℝ}
    (hR : 0 < R) (v : harmonicOnBall R) :
    regularCoefficientLinearMap N hR v = regularCoefficients N v.1 := rfl

end SteklovLean.ConformalRegularCoefficientExtraction

section AxiomCheck

/-- info: 'SteklovLean.ConformalRegularCoefficientExtraction.analyticAt_complexPartial_of_harmonicOn_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegularCoefficientExtraction.analyticAt_complexPartial_of_harmonicOn_ball

/-- info: 'SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_congr

/-- info: 'SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_eq_of_harmonic_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_eq_of_harmonic_extensions

/-- info: 'SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficients_add

/-- info: 'SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficientLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRegularCoefficientExtraction.regularCoefficientLinearMap

end AxiomCheck
