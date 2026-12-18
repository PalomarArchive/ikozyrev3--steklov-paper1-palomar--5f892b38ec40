module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.GenuineWeakW22
public import SteklovLean.IntrinsicHessianTrace
public import SteklovLean.WeakCorrectedHessianGluing

@[expose] public section

/-!
# Choice-free chart formulas for intrinsic weak tensor norms

This module derives the scalar cotangent and covariant-two-tensor norms from the inverse Gram
operator of one genuine atlas frame.  All varying quantities in the resulting formulas are
ordinary finite-dimensional coordinate functions.  Consequently their measurability can be
proved from measurable weak coefficients and the continuous Riemannian metric, without treating
a fibrewise classically chosen orthonormal basis as a measurable frame.

No Laplace operator, weighted boundedness, completion map, or Paper 1 field is constructed here.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology RealInnerProductSpace BigOperators

noncomputable section

namespace SteklovLean.IntrinsicChartNorm

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open SteklovLean.GenuineWeakW22
open SteklovLean.IntrinsicHessianTrace
open SteklovLean.RiemannianGradient
open SteklovLean.WeakCotangentRiemannian
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCotangentTransition
open SteklovLean.WeakCorrectedHessianGluing
open SteklovLean.ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  [IsContinuousRiemannianBundle F V]

section InverseGramAlgebra

variable {c : B} (tau : Trivialization F (π F V)) [tau.IsLinear ℝ]
  (b : Module.Basis (Fin 2) ℝ F)

/-- Bilinear contraction of two covector-coordinate rows by the inverse Gram operator.  In
matrix notation this is `cᵀ g⁻¹ d`. -/
def inverseGramPair (p : B) (c d : Fin 2 → ℝ) : ℝ :=
  ∑ i, (Ring.inverse (gramOp tau b p) c) i * d i

/-- An entry of the inverse Gram matrix, obtained by applying the inverse Gram operator to a
coordinate basis vector. -/
def inverseGramEntry (p : B) (i j : Fin 2) : ℝ :=
  (Ring.inverse (gramOp tau b p) (Pi.single j 1)) i

/-- Matrix expansion of inverse-Gram application. -/
theorem inverseGram_apply_eq_sum_entries (p : B) (c : Fin 2 → ℝ) (i : Fin 2) :
    (Ring.inverse (gramOp tau b p) c) i =
      ∑ j, inverseGramEntry tau b p i j * c j := by
  have hc : c = ∑ j, c j • (Pi.single j 1 : Fin 2 → ℝ) := by
    funext k
    fin_cases k <;> simp [Pi.single_apply]
  conv_lhs => rw [hc]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverseGramEntry]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The inverse-Gram square of one covector row, `cᵀ g⁻¹ c`. -/
def inverseGramCotangentNormSq (p : B) (c : Fin 2 → ℝ) : ℝ :=
  inverseGramPair tau b p c c

/-- Double inverse-Gram contraction of a covariant two-tensor coordinate matrix.  Expanding the
two calls to `Ring.inverse (gramOp ...)` gives
`g⁻¹ⁱᵏ g⁻¹ʲˡ Hᵢⱼ Hₖₗ`. -/
def inverseGramHessianNormSq (p : B) (h : Fin 2 → Fin 2 → ℝ) : ℝ :=
  let Ginv := Ring.inverse (gramOp tau b p)
  let rowPair : Fin 2 → Fin 2 → ℝ := fun i k ↦
    ∑ j, (Ginv (h i)) j * h k j
  ∑ i, (Ginv (fun k ↦ rowPair i k)) i

/-- Fully scalar matrix-entry expansion of the double inverse-Gram contraction. -/
theorem inverseGramHessianNormSq_eq_entry_sum (p : B)
    (h : Fin 2 → Fin 2 → ℝ) :
    inverseGramHessianNormSq tau b p h =
      ∑ i, ∑ k, ∑ j, ∑ l,
        inverseGramEntry tau b p i k * inverseGramEntry tau b p j l *
          h i l * h k j := by
  unfold inverseGramHessianNormSq
  dsimp only
  simp_rw [inverseGram_apply_eq_sum_entries]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Riesz raising in a non-orthonormal frame is solved by the inverse Gram operator. -/
theorem riesz_eq_sum_inverseGram {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (xi : V p →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ (V p)).symm xi =
      ∑ j, (Ring.inverse (gramOp tau b p)
        (fun i ↦ xi (frame tau b i p))) j • frame tau b j p := by
  letI : FiniteDimensional ℝ (V p) := VectorBundle.finiteDimensional ℝ F V p
  letI : CompleteSpace (V p) := FiniteDimensional.complete ℝ (V p)
  let c : Fin 2 → ℝ := fun i ↦ xi (frame tau b i p)
  let a : Fin 2 → ℝ := Ring.inverse (gramOp tau b p) c
  have hsolve : gramOp tau b p a = c := by
    have hmul := congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ T c)
      (Ring.mul_inverse_cancel (gramOp tau b p) (isUnit_gramOp tau b hp))
    simpa [a] using hmul
  change gramOp tau b p a = (fun i ↦ xi (frame tau b i p)) at hsolve
  apply eq_of_inner_frame_eq tau b hp
  intro i
  rw [sum_inner]
  rw [InnerProductSpace.toDual_symm_apply]
  rw [← congrFun hsolve i, gramOp_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, gram, real_inner_comm]
  ring

/-- The inverse-Gram pairing is the fibre inner product of the two Riesz-raised covectors. -/
theorem inverseGramPair_eq_inner {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (xi eta : V p →L[ℝ] ℝ) :
    inverseGramPair tau b p (fun i ↦ xi (frame tau b i p))
        (fun i ↦ eta (frame tau b i p)) =
      inner ℝ ((InnerProductSpace.toDual ℝ (V p)).symm xi)
        ((InnerProductSpace.toDual ℝ (V p)).symm eta) := by
  letI : FiniteDimensional ℝ (V p) := VectorBundle.finiteDimensional ℝ F V p
  letI : CompleteSpace (V p) := FiniteDimensional.complete ℝ (V p)
  let c : Fin 2 → ℝ := fun i ↦ xi (frame tau b i p)
  let d : Fin 2 → ℝ := fun i ↦ eta (frame tau b i p)
  let a : Fin 2 → ℝ := Ring.inverse (gramOp tau b p) c
  let X : V p := (InnerProductSpace.toDual ℝ (V p)).symm xi
  let Y : V p := (InnerProductSpace.toDual ℝ (V p)).symm eta
  have hX : X = ∑ j, a j • frame tau b j p := by
    exact riesz_eq_sum_inverseGram tau b hp xi
  change (∑ i, a i * d i) = inner ℝ X Y
  rw [hX, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  change a i * eta (frame tau b i p) = _
  rw [real_inner_smul_left]
  rw [real_inner_comm]
  rw [show inner ℝ Y (frame tau b i p) = eta (frame tau b i p) by
    exact InnerProductSpace.toDual_symm_apply]

/-- Exact coordinate formula for the intrinsic dual norm square. -/
theorem inverseGramCotangentNormSq_eq_norm_sq {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (xi : V p →L[ℝ] ℝ) :
    inverseGramCotangentNormSq tau b p (fun i ↦ xi (frame tau b i p)) = ‖xi‖ ^ 2 := by
  letI : FiniteDimensional ℝ (V p) := VectorBundle.finiteDimensional ℝ F V p
  letI : CompleteSpace (V p) := FiniteDimensional.complete ℝ (V p)
  rw [inverseGramCotangentNormSq, inverseGramPair_eq_inner tau b hp xi xi]
  rw [real_inner_self_eq_norm_sq,
    (InnerProductSpace.toDual ℝ (V p)).symm.norm_map xi]

/-- The coordinate cotangent contraction is nonnegative, as a theorem rather than a matrix
positivity premise. -/
theorem inverseGramCotangentNormSq_nonneg {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (xi : V p →L[ℝ] ℝ) :
    0 ≤ inverseGramCotangentNormSq tau b p (fun i ↦ xi (frame tau b i p)) := by
  rw [inverseGramCotangentNormSq_eq_norm_sq tau b hp xi]
  positivity

/-- Metric trace of a covariant two-tensor in an arbitrary frame is contraction with the inverse
Gram matrix. -/
theorem inverseGram_trace_eq_intrinsicTrace {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (A : V p →L[ℝ] V p →L[ℝ] ℝ) :
    (∑ i, (Ring.inverse (gramOp tau b p)
        (fun k ↦ A (frame tau b i p) (frame tau b k p))) i) =
      intrinsicTrace A := by
  letI : FiniteDimensional ℝ (V p) := VectorBundle.finiteDimensional ℝ F V p
  letI : CompleteSpace (V p) := FiniteDimensional.complete ℝ (V p)
  let fb : Module.Basis (Fin 2) ℝ (V p) := frameBasis tau b hp
  rw [intrinsicTrace, LinearMap.trace_eq_matrix_trace ℝ fb]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change _ = LinearMap.toMatrix fb fb (rieszEndomorphism A).toLinearMap i i
  rw [LinearMap.toMatrix_apply]
  rw [show fb i = frame tau b i p from frameBasis_apply tau b hp i]
  have hR := riesz_eq_sum_inverseGram tau b hp (A (frame tau b i p))
  have hR' : (InnerProductSpace.toDual ℝ (V p)).symm (A (frame tau b i p)) =
      ∑ j, (Ring.inverse (gramOp tau b p)
        (fun k ↦ A (frame tau b i p) (frame tau b k p))) j • fb j := by
    simpa only [fb, frameBasis_apply] using hR
  have hrepr := congrArg fb.repr hR'
  have hcoord := DFunLike.congr_fun hrepr i
  fin_cases i <;> simpa [rieszEndomorphism] using hcoord.symm

/-- The covariant two-tensor obtained by taking the fibre inner product of the two Riesz-raised
rows of `A`. -/
def rieszRowInner (p : B) [CompleteSpace (V p)]
    (A : V p →L[ℝ] V p →L[ℝ] ℝ) :
    V p →L[ℝ] V p →L[ℝ] ℝ :=
  let T := rieszEndomorphism A
  let post : (V p →L[ℝ] ℝ) →L[ℝ] (V p →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (V p) (V p) ℝ).flip T
  post.comp ((innerSL ℝ).comp T)

@[simp] theorem rieszRowInner_apply (p : B) [CompleteSpace (V p)]
    (A : V p →L[ℝ] V p →L[ℝ] ℝ)
    (v w : V p) :
    rieszRowInner p A v w =
      inner ℝ (rieszEndomorphism A v) (rieszEndomorphism A w) := rfl

/-- Exact double inverse-metric contraction formula for the squared Hilbert--Schmidt norm. -/
theorem inverseGramHessianNormSq_eq_sum_norm_sq {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (A : V p →L[ℝ] V p →L[ℝ] ℝ)
    (q : OrthonormalBasis (Fin 2) ℝ (V p)) :
    inverseGramHessianNormSq tau b p
        (fun i j ↦ A (frame tau b i p) (frame tau b j p)) =
      ∑ i, ‖A (q i)‖ ^ 2 := by
  letI : FiniteDimensional ℝ (V p) := VectorBundle.finiteDimensional ℝ F V p
  letI : CompleteSpace (V p) := FiniteDimensional.complete ℝ (V p)
  let C := rieszRowInner p A
  have hrow : ∀ i k,
      inverseGramPair tau b p
          (fun j ↦ A (frame tau b i p) (frame tau b j p))
          (fun j ↦ A (frame tau b k p) (frame tau b j p)) =
        C (frame tau b i p) (frame tau b k p) := by
    intro i k
    rw [inverseGramPair_eq_inner tau b hp]
    rfl
  have htrace : (∑ i, (Ring.inverse (gramOp tau b p)
      (fun k ↦ C (frame tau b i p) (frame tau b k p))) i) = intrinsicTrace C :=
    inverseGram_trace_eq_intrinsicTrace tau b hp C
  have houter : (∑ i, (Ring.inverse (gramOp tau b p)
      (fun k ↦ inverseGramPair tau b p
        (fun j ↦ A (frame tau b i p) (frame tau b j p))
        (fun j ↦ A (frame tau b k p) (frame tau b j p)))) i) =
      ∑ i, (Ring.inverse (gramOp tau b p)
        (fun k ↦ C (frame tau b i p) (frame tau b k p))) i := by
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun z : Fin 2 → ℝ ↦
      (Ring.inverse (gramOp tau b p) z) i)
    funext k
    exact hrow i k
  rw [show inverseGramHessianNormSq tau b p
      (fun i j ↦ A (frame tau b i p) (frame tau b j p)) =
      ∑ i, (Ring.inverse (gramOp tau b p)
        (fun k ↦ inverseGramPair tau b p
          (fun j ↦ A (frame tau b i p) (frame tau b j p))
          (fun j ↦ A (frame tau b k p) (frame tau b j p)))) i by
        rfl]
  rw [houter, htrace, intrinsicTrace_eq_sum_diagonal C q]
  apply Finset.sum_congr rfl
  intro i _
  rw [rieszRowInner_apply, real_inner_self_eq_norm_sq,
    norm_rieszEndomorphism_apply]

/-- Nonnegativity of the double inverse-Gram contraction. -/
theorem inverseGramHessianNormSq_nonneg {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (A : V p →L[ℝ] V p →L[ℝ] ℝ)
    (q : OrthonormalBasis (Fin 2) ℝ (V p)) :
    0 ≤ inverseGramHessianNormSq tau b p
      (fun i j ↦ A (frame tau b i p) (frame tau b j p)) := by
  rw [inverseGramHessianNormSq_eq_sum_norm_sq tau b hp A q]
  positivity

/-- The Hilbert--Schmidt row-square expression read in any two orthonormal frames is the same,
because both equal the one choice-free inverse-Gram contraction. -/
theorem inverseGramHessianNormSq_basis_independent {p : B} (hp : p ∈ tau.baseSet)
    [CompleteSpace (V p)] (A : V p →L[ℝ] V p →L[ℝ] ℝ)
    (b₀ : Module.Basis (Fin 2) ℝ F)
    (q r : OrthonormalBasis (Fin 2) ℝ (V p)) :
    (∑ i, ‖A (q i)‖ ^ 2) = ∑ i, ‖A (r i)‖ ^ 2 := by
  rw [← inverseGramHessianNormSq_eq_sum_norm_sq tau b₀ hp A q,
    inverseGramHessianNormSq_eq_sum_norm_sq tau b₀ hp A r]

end InverseGramAlgebra

section MeasurableInverseGram

variable [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [T2Space B]
  (tau : Trivialization F (π F V)) [tau.IsLinear ℝ]
  (b : Module.Basis (Fin 2) ℝ F) (nu : Measure B)

/-- The inverse Gram operator is scalar-measurable on every measurable subset of the actual
trivialization base set. -/
theorem inverseGram_aestronglyMeasurable_on {U : Set B} (hU : MeasurableSet U)
    (hsub : U ⊆ tau.baseSet) :
    AEStronglyMeasurable (fun p ↦ Ring.inverse (gramOp tau b p)) (nu.restrict U) :=
  ((continuousOn_inverse_gramOp tau b).mono hsub).aestronglyMeasurable hU

/-- Route-A measurability of `cᵀg⁻¹c`, using only scalar coordinate measurability and the
continuous metric. -/
theorem inverseGramCotangentNormSq_aestronglyMeasurable_on {U : Set B}
    (hU : MeasurableSet U) (hsub : U ⊆ tau.baseSet) (c : Fin 2 → B → ℝ)
    (hc : ∀ i, AEStronglyMeasurable (c i) (nu.restrict U)) :
    AEStronglyMeasurable
      (fun p ↦ inverseGramCotangentNormSq tau b p (fun i ↦ c i p))
      (nu.restrict U) := by
  have hG : AEStronglyMeasurable
      (fun p ↦ Ring.inverse (gramOp tau b p)) (nu.restrict U) :=
    inverseGram_aestronglyMeasurable_on tau b nu hU hsub
  have hentry : ∀ i j, AEStronglyMeasurable
      (fun p ↦ inverseGramEntry tau b p i j) (nu.restrict U) := by
    intro i j
    exact ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
      (hG.apply_continuousLinearMap (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
  have hm : AEStronglyMeasurable
      (fun p ↦ ∑ i, ∑ j,
        inverseGramEntry tau b p i j * c j p * c i p) (nu.restrict U) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        ((hentry i j).mul (hc j)).mul (hc i)
  convert hm using 1
  funext p
  unfold inverseGramCotangentNormSq inverseGramPair
  simp_rw [inverseGram_apply_eq_sum_entries]
  simp_rw [Finset.sum_mul]

/-- Route-A measurability of the exact double contraction
`g⁻¹ⁱᵏ g⁻¹ʲˡ Hᵢⱼ Hₖₗ`. -/
theorem inverseGramHessianNormSq_aestronglyMeasurable_on {U : Set B}
    (hU : MeasurableSet U) (hsub : U ⊆ tau.baseSet)
    (h : Fin 2 → Fin 2 → B → ℝ)
    (hh : ∀ i j, AEStronglyMeasurable (h i j) (nu.restrict U)) :
    AEStronglyMeasurable
      (fun p ↦ inverseGramHessianNormSq tau b p (fun i j ↦ h i j p))
      (nu.restrict U) := by
  have hG : AEStronglyMeasurable
      (fun p ↦ Ring.inverse (gramOp tau b p)) (nu.restrict U) :=
    inverseGram_aestronglyMeasurable_on tau b nu hU hsub
  have hentry : ∀ i j, AEStronglyMeasurable
      (fun p ↦ inverseGramEntry tau b p i j) (nu.restrict U) := by
    intro i j
    exact ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
      (hG.apply_continuousLinearMap (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
  have hm : AEStronglyMeasurable
      (fun p ↦ ∑ i, ∑ k, ∑ j, ∑ l,
        inverseGramEntry tau b p i k * inverseGramEntry tau b p j l *
          h i l p * h k j p) (nu.restrict U) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
        Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
          Finset.aestronglyMeasurable_sum Finset.univ fun l _ ↦
            (((hentry i k).mul (hentry j l)).mul (hh i l)).mul (hh k j)
  convert hm using 1
  funext p
  exact inverseGramHessianNormSq_eq_entry_sum tau b p
    (fun i j ↦ h i j p)

end MeasurableInverseGram

section AtlasRouteA

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (b : Module.Basis (Fin 2) ℝ E) (nu : Measure M)

/-- Reading the locally reconstructed covector on its own atlas frame returns the supplied
scalar coefficient. -/
theorem localCotangentField_frame_reading {c p : M}
    (hp : p ∈ (extChartAt I c).source) (coeff : Fin 2 → M → ℝ) (i : Fin 2) :
    localCotangentField I b c coeff p
        (frame (trivializationAt E (TangentSpace I (M := M)) c) b i p) = coeff i p := by
  have hpChart : p ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hp
  rw [ChartDeriv.frame_eq_chartFrame I b i hpChart]
  unfold localCotangentField
  rw [chartCovector_chartFrameFib I hp]
  simp [basisCovector_apply, Finsupp.single_apply]

/-- Reading the locally reconstructed covariant two-tensor on its own atlas frame returns the
supplied scalar coefficient matrix. -/
theorem localCovariant2Field_frame_reading {c p : M}
    (hp : p ∈ (extChartAt I c).source) (coeff : Fin 2 → Fin 2 → M → ℝ)
    (i j : Fin 2) :
    localCovariant2Field I b c coeff p
        (frame (trivializationAt E (TangentSpace I (M := M)) c) b i p)
    (frame (trivializationAt E (TangentSpace I (M := M)) c) b j p) = coeff i j p := by
  have hpChart : p ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hp
  rw [ChartDeriv.frame_eq_chartFrame I b i hpChart,
    ChartDeriv.frame_eq_chartFrame I b j hpChart]
  unfold localCovariant2Field chartCovariant2
  have hmodel (v : E) :
      (tangentModelEquiv (I := I) p).toContinuousLinearMap
          (SteklovLean.chartFrameFib I c p v) = (tangentCoordChange I c p p) v := rfl
  change basisCovariant2 b (fun i j ↦ coeff i j p)
      ((tangentCoordChange I p c p)
        ((tangentModelEquiv (I := I) p).toContinuousLinearMap
          (SteklovLean.chartFrameFib I c p (b i))))
      ((tangentCoordChange I p c p)
        ((tangentModelEquiv (I := I) p).toContinuousLinearMap
          (SteklovLean.chartFrameFib I c p (b j)))) = coeff i j p
  rw [hmodel, hmodel]
  have hcancel (v : E) :
      (tangentCoordChange I p c p) ((tangentCoordChange I c p p) v) = v := by
    rw [tangentCoordChange_comp (I := I)
      (h := ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩)]
    exact tangentCoordChange_self (I := I) hp
  rw [hcancel, hcancel]
  rw [basisCovariant2_apply]
  simp [Finsupp.single_apply]

/-- The chartwise inverse-Gram square associated to a weak covector reading. -/
def atlasCotangentNormSq (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) : ℝ :=
  inverseGramCotangentNormSq
    (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b p
    (fun i ↦ u.gradientCoeff n i p)

/-- The chartwise double inverse-Gram contraction associated to a weak Hessian reading. -/
def atlasHessianNormSq (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) : ℝ :=
  inverseGramHessianNormSq
    (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b p
    (fun i j ↦ u.hessianCoeff n i j p)

/-- Nonnegative square-root of the route-A covector contraction. -/
def atlasCotangentNorm (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) : ℝ := Real.sqrt (atlasCotangentNormSq I b A u n p)

/-- Nonnegative square-root of the route-A Hessian contraction. -/
def atlasHessianNorm (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (p : M) : ℝ := Real.sqrt (atlasHessianNormSq I b A u n p)

/-- On an atlas patch, the coordinate square root is exactly the intrinsic cotangent norm of
the reconstructed local field. -/
theorem atlasCotangentNorm_eq_local {A : WeakW22Atlas (M := M) I}
    (u : WeakW22Raw I A) {n : ℕ} {p : M} (hp : p ∈ A.patch n) :
    atlasCotangentNorm I b A u n p =
      ‖localCotangentField I b (A.centres n) (u.gradientCoeff n) p‖ := by
  let tau := trivializationAt E (TangentSpace I (M := M)) (A.centres n)
  have hpSource := A.patch_subset_source n hp
  have hpBase : p ∈ tau.baseSet := by
    simpa only [tau, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hpSource
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hsquare := inverseGramCotangentNormSq_eq_norm_sq tau b hpBase
    (localCotangentField I b (A.centres n) (u.gradientCoeff n) p)
  have hread : (fun i ↦ localCotangentField I b (A.centres n) (u.gradientCoeff n) p
      (frame tau b i p)) = fun i ↦ u.gradientCoeff n i p := by
    funext i
    exact localCotangentField_frame_reading I b hpSource (u.gradientCoeff n) i
  rw [hread] at hsquare
  unfold atlasCotangentNorm atlasCotangentNormSq
  rw [hsquare, Real.sqrt_sq (norm_nonneg _)]

/-- In an orthonormal frame, the sum of squared operator norms of the tensor rows is its usual
double sum of squared coefficients. -/
theorem sum_row_norm_sq_eq_double_sum {p : M}
    (Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (q : OrthonormalBasis (Fin 2) ℝ (TangentSpace I p)) :
    (∑ i, ‖Q (q i)‖ ^ 2) = ∑ i, ∑ j, (Q (q i) (q j)) ^ 2 := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  apply Finset.sum_congr rfl
  intro i _
  rw [← norm_rieszEndomorphism_apply]
  rw [← q.sum_sq_inner_left]
  apply Finset.sum_congr rfl
  intro j _
  change (inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I p)).symm (Q (q i)))
    (q j)) ^ 2 = (Q (q i) (q j)) ^ 2
  rw [InnerProductSpace.toDual_symm_apply]

/-- On an atlas patch, the coordinate double contraction gives exactly the intrinsic
Hilbert--Schmidt norm of the reconstructed local Hessian. -/
theorem atlasHessianNorm_eq_local {A : WeakW22Atlas (M := M) I}
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (hE : Module.finrank ℝ E = 2) (u : WeakW22Raw I A) {n : ℕ} {p : M}
    (hp : p ∈ A.patch n) :
    atlasHessianNorm I b A u n p =
      intrinsicHessianHilbertSchmidtNorm (I := I) hE
        (localCovariant2Field I b (A.centres n) (u.hessianCoeff n)) p := by
  let tau := trivializationAt E (TangentSpace I (M := M)) (A.centres n)
  have hpSource := A.patch_subset_source n hp
  have hpBase : p ∈ tau.baseSet := by
    simpa only [tau, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hpSource
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  let Q := localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p
  let q := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  have hsquare := inverseGramHessianNormSq_eq_sum_norm_sq tau b hpBase Q q
  have hread : (fun i j ↦ Q (frame tau b i p) (frame tau b j p)) =
      fun i j ↦ u.hessianCoeff n i j p := by
    funext i j
    exact localCovariant2Field_frame_reading I b hpSource (u.hessianCoeff n) i j
  rw [hread] at hsquare
  have hrows : (∑ i, ‖Q (q i)‖ ^ 2) = ∑ i, ∑ j, (Q (q i) (q j)) ^ 2 :=
    sum_row_norm_sq_eq_double_sum I Q q
  unfold atlasHessianNorm atlasHessianNormSq
  rw [hsquare, hrows]
  unfold intrinsicHessianHilbertSchmidtNorm
  rfl

/-- Scalar route-A measurability of every atlas covector norm-square formula. -/
theorem atlasCotangentNormSq_aestronglyMeasurable
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      (nu.restrict (A.patch n))) (n : ℕ) :
    AEStronglyMeasurable (atlasCotangentNormSq I b A u n)
      (nu.restrict (A.patch n)) := by
  apply inverseGramCotangentNormSq_aestronglyMeasurable_on
    (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b nu
      (A.patch_measurable n)
  · simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      A.patch_subset_source n
  · exact hcoeff n

/-- Scalar route-A measurability of every atlas Hessian norm-square formula. -/
theorem atlasHessianNormSq_aestronglyMeasurable
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n))) (n : ℕ) :
    AEStronglyMeasurable (atlasHessianNormSq I b A u n)
      (nu.restrict (A.patch n)) := by
  apply inverseGramHessianNormSq_aestronglyMeasurable_on
    (trivializationAt E (TangentSpace I (M := M)) (A.centres n)) b nu
      (A.patch_measurable n)
  · simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      A.patch_subset_source n
  · exact hcoeff n

/-- Square-rooting the measurable coordinate covector contraction preserves scalar
measurability. -/
theorem atlasCotangentNorm_aestronglyMeasurable
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      (nu.restrict (A.patch n))) (n : ℕ) :
    AEStronglyMeasurable (atlasCotangentNorm I b A u n)
      (nu.restrict (A.patch n)) := by
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (atlasCotangentNormSq_aestronglyMeasurable I b nu A u hcoeff n)

/-- Square-rooting the measurable coordinate Hessian contraction preserves scalar
measurability. -/
theorem atlasHessianNorm_aestronglyMeasurable
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n))) (n : ℕ) :
    AEStronglyMeasurable (atlasHessianNorm I b A u n)
      (nu.restrict (A.patch n)) := by
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (atlasHessianNormSq_aestronglyMeasurable I b nu A u hcoeff n)

/-- On each atlas patch the intrinsic covector norm has the choice-free coordinate norm as its
almost-everywhere reading. -/
theorem intrinsicCotangentNorm_ae_eq_atlasNorm
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) (n : ℕ)
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p) :
    intrinsicCotangentNorm (I := I) u.gradient =ᵐ[nu.restrict (A.patch n)]
      atlasCotangentNorm I b A u n := by
  filter_upwards [hread n, ae_restrict_mem (μ := nu) (A.patch_measurable n)] with p hp hpPatch
  unfold intrinsicCotangentNorm
  rw [hp]
  exact (atlasCotangentNorm_eq_local I b u hpPatch).symm

/-- On each atlas patch the intrinsic Hessian norm has the choice-free coordinate norm as its
almost-everywhere reading. -/
theorem intrinsicHessianNorm_ae_eq_atlasNorm
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (A : WeakW22Atlas (M := M) I) (hE : Module.finrank ℝ E = 2)
    (u : WeakW22Raw I A) (n : ℕ)
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) :
    intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian =ᵐ[
      nu.restrict (A.patch n)] atlasHessianNorm I b A u n := by
  filter_upwards [hread n, ae_restrict_mem (μ := nu) (A.patch_measurable n)] with p hp hpPatch
  unfold intrinsicHessianHilbertSchmidtNorm
  dsimp only
  rw [hp]
  change intrinsicHessianHilbertSchmidtNorm (I := I) hE
      (localCovariant2Field I b (A.centres n) (u.hessianCoeff n)) p = _
  exact (atlasHessianNorm_eq_local I b hE u hpPatch).symm

/-- Countable-atlas route A: measurable scalar coefficient readings and their genuine intrinsic
chart reconstruction imply global measurability of the intrinsic covector norm. -/
theorem intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      (nu.restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p) :
    AEStronglyMeasurable (intrinsicCotangentNorm (I := I) u.gradient) nu := by
  have hlocal : ∀ n, AEStronglyMeasurable
      (intrinsicCotangentNorm (I := I) u.gradient) (nu.restrict (A.patch n)) := by
    intro n
    exact (atlasCotangentNorm_aestronglyMeasurable I b nu A u hcoeff n).congr
      (intrinsicCotangentNorm_ae_eq_atlasNorm I b nu A u n hread).symm
  have hglobal : AEStronglyMeasurable (intrinsicCotangentNorm (I := I) u.gradient)
      (nu.restrict (⋃ n, A.patch n)) := AEStronglyMeasurable.iUnion hlocal
  have hcover : (⋃ n, A.patch n) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact A.cover p
  simpa only [hcover, Measure.restrict_univ] using hglobal

/-- Countable-atlas route A for covariant Hessians.  This is the scalar measurability input
needed by the repaired weak carrier; it never declares the fibrewise chosen orthonormal basis
measurable. -/
theorem intrinsicHessianNorm_aestronglyMeasurable_of_countableAtlas
    [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
    (A : WeakW22Atlas (M := M) I) (hE : Module.finrank ℝ E = 2)
    (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      (nu.restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) :
    AEStronglyMeasurable
      (intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian) nu := by
  have hlocal : ∀ n, AEStronglyMeasurable
      (intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian)
      (nu.restrict (A.patch n)) := by
    intro n
    exact (atlasHessianNorm_aestronglyMeasurable I b nu A u hcoeff n).congr
      (intrinsicHessianNorm_ae_eq_atlasNorm I b nu A hE u n hread).symm
  have hglobal : AEStronglyMeasurable
      (intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian)
      (nu.restrict (⋃ n, A.patch n)) := AEStronglyMeasurable.iUnion hlocal
  have hcover : (⋃ n, A.patch n) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact A.cover p
  simpa only [hcover, Measure.restrict_univ] using hglobal

end AtlasRouteA

end SteklovLean.IntrinsicChartNorm

section AxiomCheck

/-- info: 'SteklovLean.IntrinsicChartNorm.inverseGramCotangentNormSq_eq_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.inverseGramCotangentNormSq_eq_norm_sq

/-- info: 'SteklovLean.IntrinsicChartNorm.inverseGramHessianNormSq_eq_sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.inverseGramHessianNormSq_eq_sum_norm_sq

/-- info: 'SteklovLean.IntrinsicChartNorm.inverseGramHessianNormSq_aestronglyMeasurable_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.inverseGramHessianNormSq_aestronglyMeasurable_on

/-- info: 'SteklovLean.IntrinsicChartNorm.atlasHessianNorm_eq_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.atlasHessianNorm_eq_local

/-- info: 'SteklovLean.IntrinsicChartNorm.intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas

/-- info: 'SteklovLean.IntrinsicChartNorm.intrinsicHessianNorm_aestronglyMeasurable_of_countableAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicChartNorm.intrinsicHessianNorm_aestronglyMeasurable_of_countableAtlas

end AxiomCheck
