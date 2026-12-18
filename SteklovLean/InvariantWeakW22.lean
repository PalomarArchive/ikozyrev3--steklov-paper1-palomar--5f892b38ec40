module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.IntrinsicChartNorm

@[expose] public section

/-!
# Invariant genuinely weak weighted second-order carrier

This is the canonical successor of `GenuineWeakW22`.  It reuses that module's raw intrinsic
cotangent/Hessian representatives and weak chart semantics, but its finite first- and second-order
slots are the invariant scalar fibre norms.  Their measurability is derived from scalar chart
coefficients by `IntrinsicChartNorm`; no classically selected pointwise orthonormal frame is
asserted measurable.

The old carrier is retained for compatibility with compiled downstream modules.  New analytic
work should use this module.  No density, completion equivalence, or Laplace operator is claimed.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal Topology RealInnerProductSpace BigOperators

noncomputable section

namespace SteklovLean.InvariantWeakW22

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open SteklovLean.GenuineWeakW22
open SteklovLean.IntrinsicChartNorm
open SteklovLean.WeakCotangentRiemannian
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCorrectedHessianGluing
open SteklovLean.ChartLocalH2
open SteklovLean.ClosableManifold
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The actual model-coordinate domain of an intrinsic atlas patch.  Unlike the full chart
target, this is exactly where the local weak representative is required. -/
def WeakW22Atlas.modelPatch (A : WeakW22Atlas (M := M) I) (n : ℕ) : Set E :=
  extChartAt I (A.centres n) '' A.patch n

/-- Weak distributions are tested on the open interior of the model patch.
The raw fields and weighted graph norms still live on the whole manifold.
For full chart sources this is the honest Euclidean interior of the target,
so no test whose topological support touches the physical boundary is silently
assumed to satisfy an interior integration-by-parts identity. -/
def WeakW22Atlas.testDomain (A : WeakW22Atlas (M := M) I) (n : ℕ) : Set E :=
  interior (WeakW22Atlas.modelPatch I A n)

/-- The test domain is open even when the full chart has boundary. -/
theorem WeakW22Atlas.isOpen_testDomain (A : WeakW22Atlas (M := M) I) (n : ℕ) :
    IsOpen (WeakW22Atlas.testDomain I A n) := isOpen_interior

/-- Legacy weak witnesses on an entire model patch restrict to the test domain. -/
theorem WeakW22Atlas.testDomain_subset_modelPatch
    (A : WeakW22Atlas (M := M) I) (n : ℕ) :
    WeakW22Atlas.testDomain I A n ⊆ WeakW22Atlas.modelPatch I A n := interior_subset

/-- Raw second weak reading, kept distinct from the corrected intrinsic-Hessian coefficient. -/
def rawSecondChartReading {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A)
    (n : ℕ) (i j : Fin 2) (z : E) : ℝ :=
  u.rawSecondCoeff n i j ((extChartAt I (A.centres n)).symm z)

/-- Stored scalar first weak coefficient pulled back to the actual model patch.  This is the
quantity differentiated in the weak D2 contract; `gradient_chart_reading` separately identifies
it a.e. with the intrinsic cotangent field. -/
def gradientCoeffChartReading {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A)
    (n : ℕ) (i : Fin 2) (z : E) : ℝ :=
  u.gradientCoeff n i ((extChartAt I (A.centres n)).symm z)

@[simp] theorem gradientCoeffChartReading_zero (A : WeakW22Atlas (M := M) I)
    (n : ℕ) (i : Fin 2) :
    gradientCoeffChartReading I (0 : WeakW22Raw I A) n i = 0 := rfl

@[simp] theorem gradientCoeffChartReading_add {A : WeakW22Atlas (M := M) I}
    (u v : WeakW22Raw I A) (n : ℕ) (i : Fin 2) :
    gradientCoeffChartReading I (u + v) n i =
      gradientCoeffChartReading I u n i + gradientCoeffChartReading I v n i := rfl

@[simp] theorem gradientCoeffChartReading_smul {A : WeakW22Atlas (M := M) I}
    (c : ℝ) (u : WeakW22Raw I A) (n : ℕ) (i : Fin 2) :
    gradientCoeffChartReading I (c • u) n i =
      c • gradientCoeffChartReading I u n i := rfl

@[simp] theorem rawSecondChartReading_zero (A : WeakW22Atlas (M := M) I)
    (n : ℕ) (i j : Fin 2) :
    rawSecondChartReading I (0 : WeakW22Raw I A) n i j = 0 := rfl

@[simp] theorem rawSecondChartReading_add {A : WeakW22Atlas (M := M) I}
    (u v : WeakW22Raw I A) (n : ℕ) (i j : Fin 2) :
    rawSecondChartReading I (u + v) n i j =
      rawSecondChartReading I u n i j + rawSecondChartReading I v n i j := rfl

@[simp] theorem rawSecondChartReading_smul {A : WeakW22Atlas (M := M) I}
    (c : ℝ) (u : WeakW22Raw I A) (n : ℕ) (i j : Fin 2) :
    rawSecondChartReading I (c • u) n i j =
      c • rawSecondChartReading I u n i j := rfl

/-- Intrinsic scalar cotangent norm slot. -/
def invariantGradientNorm {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A) (p : M) : ℝ :=
  intrinsicCotangentNorm (I := I) u.gradient p

/-- Intrinsic scalar Hilbert--Schmidt Hessian norm slot. -/
def invariantHessianNorm (hE : Module.finrank ℝ E = 2)
    {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A) (p : M) : ℝ :=
  intrinsicHessianHilbertSchmidtNorm (I := I) hE u.hessian p

/-- The invariant cotangent scalar is exactly the norm of the old pointwise coordinate vector.
This identity is pointwise only and makes no measurability claim about that vector. -/
theorem invariantGradientNorm_eq_norm_gradientVector
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) :
    invariantGradientNorm I u p = ‖gradientVector I hE A u p‖ := by
  unfold invariantGradientNorm intrinsicCotangentNorm gradientVector
  rw [EuclideanSpace.norm_eq]
  let q := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  have hsum : (∑ i, (u.gradient p (q i)) ^ 2) = ‖u.gradient p‖ ^ 2 := by
    rw [← (InnerProductSpace.toDual ℝ (TangentSpace I p)).symm.norm_map (u.gradient p)]
    rw [← q.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [InnerProductSpace.toDual_symm_apply]
  change ‖u.gradient p‖ = Real.sqrt (∑ i, |u.gradient p (q i)| ^ 2)
  simp_rw [sq_abs]
  rw [hsum]
  exact (Real.sqrt_sq (x := ‖u.gradient p‖) (norm_nonneg (u.gradient p))).symm

/-- The invariant Hessian scalar is exactly the norm of the old pointwise coefficient vector.
Again, the vector is used only for pointwise algebra. -/
theorem invariantHessianNorm_eq_norm_hessianVector
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) :
    invariantHessianNorm I hE u p = ‖hessianVector I hE A u p‖ := by
  unfold invariantHessianNorm intrinsicHessianHilbertSchmidtNorm hessianVector
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type]

@[simp] theorem invariantGradientNorm_zero
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    invariantGradientNorm I (0 : WeakW22Raw I A) = 0 := by
  funext p
  rw [invariantGradientNorm_eq_norm_gradientVector I hE A, gradientVector_zero]
  simp

@[simp] theorem invariantHessianNorm_zero
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    invariantHessianNorm I hE (0 : WeakW22Raw I A) = 0 := by
  funext p
  rw [invariantHessianNorm_eq_norm_hessianVector I hE A, hessianVector_zero]
  simp

theorem invariantGradientNorm_add_le
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) (p : M) :
    invariantGradientNorm I (u + v) p ≤
      invariantGradientNorm I u p + invariantGradientNorm I v p := by
  simp_rw [invariantGradientNorm_eq_norm_gradientVector I hE A]
  rw [gradientVector_add]
  exact norm_add_le _ _

theorem invariantHessianNorm_add_le
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) (p : M) :
    invariantHessianNorm I hE (u + v) p ≤
      invariantHessianNorm I hE u p + invariantHessianNorm I hE v p := by
  simp_rw [invariantHessianNorm_eq_norm_hessianVector I hE A]
  rw [hessianVector_add]
  exact norm_add_le _ _

@[simp] theorem invariantGradientNorm_smul
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (c : ℝ) (u : WeakW22Raw I A) :
    invariantGradientNorm I (c • u) = fun p ↦ |c| * invariantGradientNorm I u p := by
  funext p
  simp_rw [invariantGradientNorm_eq_norm_gradientVector I hE A]
  rw [gradientVector_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

@[simp] theorem invariantHessianNorm_smul
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (c : ℝ) (u : WeakW22Raw I A) :
    invariantHessianNorm I hE (c • u) = fun p ↦ |c| * invariantHessianNorm I hE u p := by
  funext p
  simp_rw [invariantHessianNorm_eq_norm_hessianVector I hE A]
  rw [hessianVector_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

theorem invariantGradientNorm_nonneg {A : WeakW22Atlas (M := M) I}
    (u : WeakW22Raw I A) (p : M) : 0 ≤ invariantGradientNorm I u p :=
  by exact norm_nonneg (u.gradient p)

theorem invariantHessianNorm_nonneg (hE : Module.finrank ℝ E = 2)
    {A : WeakW22Atlas (M := M) I} (u : WeakW22Raw I A) (p : M) :
    0 ≤ invariantHessianNorm I hE u p := Real.sqrt_nonneg _

/-- Route-A global scalar measurability transferred from intrinsic area to the first weighted
measure. -/
theorem invariantGradientNorm_aestronglyMeasurable
    (rho : M → ℝ) (delta : ℝ) (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      ((riemannianMeasure (M := M) I μ b).restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p) :
    AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) := by
  have hbase := intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas I b
    (riemannianMeasure (M := M) I μ b) A u hcoeff hread
  exact hbase.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Route-A global scalar measurability transferred from intrinsic area to the second weighted
measure. -/
theorem invariantHessianNorm_aestronglyMeasurable
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      ((riemannianMeasure (M := M) I μ b).restrict (A.patch n)))
    (hread : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p) :
    AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta) := by
  have hbase := intrinsicHessianNorm_aestronglyMeasurable_of_countableAtlas I b
    (riemannianMeasure (M := M) I μ b) A hE u hcoeff hread
  exact hbase.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Weak semantics with invariant finite weighted slots on the full manifold.
Distributional identities use the open model test domain; local coefficient
measurability and intrinsic chart readings use the full weighted patch. Corrected
Hessian coefficients are distinct from raw second derivatives. The actual
connection equation is additionally imposed by `LeviCompatibleWeakW22`. -/
structure InvariantWeakW22Data (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) : Prop where
  gradient_coeff_measurable : ∀ n i,
    AEStronglyMeasurable (u.gradientCoeff n i)
      ((MS.mu1 I μ b rho delta).restrict (A.patch n))
  hessian_coeff_measurable : ∀ n i j,
    AEStronglyMeasurable (u.hessianCoeff n i j)
      ((MS.mu2 I μ b rho delta).restrict (A.patch n))
  gradient_chart_reading : ∀ n,
    ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p
  hessian_chart_reading : ∀ n,
    ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (A.patch n),
      u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p
  hessian_symmetric : ∀ p v w, u.hessian p v w = u.hessian p w v
  weak_reading : ∀ n i j,
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i)
      (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n)
  value_mem : MemLp u.fn 2 (MS.mu0 I μ b rho delta)
  gradient_mem : MemLp (invariantGradientNorm I u) 2 (MS.mu1 I μ b rho delta)
  hessian_mem : MemLp (invariantHessianNorm I hE u) 2 (MS.mu2 I μ b rho delta)

/-- The scalar function determines both stored raw weak derivatives on every
open test domain. Global weighted representative uniqueness additionally needs
the atlas/measure transfer and the induced connection equation. -/
theorem InvariantWeakW22Data.rawDerivatives_eq_ae_of_fn_eq
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u v : WeakW22Raw I A}
    (hu : InvariantWeakW22Data I μ b rho delta hE A u)
    (hv : InvariantWeakW22Data I μ b rho delta hE A v)
    (hfn : u.fn = v.fn) (n : ℕ) (i j : Fin 2) :
    (∀ᵐ z ∂μ, z ∈ WeakW22Atlas.testDomain I A n →
      gradientCoeffChartReading I u n i z = gradientCoeffChartReading I v n i z) ∧
    (∀ᵐ z ∂μ, z ∈ WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I u n i j z = rawSecondChartReading I v n i j z) := by
  have hvn := hv.weak_reading n i j
  rw [← hfn] at hvn
  exact (hu.weak_reading n i j).unique_on (WeakW22Atlas.isOpen_testDomain I A n) hvn

theorem InvariantWeakW22Data.gradient_measurable {rho : M → ℝ} {delta : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    {u : WeakW22Raw I A} (hu : InvariantWeakW22Data I μ b rho delta hE A u) :
    AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) :=
  hu.gradient_mem.aestronglyMeasurable

theorem InvariantWeakW22Data.hessian_measurable {rho : M → ℝ} {delta : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    {u : WeakW22Raw I A} (hu : InvariantWeakW22Data I μ b rho delta hE A u) :
    AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta) :=
  hu.hessian_mem.aestronglyMeasurable

theorem InvariantWeakW22Data.zero (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    InvariantWeakW22Data I μ b rho delta hE A (0 : WeakW22Raw I A) := by
  refine ⟨fun _ _ ↦ aestronglyMeasurable_zero,
    fun _ _ _ ↦ aestronglyMeasurable_zero, ?_, ?_, ?_, ?_, MemLp.zero, ?_, ?_⟩
  · intro n
    filter_upwards [] with p
    exact localCotangentField_zero I b (A.centres n) p |>.symm
  · intro n
    filter_upwards [] with p
    exact localCovariant2Field_zero I b (A.centres n) p |>.symm
  · intros
    simp
  · intro n i j
    have hw : HasWeakSecondLineDerivAt μ (fun _ : E ↦ (0 : ℝ))
        (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : ℝ)) (b i) (b j) :=
      ⟨hasWeakLineDerivAt_const (μ := μ) 0 (b i),
        hasWeakLineDerivAt_const (μ := μ) 0 (b j)⟩
    rw [WeakW22Raw.fn_zero, SteklovLean.ChartBridge.chartRep_zero,
      gradientCoeffChartReading_zero, rawSecondChartReading_zero]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ (fun _ : E ↦ (0 : ℝ))
      (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : ℝ)) (b i) (b j)
      (WeakW22Atlas.testDomain I A n)
    exact hw.toOnLocallyL2 (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
      (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
      (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
  · rw [invariantGradientNorm_zero I hE A]
    exact MemLp.zero
  · rw [invariantHessianNorm_zero I hE A]
    exact MemLp.zero

theorem InvariantWeakW22Data.add {rho : M → ℝ} {delta : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    {u v : WeakW22Raw I A} (hu : InvariantWeakW22Data I μ b rho delta hE A u)
    (hv : InvariantWeakW22Data I μ b rho delta hE A v) :
    InvariantWeakW22Data I μ b rho delta hE A (u + v) := by
  have hgcoeff : ∀ n i, AEStronglyMeasurable ((u + v).gradientCoeff n i)
      ((MS.mu1 I μ b rho delta).restrict (A.patch n)) :=
    fun n i ↦ (hu.gradient_coeff_measurable n i).add (hv.gradient_coeff_measurable n i)
  have hhcoeff : ∀ n i j, AEStronglyMeasurable ((u + v).hessianCoeff n i j)
      ((MS.mu2 I μ b rho delta).restrict (A.patch n)) :=
    fun n i j ↦ (hu.hessian_coeff_measurable n i j).add
      (hv.hessian_coeff_measurable n i j)
  have hgread : ∀ n, ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (A.patch n),
      (u + v).gradient p = localCotangentField I b (A.centres n)
        ((u + v).gradientCoeff n) p := by
    intro n
    filter_upwards [hu.gradient_chart_reading n, hv.gradient_chart_reading n] with p hp hq
    rw [WeakW22Raw.gradient_add, Pi.add_apply, hp, hq]
    simpa only [WeakW22Raw.gradientCoeff_add, Pi.add_apply] using
      (localCotangentField_add I b (A.centres n) p
        (u.gradientCoeff n) (v.gradientCoeff n)).symm
  have hhread : ∀ n, ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (A.patch n),
      (u + v).hessian p = localCovariant2Field I b (A.centres n)
        ((u + v).hessianCoeff n) p := by
    intro n
    filter_upwards [hu.hessian_chart_reading n, hv.hessian_chart_reading n] with p hp hq
    rw [WeakW22Raw.hessian_add, Pi.add_apply, hp, hq]
    simpa only [WeakW22Raw.hessianCoeff_add, Pi.add_apply] using
      (localCovariant2Field_add I b (A.centres n) p
        (u.hessianCoeff n) (v.hessianCoeff n)).symm
  refine ⟨hgcoeff, hhcoeff, hgread, hhread, ?_, ?_, hu.value_mem.add hv.value_mem, ?_, ?_⟩
  · intro p x y
    simp only [WeakW22Raw.hessian_add, Pi.add_apply, add_apply]
    rw [hu.hessian_symmetric p x y, hv.hessian_symmetric p x y]
  · intro n i j
    rw [WeakW22Raw.fn_add, SteklovLean.ChartBridge.chartRep_add,
      gradientCoeffChartReading_add, rawSecondChartReading_add]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ
      (fun x ↦ chartRep I (A.centres n) u.fn x + chartRep I (A.centres n) v.fn x)
      (fun x ↦ gradientCoeffChartReading I u n i x + gradientCoeffChartReading I v n i x)
      (fun x ↦ rawSecondChartReading I u n i j x + rawSecondChartReading I v n i j x)
      (b i) (b j) (WeakW22Atlas.testDomain I A n)
    exact (hu.weak_reading n i j).add (hv.weak_reading n i j)
  · apply MemLp.of_le (hu.gradient_mem.add hv.gradient_mem)
      (intrinsicCotangentNorm_aestronglyMeasurable_of_countableAtlas I b
        (MS.mu1 I μ b rho delta) A (u + v) hgcoeff hgread)
    filter_upwards [] with p
    change |invariantGradientNorm I (u + v) p| ≤
      ‖(invariantGradientNorm I u + invariantGradientNorm I v) p‖
    rw [Real.norm_eq_abs, abs_of_nonneg (invariantGradientNorm_nonneg I (u + v) p)]
    rw [Pi.add_apply,
      abs_of_nonneg (add_nonneg (invariantGradientNorm_nonneg I u p)
        (invariantGradientNorm_nonneg I v p))]
    exact invariantGradientNorm_add_le I hE A u v p
  · apply MemLp.of_le (hu.hessian_mem.add hv.hessian_mem)
      (intrinsicHessianNorm_aestronglyMeasurable_of_countableAtlas I b
        (MS.mu2 I μ b rho delta) A hE (u + v) hhcoeff hhread)
    filter_upwards [] with p
    change |invariantHessianNorm I hE (u + v) p| ≤
      ‖(invariantHessianNorm I hE u + invariantHessianNorm I hE v) p‖
    rw [Real.norm_eq_abs, abs_of_nonneg (invariantHessianNorm_nonneg I hE (u + v) p)]
    rw [Pi.add_apply,
      abs_of_nonneg (add_nonneg (invariantHessianNorm_nonneg I hE u p)
        (invariantHessianNorm_nonneg I hE v p))]
    exact invariantHessianNorm_add_le I hE A u v p

theorem InvariantWeakW22Data.smul {rho : M → ℝ} {delta : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    (c : ℝ) {u : WeakW22Raw I A} (hu : InvariantWeakW22Data I μ b rho delta hE A u) :
    InvariantWeakW22Data I μ b rho delta hE A (c • u) := by
  refine ⟨fun n i ↦ (hu.gradient_coeff_measurable n i).const_smul c,
    fun n i j ↦ (hu.hessian_coeff_measurable n i j).const_smul c, ?_, ?_, ?_, ?_,
    hu.value_mem.const_smul c, ?_, ?_⟩
  · intro n
    filter_upwards [hu.gradient_chart_reading n] with p hp
    rw [WeakW22Raw.gradient_smul, Pi.smul_apply, hp]
    simpa only [WeakW22Raw.gradientCoeff_smul, Pi.smul_apply] using
      (localCotangentField_smul I b (A.centres n) p c (u.gradientCoeff n)).symm
  · intro n
    filter_upwards [hu.hessian_chart_reading n] with p hp
    rw [WeakW22Raw.hessian_smul, Pi.smul_apply, hp]
    simpa only [WeakW22Raw.hessianCoeff_smul, Pi.smul_apply] using
      (localCovariant2Field_smul I b (A.centres n) p c (u.hessianCoeff n)).symm
  · intro p x y
    simp only [WeakW22Raw.hessian_smul, Pi.smul_apply, smul_apply]
    rw [hu.hessian_symmetric p x y]
  · intro n i j
    rw [WeakW22Raw.fn_smul, SteklovLean.ChartBridge.chartRep_smul,
      gradientCoeffChartReading_smul, rawSecondChartReading_smul]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ
      (fun x ↦ c * chartRep I (A.centres n) u.fn x)
      (fun x ↦ c * gradientCoeffChartReading I u n i x)
      (fun x ↦ c * rawSecondChartReading I u n i j x)
      (b i) (b j) (WeakW22Atlas.testDomain I A n)
    exact (hu.weak_reading n i j).const_smul c
  · rw [invariantGradientNorm_smul I hE A]
    convert hu.gradient_mem.const_smul |c| using 1 <;>
      ext p <;> simp [Pi.smul_apply]
  · rw [invariantHessianNorm_smul I hE A]
    convert hu.hessian_mem.const_smul |c| using 1 <;>
      ext p <;> simp [Pi.smul_apply]

/-! ## The canonical invariant carrier and its separated completion -/

/-- The linear subspace of raw representatives satisfying the invariant weak semantics. -/
def invariantWeakW22Submodule (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Submodule ℝ (WeakW22Raw I A) where
  carrier := InvariantWeakW22Data I μ b rho δ hE A
  zero_mem' := InvariantWeakW22Data.zero I μ b rho δ hE A
  add_mem' := InvariantWeakW22Data.add I μ b
  smul_mem' := fun c _ hu ↦ InvariantWeakW22Data.smul I μ b c hu

/-- Genuine weak `W^{2,2}` representatives whose finite derivative slots are the invariant
scalar cotangent and Hilbert--Schmidt norms.  Unlike `GenuineWeakW22T`, this carrier does not
make a measurable choice of orthonormal frame. -/
def InvariantWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :=
  ↥(invariantWeakW22Submodule I μ b rho δ hE A)

namespace InvariantWeakW22T

instance instAddCommGroup {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} : AddCommGroup (InvariantWeakW22T I μ b rho δ hE A) :=
  inferInstanceAs (AddCommGroup ↥(invariantWeakW22Submodule I μ b rho δ hE A))

instance instModule {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} : Module ℝ (InvariantWeakW22T I μ b rho δ hE A) :=
  inferInstanceAs (Module ℝ ↥(invariantWeakW22Submodule I μ b rho δ hE A))

def raw {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    WeakW22Raw I A := u.1

theorem data {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    InvariantWeakW22Data I μ b rho δ hE A (raw I μ b u) := u.2

@[simp] theorem raw_zero {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} :
    raw I μ b (0 : InvariantWeakW22T I μ b rho δ hE A) = 0 := rfl

@[simp] theorem raw_add {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u v : InvariantWeakW22T I μ b rho δ hE A) :
    raw I μ b (u + v) = raw I μ b u + raw I μ b v := rfl

@[simp] theorem raw_neg {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : InvariantWeakW22T I μ b rho δ hE A) :
    raw I μ b (-u) = -raw I μ b u := rfl

@[simp] theorem raw_smul {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (c : ℝ)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    raw I μ b (c • u) = c • raw I μ b u := rfl

end InvariantWeakW22T

open SteklovLean.GenuineWeakW22 (weakLpTerm weakLpTerm_nonneg weakLpTerm_add_le
  weakLpTerm_neg weakLpTerm_smul weakLpTerm_eq_zero_iff)

/-- A scalar `L²` term satisfying a pointwise triangle inequality is bounded by the sum of
the two input terms.  This is the analytic bridge needed because invariant norms are
subadditive rather than literally additive functions. -/
theorem weakLpTerm_le_add_of_pointwise {f g h : M → ℝ} {ν : Measure M}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p) (hh0 : ∀ p, 0 ≤ h p)
    (htri : ∀ p, h p ≤ f p + g p) (hm : AEStronglyMeasurable h ν) :
    weakLpTerm h ν ≤ weakLpTerm f ν + weakLpTerm g ν := by
  have hfg : MemLp (f + g) 2 ν := hf.add hg
  have hmono : eLpNorm h 2 ν ≤ eLpNorm (f + g) 2 ν :=
    MeasureTheory.eLpNorm_mono_ae hm (Filter.Eventually.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hh0 p), Pi.add_apply,
        abs_of_nonneg (add_nonneg (hf0 p) (hg0 p))] using htri p)
  calc
    weakLpTerm h ν ≤ weakLpTerm (f + g) ν := ENNReal.toReal_mono hfg.eLpNorm_ne_top hmono
    _ ≤ weakLpTerm f ν + weakLpTerm g ν := weakLpTerm_add_le hf hg

@[simp] theorem invariantGradientNorm_neg
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) :
    invariantGradientNorm I (-u) = invariantGradientNorm I u := by
  rw [show -u = (-1 : ℝ) • u by simp, invariantGradientNorm_smul I hE A]
  norm_num

@[simp] theorem invariantHessianNorm_neg
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) :
    invariantHessianNorm I hE (-u) = invariantHessianNorm I hE u := by
  rw [show -u = (-1 : ℝ) • u by simp, invariantHessianNorm_smul I hE A]
  norm_num

/-- The exact invariant three-slot graph functional. -/
def invariantWeakW22GraphNorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) : ℝ :=
  let r := InvariantWeakW22T.raw I μ b u
  weakLpTerm r.fn (MS.mu0 I μ b rho δ) +
    weakLpTerm (invariantGradientNorm I r) (MS.mu1 I μ b rho δ) +
    weakLpTerm (invariantHessianNorm I hE r) (MS.mu2 I μ b rho δ)

/-- The invariant graph functional is an additive-group seminorm. -/
def invariantWeakW22Seminorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    AddGroupSeminorm (InvariantWeakW22T I μ b rho δ hE A) where
  toFun := invariantWeakW22GraphNorm I μ b rho δ hE A
  map_zero' := by
    rw [invariantWeakW22GraphNorm]
    simp [invariantGradientNorm_zero I hE A, invariantHessianNorm_zero I hE A,
      weakLpTerm]
  add_le' u v := by
    have hv0 := weakLpTerm_add_le
      (InvariantWeakW22T.data I μ b u).value_mem
      (InvariantWeakW22T.data I μ b v).value_mem
    have hv1 := weakLpTerm_le_add_of_pointwise
      (InvariantWeakW22T.data I μ b u).gradient_mem
      (InvariantWeakW22T.data I μ b v).gradient_mem
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b u))
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b v))
      (invariantGradientNorm_nonneg I
        (InvariantWeakW22T.raw I μ b u + InvariantWeakW22T.raw I μ b v))
      (invariantGradientNorm_add_le I hE A (InvariantWeakW22T.raw I μ b u)
        (InvariantWeakW22T.raw I μ b v))
      (InvariantWeakW22T.data I μ b (u + v)).gradient_mem.aestronglyMeasurable
    have hv2 := weakLpTerm_le_add_of_pointwise
      (InvariantWeakW22T.data I μ b u).hessian_mem
      (InvariantWeakW22T.data I μ b v).hessian_mem
      (invariantHessianNorm_nonneg I hE (InvariantWeakW22T.raw I μ b u))
      (invariantHessianNorm_nonneg I hE (InvariantWeakW22T.raw I μ b v))
      (invariantHessianNorm_nonneg I hE
        (InvariantWeakW22T.raw I μ b u + InvariantWeakW22T.raw I μ b v))
      (invariantHessianNorm_add_le I hE A (InvariantWeakW22T.raw I μ b u)
        (InvariantWeakW22T.raw I μ b v))
      (InvariantWeakW22T.data I μ b (u + v)).hessian_mem.aestronglyMeasurable
    simp only [invariantWeakW22GraphNorm, InvariantWeakW22T.raw_add,
      WeakW22Raw.fn_add]
    linarith
  neg' u := by
    rw [invariantWeakW22GraphNorm, invariantWeakW22GraphNorm]
    simp [InvariantWeakW22T.raw_neg, invariantGradientNorm_neg I hE A,
      invariantHessianNorm_neg I hE A, weakLpTerm_neg]

instance instSeminormedInvariantWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    SeminormedAddCommGroup (InvariantWeakW22T I μ b rho δ hE A) :=
  (invariantWeakW22Seminorm I μ b rho δ hE A).toSeminormedAddCommGroup

theorem norm_invariantWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖u‖ = invariantWeakW22GraphNorm I μ b rho δ hE A u := rfl

instance instNormedSpaceInvariantWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    NormedSpace ℝ (InvariantWeakW22T I μ b rho δ hE A) := {
  InvariantWeakW22T.instModule (I := I) (μ := μ) (b := b) with
  norm_smul_le c u := by
    rw [norm_invariantWeakW22T, norm_invariantWeakW22T]
    apply le_of_eq
    rw [invariantWeakW22GraphNorm, invariantWeakW22GraphNorm,
      InvariantWeakW22T.raw_smul, WeakW22Raw.fn_smul,
      invariantGradientNorm_smul I hE A, invariantHessianNorm_smul I hE A]
    simp only [weakLpTerm_smul, Real.norm_eq_abs]
    change |c| * weakLpTerm (InvariantWeakW22T.raw I μ b u).fn _ +
        weakLpTerm (|c| • invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)) _ +
        weakLpTerm (|c| • invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u)) _ = _
    rw [weakLpTerm_smul, weakLpTerm_smul]
    simp only [abs_of_nonneg (abs_nonneg c)]
    ring
}

/-- Exact almost-everywhere kernel of the invariant graph seminorm. -/
theorem norm_eq_zero_iff_invariant_slots_ae (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖u‖ = 0 ↔
      (InvariantWeakW22T.raw I μ b u).fn =ᵐ[MS.mu0 I μ b rho δ] 0 ∧
      invariantGradientNorm I (InvariantWeakW22T.raw I μ b u) =ᵐ[MS.mu1 I μ b rho δ] 0 ∧
      invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u) =ᵐ[MS.mu2 I μ b rho δ] 0 := by
  rw [norm_invariantWeakW22T]
  let a := weakLpTerm (InvariantWeakW22T.raw I μ b u).fn (MS.mu0 I μ b rho δ)
  let g := weakLpTerm (invariantGradientNorm I (InvariantWeakW22T.raw I μ b u))
    (MS.mu1 I μ b rho δ)
  let h := weakLpTerm (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u))
    (MS.mu2 I μ b rho δ)
  have ha : 0 ≤ a := weakLpTerm_nonneg _ _
  have hg : 0 ≤ g := weakLpTerm_nonneg _ _
  have hh : 0 ≤ h := weakLpTerm_nonneg _ _
  have hsum : a + g + h = 0 ↔ a = 0 ∧ g = 0 ∧ h = 0 := by
    constructor
    · intro hz
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨ha0, hg0, hh0⟩
      rw [ha0, hg0, hh0]
      norm_num
  change a + g + h = 0 ↔ _
  rw [hsum]
  exact and_congr
    (weakLpTerm_eq_zero_iff (InvariantWeakW22T.data I μ b u).value_mem)
    (and_congr
      (weakLpTerm_eq_zero_iff (InvariantWeakW22T.data I μ b u).gradient_mem)
      (weakLpTerm_eq_zero_iff (InvariantWeakW22T.data I μ b u).hessian_mem))

/-- Separated completion of the invariant weak three-slot carrier.  No density or
surjectivity claim is made. -/
abbrev InvariantWeakW22Completion (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :=
  UniformSpace.Completion (InvariantWeakW22T I μ b rho δ hE A)

/-- **Nontriviality of the completion is exactly the existence of a positive-seminorm element.**

The base carrier `InvariantWeakW22T` is only *seminormed* (`norm_eq_zero_iff_invariant_slots_ae`:
`‖u‖ = 0` iff the value, gradient and Hessian slots all vanish almost everywhere — not iff
`u = 0`).  Its separated completion is therefore the zero space unless some representative has a
slot that is not almost-everywhere zero.  This lemma discharges exactly that reduction: a single
element of nonzero graph seminorm makes the completion `Nontrivial`, because the completion
embedding is norm-preserving (`UniformSpace.Completion.norm_coe`).

This is a *reduction*, not a nonvacuity claim: the hypothesis `∃ u, ‖u‖ ≠ 0` is the genuine
remaining obligation.  For a degenerate instantiation (`M` empty, or a weight `ρ, δ` under which
every finite-slot invariant representative is almost-everywhere zero) the hypothesis is false and
the completion really is `{0}`.  No such element is constructed anywhere in this development for an
abstract manifold, so `InvariantWeakW22Completion` is *not* established nonzero unconditionally. -/
theorem invariantWeakW22Completion_nontrivial_of_exists_norm_ne_zero
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (h : ∃ u : InvariantWeakW22T I μ b rho δ hE A, ‖u‖ ≠ 0) :
    Nontrivial (InvariantWeakW22Completion I μ b rho δ hE A) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(↑u : InvariantWeakW22Completion I μ b rho δ hE A), 0, ?_⟩
  intro hcontra
  apply hu
  have hnc : ‖(↑u : InvariantWeakW22Completion I μ b rho δ hE A)‖ = ‖u‖ :=
    UniformSpace.Completion.norm_coe u
  rw [hcontra, norm_zero] at hnc
  exact hnc.symm

/-- Equivalent slot-level phrasing of the completion's nontriviality obligation: it suffices to
exhibit one finite-slot invariant representative whose value, gradient, or Hessian slot is not
almost-everywhere zero.  This is the exact analytic content that a concrete immersion would have
to supply. -/
theorem invariantWeakW22Completion_nontrivial_of_slot_not_ae_zero
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A)
    (h : ¬ ((InvariantWeakW22T.raw I μ b u).fn =ᵐ[MS.mu0 I μ b rho δ] 0 ∧
      invariantGradientNorm I (InvariantWeakW22T.raw I μ b u) =ᵐ[MS.mu1 I μ b rho δ] 0 ∧
      invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u) =ᵐ[MS.mu2 I μ b rho δ] 0)) :
    Nontrivial (InvariantWeakW22Completion I μ b rho δ hE A) :=
  invariantWeakW22Completion_nontrivial_of_exists_norm_ne_zero I μ b rho δ hE A
    ⟨u, fun hnorm ↦ h ((norm_eq_zero_iff_invariant_slots_ae I μ b rho δ hE A u).mp hnorm)⟩

/-- Representatives whose scalar component is classically `C²`. -/
def invariantSmoothRepresentativeSet (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Set (InvariantWeakW22T I μ b rho δ hE A) :=
  {u | ContMDiff I 𝓘(ℝ, ℝ) 2 (InvariantWeakW22T.raw I μ b u).fn}

/-- Algebraic smooth-generated core; deliberately not asserted dense. -/
def invariantWeakSmoothCore (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Submodule ℝ (InvariantWeakW22T I μ b rho δ hE A) :=
  Submodule.span ℝ (invariantSmoothRepresentativeSet I μ b rho δ hE A)

/-- Canonical inclusion of the smooth-generated core into the invariant carrier. -/
def invariantWeakSmoothCoreInclusion (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    invariantWeakSmoothCore I μ b rho δ hE A →ₗ[ℝ]
      InvariantWeakW22T I μ b rho δ hE A :=
  (invariantWeakSmoothCore I μ b rho δ hE A).subtype

/-- info: 'SteklovLean.InvariantWeakW22.WeakW22Atlas.testDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeakW22Atlas.testDomain

/-- info: 'SteklovLean.InvariantWeakW22.WeakW22Atlas.isOpen_testDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeakW22Atlas.isOpen_testDomain

/-- info: 'SteklovLean.InvariantWeakW22.WeakW22Atlas.testDomain_subset_modelPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeakW22Atlas.testDomain_subset_modelPatch

/-- info: 'SteklovLean.InvariantWeakW22.InvariantWeakW22Data.rawDerivatives_eq_ae_of_fn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms InvariantWeakW22Data.rawDerivatives_eq_ae_of_fn_eq

end SteklovLean.InvariantWeakW22

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22.InvariantWeakW22Data.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.InvariantWeakW22Data.add

/-- info: 'SteklovLean.InvariantWeakW22.invariantWeakW22Seminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.invariantWeakW22Seminorm

/-- info: 'SteklovLean.InvariantWeakW22.norm_eq_zero_iff_invariant_slots_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.norm_eq_zero_iff_invariant_slots_ae

/-- info: 'SteklovLean.InvariantWeakW22.InvariantWeakW22Completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.InvariantWeakW22Completion

/-- info: 'SteklovLean.InvariantWeakW22.invariantWeakSmoothCoreInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.invariantWeakSmoothCoreInclusion

/-- info: 'SteklovLean.InvariantWeakW22.invariantWeakW22Completion_nontrivial_of_exists_norm_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.invariantWeakW22Completion_nontrivial_of_exists_norm_ne_zero

/-- info: 'SteklovLean.InvariantWeakW22.invariantWeakW22Completion_nontrivial_of_slot_not_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22.invariantWeakW22Completion_nontrivial_of_slot_not_ae_zero

end AxiomCheck
