module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCotangentGluing
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
# A genuinely weak weighted second-order carrier

This file deliberately avoids `HasContGrad`, `grad_contMDiff`, and
`StrongHilbertSchmidtData`.  An element consists of a scalar representative, an intrinsic
cotangent field, and an intrinsic symmetric covariant two-tensor field.  Their coordinate
coefficients are measurable patchwise and the actual intrinsic fields have those readings
almost everywhere.  On every selected chart the actual frame readings are required to be the
compact-local first and second weak derivatives of the scalar representative.

The three weighted slots use the scalar, cotangent, and Hilbert--Schmidt tensor values.  The
resulting pre-carrier is seminormed because representatives are not quotiented by almost-everywhere
equality; its uniform completion performs the separated quotient.  No density or surjectivity
statement is included.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.GenuineWeakW22

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open SteklovLean.ChartLocalH2
open SteklovLean.SecondOrderPre
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCotangentTransition
open SteklovLean.WeakDeriv
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A fixed countable atlas interface for weak bundle representatives.  The patches are genuine
measurable subsets of their selected chart sources and cover the whole manifold. -/
structure WeakW22Atlas where
  centres : ℕ → M
  patch : ℕ → Set M
  patch_measurable : ∀ n, MeasurableSet (patch n)
  patch_subset_source : ∀ n, patch n ⊆ (extChartAt I (centres n)).source
  cover : ∀ p, ∃ n, p ∈ patch n

/-- Reconstruct a model bilinear form from its readings on a finite basis. -/
def basisCovariant2 (a : Fin 2 → Fin 2 → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ContinuousLinearMap.smulRight
    (LinearMap.toContinuousLinearMap (b.coord i)) (basisCovector b (a i))

@[simp] theorem basisCovariant2_apply (a : Fin 2 → Fin 2 → ℝ) (v w : E) :
    basisCovariant2 b a v w =
      ∑ i, b.coord i v * ∑ j, a i j * b.coord j w := by
  simp [basisCovariant2, basisCovector_apply]

/-- Write a model bilinear form as an intrinsic covariant two-tensor in the chart centred at
`c`.  Both arguments are converted to that chart before evaluation. -/
def chartCovariant2 (c p : M) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let L : TangentSpace I p →L[ℝ] E :=
    ((tangentCoordChange I p c p).comp
      (tangentModelEquiv (I := I) p).toContinuousLinearMap)
  let post : (E →L[ℝ] ℝ) →L[ℝ] (TangentSpace I p →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (TangentSpace I p) E ℝ).flip L
  post.comp (A.comp L)

/-- The intrinsic tensor reconstructed from scalar basis coefficients on one patch. -/
def localCovariant2Field (c : M) (coeff : Fin 2 → Fin 2 → M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  chartCovariant2 I c p (basisCovariant2 b (fun i j ↦ coeff i j p))

/-- Pointwise raw representatives.  Measurability, weak semantics, symmetry, and finite weighted
slots are imposed by `GenuineWeakW22Data` below, not hidden in this algebraic carrier. -/
@[ext]
structure WeakW22Raw (A : WeakW22Atlas (M := M) I) where
  fn : M → ℝ
  gradient : ∀ p : M, TangentSpace I p →L[ℝ] ℝ
  hessian : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  gradientCoeff : ℕ → Fin 2 → M → ℝ
  /-- Raw second weak derivatives of `gradientCoeff`.  The legacy carrier leaves this equal to
  `hessianCoeff`; the invariant carrier separates it from the corrected tensor readings. -/
  rawSecondCoeff : ℕ → Fin 2 → Fin 2 → M → ℝ
  hessianCoeff : ℕ → Fin 2 → Fin 2 → M → ℝ

namespace WeakW22Raw

instance (A : WeakW22Atlas (M := M) I) : Zero (WeakW22Raw I A) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance (A : WeakW22Atlas (M := M) I) : Add (WeakW22Raw I A) :=
  ⟨fun u v ↦ ⟨u.fn + v.fn, u.gradient + v.gradient, u.hessian + v.hessian,
    u.gradientCoeff + v.gradientCoeff, u.rawSecondCoeff + v.rawSecondCoeff,
    u.hessianCoeff + v.hessianCoeff⟩⟩

instance (A : WeakW22Atlas (M := M) I) : Neg (WeakW22Raw I A) :=
  ⟨fun u ↦ ⟨-u.fn, -u.gradient, -u.hessian, -u.gradientCoeff,
    -u.rawSecondCoeff, -u.hessianCoeff⟩⟩

instance (A : WeakW22Atlas (M := M) I) : SMul ℝ (WeakW22Raw I A) :=
  ⟨fun c u ↦ ⟨c • u.fn, c • u.gradient, c • u.hessian,
    c • u.gradientCoeff, c • u.rawSecondCoeff, c • u.hessianCoeff⟩⟩

@[simp] theorem fn_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).fn = 0 := rfl
@[simp] theorem gradient_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).gradient = 0 := rfl
@[simp] theorem hessian_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).hessian = 0 := rfl
@[simp] theorem gradientCoeff_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).gradientCoeff = 0 := rfl
@[simp] theorem hessianCoeff_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).hessianCoeff = 0 := rfl
@[simp] theorem rawSecondCoeff_zero (A : WeakW22Atlas (M := M) I) :
    (0 : WeakW22Raw I A).rawSecondCoeff = 0 := rfl

@[simp] theorem fn_add (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    (u + v).fn = u.fn + v.fn := rfl
@[simp] theorem gradient_add (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    (u + v).gradient = u.gradient + v.gradient := rfl
@[simp] theorem hessian_add (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    (u + v).hessian = u.hessian + v.hessian := rfl
@[simp] theorem gradientCoeff_add (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    (u + v).gradientCoeff = u.gradientCoeff + v.gradientCoeff := rfl
@[simp] theorem hessianCoeff_add (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    (u + v).hessianCoeff = u.hessianCoeff + v.hessianCoeff := rfl
@[simp] theorem rawSecondCoeff_add (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) :
    (u + v).rawSecondCoeff = u.rawSecondCoeff + v.rawSecondCoeff := rfl

@[simp] theorem fn_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).fn = -u.fn := rfl
@[simp] theorem gradient_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).gradient = -u.gradient := rfl
@[simp] theorem hessian_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).hessian = -u.hessian := rfl
@[simp] theorem gradientCoeff_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).gradientCoeff = -u.gradientCoeff := rfl
@[simp] theorem hessianCoeff_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).hessianCoeff = -u.hessianCoeff := rfl
@[simp] theorem rawSecondCoeff_neg (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    (-u).rawSecondCoeff = -u.rawSecondCoeff := rfl

@[simp] theorem fn_smul (A : WeakW22Atlas (M := M) I) (c : ℝ) (u : WeakW22Raw I A) :
    (c • u).fn = c • u.fn := rfl
@[simp] theorem gradient_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) : (c • u).gradient = c • u.gradient := rfl
@[simp] theorem hessian_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) : (c • u).hessian = c • u.hessian := rfl
@[simp] theorem gradientCoeff_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) : (c • u).gradientCoeff = c • u.gradientCoeff := rfl
@[simp] theorem hessianCoeff_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) : (c • u).hessianCoeff = c • u.hessianCoeff := rfl
@[simp] theorem rawSecondCoeff_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) : (c • u).rawSecondCoeff = c • u.rawSecondCoeff := rfl

instance (A : WeakW22Atlas (M := M) I) : AddCommGroup (WeakW22Raw I A) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (A : WeakW22Atlas (M := M) I) : Module ℝ (WeakW22Raw I A) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul] <;> ring
  smul_add _ _ _ := by ext <;> simp [smul_add] <;> ring
  add_smul _ _ _ := by ext <;> simp [add_smul] <;> ring
  zero_smul _ := by ext <;> simp
  smul_zero _ := by ext <;> simp

end WeakW22Raw

/-- The actual chart reading of the intrinsic weak cotangent field. -/
def gradientChartReading (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (i : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I (A.centres n)).symm z
  u.gradient p (SteklovLean.chartFrameFib I (A.centres n) p (b i))

/-- The actual chart reading of the intrinsic weak covariant Hessian. -/
def hessianChartReading (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (n : ℕ) (i j : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I (A.centres n)).symm z
  u.hessian p (SteklovLean.chartFrameFib I (A.centres n) p (b i))
    (SteklovLean.chartFrameFib I (A.centres n) p (b j))

@[simp] theorem gradientChartReading_zero (A : WeakW22Atlas (M := M) I) (n : ℕ)
    (i : Fin 2) : gradientChartReading I b A (0 : WeakW22Raw I A) n i = 0 := by
  ext z
  rfl

@[simp] theorem gradientChartReading_add (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) (n : ℕ) (i : Fin 2) :
    gradientChartReading I b A (u + v) n i =
      gradientChartReading I b A u n i + gradientChartReading I b A v n i := by
  ext z
  rfl

@[simp] theorem gradientChartReading_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) (n : ℕ) (i : Fin 2) :
    gradientChartReading I b A (c • u) n i = c • gradientChartReading I b A u n i := by
  ext z
  rfl

@[simp] theorem hessianChartReading_zero (A : WeakW22Atlas (M := M) I) (n : ℕ)
    (i j : Fin 2) : hessianChartReading I b A (0 : WeakW22Raw I A) n i j = 0 := by
  ext z
  rfl

@[simp] theorem hessianChartReading_add (A : WeakW22Atlas (M := M) I)
    (u v : WeakW22Raw I A) (n : ℕ) (i j : Fin 2) :
    hessianChartReading I b A (u + v) n i j =
      hessianChartReading I b A u n i j + hessianChartReading I b A v n i j := by
  ext z
  rfl

@[simp] theorem hessianChartReading_smul (A : WeakW22Atlas (M := M) I) (c : ℝ)
    (u : WeakW22Raw I A) (n : ℕ) (i j : Fin 2) :
    hessianChartReading I b A (c • u) n i j = c • hessianChartReading I b A u n i j := by
  ext z
  rfl

/-- Intrinsic cotangent values in an arbitrary selected pointwise Riemannian orthonormal basis.
The Euclidean norm is the pointwise Hilbert--Schmidt norm of a covector. -/
def gradientVector (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ u.gradient p (pointwiseOrthonormalBasisFin2 I hE p i)

/-- Intrinsic covariant-two-tensor values in a pointwise Riemannian orthonormal basis.  Its
Euclidean norm is the exact Hilbert--Schmidt tensor norm. -/
def hessianVector (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : WeakW22Raw I A) (p : M) : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij ↦ u.hessian p (pointwiseOrthonormalBasisFin2 I hE p ij.1)
    (pointwiseOrthonormalBasisFin2 I hE p ij.2)

/-- Genuine weak semantics and finite weighted slots for raw representatives.  In particular,
`weak_reading` ties the intrinsic fields to the scalar through actual compact-local weak
derivative identities; the fields cannot be chosen independently of `fn`. -/
structure GenuineWeakW22Data (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) : Prop where
  gradient_coeff_measurable : ∀ n i,
    AEStronglyMeasurable (u.gradientCoeff n i)
      ((riemannianMeasure (M := M) I μ b).restrict (A.patch n))
  hessian_coeff_measurable : ∀ n i j,
    AEStronglyMeasurable (u.hessianCoeff n i j)
      ((riemannianMeasure (M := M) I μ b).restrict (A.patch n))
  gradient_chart_reading : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (A.patch n),
    u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p
  hessian_chart_reading : ∀ n, ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (A.patch n),
    u.hessian p = localCovariant2Field I b (A.centres n) (u.hessianCoeff n) p
  hessian_symmetric : ∀ p v w, u.hessian p v w = u.hessian p w v
  weak_reading : ∀ n i j,
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientChartReading I b A u n i)
      (hessianChartReading I b A u n i j)
      (b i) (b j) (extChartAt I (A.centres n)).target
  value_mem : MemLp u.fn 2 (MS.mu0 I μ b rho δ)
  gradient_mem : MemLp (gradientVector I hE A u) 2 (MS.mu1 I μ b rho δ)
  hessian_mem : MemLp (hessianVector I hE A u) 2 (MS.mu2 I μ b rho δ)

@[simp] theorem gradientVector_zero
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    gradientVector I hE A (0 : WeakW22Raw I A) = 0 := by
  ext p i
  rfl

@[simp] theorem gradientVector_add (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    gradientVector I hE A (u + v) = gradientVector I hE A u + gradientVector I hE A v := by
  ext p i
  rfl

@[simp] theorem gradientVector_neg (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    gradientVector I hE A (-u) = -gradientVector I hE A u := by
  ext p i
  rfl

@[simp] theorem gradientVector_smul (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (c : ℝ) (u : WeakW22Raw I A) :
    gradientVector I hE A (c • u) = c • gradientVector I hE A u := by
  ext p i
  rfl

@[simp] theorem hessianVector_zero
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    hessianVector I hE A (0 : WeakW22Raw I A) = 0 := by
  ext p ij
  rfl

@[simp] theorem hessianVector_add (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u v : WeakW22Raw I A) :
    hessianVector I hE A (u + v) = hessianVector I hE A u + hessianVector I hE A v := by
  ext p ij
  rfl

@[simp] theorem hessianVector_neg (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A) :
    hessianVector I hE A (-u) = -hessianVector I hE A u := by
  ext p ij
  rfl

@[simp] theorem hessianVector_smul (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (c : ℝ) (u : WeakW22Raw I A) :
    hessianVector I hE A (c • u) = c • hessianVector I hE A u := by
  ext p ij
  rfl

@[simp] theorem localCotangentField_zero (c p : M) :
    localCotangentField I b c (0 : Fin 2 → M → ℝ) p = 0 := by
  unfold localCotangentField basisCovector chartCovector
  simp

@[simp] theorem localCotangentField_add (c p : M) (g h : Fin 2 → M → ℝ) :
    localCotangentField I b c (g + h) p =
      localCotangentField I b c g p + localCotangentField I b c h p := by
  ext v
  simp [localCotangentField, basisCovector, chartCovector]
  ring

@[simp] theorem localCotangentField_smul (c : M) (p : M) (a : ℝ)
    (g : Fin 2 → M → ℝ) :
    localCotangentField I b c (a • g) p = a • localCotangentField I b c g p := by
  ext v
  simp [localCotangentField, basisCovector, chartCovector]
  ring

@[simp] theorem localCovariant2Field_zero (c p : M) :
    localCovariant2Field I b c (0 : Fin 2 → Fin 2 → M → ℝ) p = 0 := by
  unfold localCovariant2Field basisCovariant2 basisCovector chartCovariant2
  simp

@[simp] theorem localCovariant2Field_add (c p : M)
    (g h : Fin 2 → Fin 2 → M → ℝ) :
    localCovariant2Field I b c (g + h) p =
      localCovariant2Field I b c g p + localCovariant2Field I b c h p := by
  ext v w
  simp [localCovariant2Field, chartCovariant2, basisCovariant2_apply]
  ring

@[simp] theorem localCovariant2Field_smul (c p : M) (a : ℝ)
    (g : Fin 2 → Fin 2 → M → ℝ) :
    localCovariant2Field I b c (a • g) p = a • localCovariant2Field I b c g p := by
  ext v w
  simp [localCovariant2Field, chartCovariant2, basisCovariant2_apply]
  ring

theorem GenuineWeakW22Data.zero (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    GenuineWeakW22Data I μ b rho δ hE A (0 : WeakW22Raw I A) := by
  refine ⟨fun _ _ ↦ aestronglyMeasurable_zero,
    fun _ _ _ ↦ aestronglyMeasurable_zero, ?_, ?_, ?_, ?_,
    MemLp.zero, ?_, ?_⟩
  · intro n
    filter_upwards [] with p
    exact localCotangentField_zero I b (A.centres n) p |>.symm
  · intro n
    filter_upwards [] with p
    exact localCovariant2Field_zero I b (A.centres n) p |>.symm
  · intros
    simp
  · intro n i j
    have H : HasWeakSecondLineDerivAt μ (fun _ : E ↦ (0 : ℝ))
        (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : ℝ)) (b i) (b j) :=
      ⟨hasWeakLineDerivAt_const (μ := μ) 0 (b i),
        hasWeakLineDerivAt_const (μ := μ) 0 (b j)⟩
    rw [WeakW22Raw.fn_zero, SteklovLean.ChartBridge.chartRep_zero,
      gradientChartReading_zero, hessianChartReading_zero]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ (fun _ : E ↦ (0 : ℝ))
      (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : ℝ)) (b i) (b j)
      (extChartAt I (A.centres n)).target
    exact H.toOnLocallyL2 (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
        (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
        (MemLp.zero : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ)
  · rw [gradientVector_zero]
    exact MemLp.zero
  · rw [hessianVector_zero]
    exact MemLp.zero

theorem GenuineWeakW22Data.add {rho : M → ℝ} {δ : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    {u v : WeakW22Raw I A} (hu : GenuineWeakW22Data I μ b rho δ hE A u)
    (hv : GenuineWeakW22Data I μ b rho δ hE A v) :
    GenuineWeakW22Data I μ b rho δ hE A (u + v) := by
  refine ⟨fun n i ↦ (hu.gradient_coeff_measurable n i).add
      (hv.gradient_coeff_measurable n i),
    fun n i j ↦ (hu.hessian_coeff_measurable n i j).add
      (hv.hessian_coeff_measurable n i j), ?_, ?_, ?_, ?_,
    hu.value_mem.add hv.value_mem, ?_, ?_⟩
  · intro n
    filter_upwards [hu.gradient_chart_reading n, hv.gradient_chart_reading n] with p hp hq
    rw [WeakW22Raw.gradient_add, Pi.add_apply, hp, hq]
    simpa only [WeakW22Raw.gradientCoeff_add, Pi.add_apply] using
      (localCotangentField_add I b (A.centres n) p
        (u.gradientCoeff n) (v.gradientCoeff n)).symm
  · intro n
    filter_upwards [hu.hessian_chart_reading n, hv.hessian_chart_reading n] with p hp hq
    rw [WeakW22Raw.hessian_add, Pi.add_apply, hp, hq]
    simpa only [WeakW22Raw.hessianCoeff_add, Pi.add_apply] using
      (localCovariant2Field_add I b (A.centres n) p
        (u.hessianCoeff n) (v.hessianCoeff n)).symm
  · intro p x y
    simp only [WeakW22Raw.hessian_add, Pi.add_apply, add_apply]
    rw [hu.hessian_symmetric p x y, hv.hessian_symmetric p x y]
  · intro n i j
    rw [WeakW22Raw.fn_add, SteklovLean.ChartBridge.chartRep_add,
      gradientChartReading_add, hessianChartReading_add]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ
      (fun x ↦ chartRep I (A.centres n) u.fn x + chartRep I (A.centres n) v.fn x)
      (fun x ↦ gradientChartReading I b A u n i x + gradientChartReading I b A v n i x)
      (fun x ↦ hessianChartReading I b A u n i j x + hessianChartReading I b A v n i j x)
      (b i) (b j) (extChartAt I (A.centres n)).target
    exact (hu.weak_reading n i j).add (hv.weak_reading n i j)
  · simpa using hu.gradient_mem.add hv.gradient_mem
  · simpa using hu.hessian_mem.add hv.hessian_mem

theorem GenuineWeakW22Data.smul {rho : M → ℝ} {δ : ℝ}
    {hE : Module.finrank ℝ E = 2} {A : WeakW22Atlas (M := M) I}
    (c : ℝ) {u : WeakW22Raw I A} (hu : GenuineWeakW22Data I μ b rho δ hE A u) :
    GenuineWeakW22Data I μ b rho δ hE A (c • u) := by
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
      gradientChartReading_smul, hessianChartReading_smul]
    change HasWeakSecondLineDerivAtOnLocallyL2 μ
      (fun x ↦ c * chartRep I (A.centres n) u.fn x)
      (fun x ↦ c * gradientChartReading I b A u n i x)
      (fun x ↦ c * hessianChartReading I b A u n i j x)
      (b i) (b j) (extChartAt I (A.centres n)).target
    exact (hu.weak_reading n i j).const_smul c
  · simpa using hu.gradient_mem.const_smul c
  · simpa using hu.hessian_mem.const_smul c

/-! ## The genuine weak carrier and its graph seminorm -/

/-- The linear subspace of raw representatives satisfying the genuine weak semantics. -/
def genuineWeakW22Submodule (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Submodule ℝ (WeakW22Raw I A) where
  carrier := GenuineWeakW22Data I μ b rho δ hE A
  zero_mem' := GenuineWeakW22Data.zero I μ b rho δ hE A
  add_mem' := GenuineWeakW22Data.add I μ b
  smul_mem' := fun c _ hu ↦ GenuineWeakW22Data.smul I μ b c hu

/-- Pointwise representatives with actual weak first and second intrinsic derivatives and all
three finite weighted slots.  Equality here is equality of representatives; the graph seminorm
below records the intended almost-everywhere separation. -/
def GenuineWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :=
  ↥(genuineWeakW22Submodule I μ b rho δ hE A)

namespace GenuineWeakW22T

instance instAddCommGroup {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} : AddCommGroup (GenuineWeakW22T I μ b rho δ hE A) :=
  inferInstanceAs (AddCommGroup ↥(genuineWeakW22Submodule I μ b rho δ hE A))

instance instModule {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} : Module ℝ (GenuineWeakW22T I μ b rho δ hE A) :=
  inferInstanceAs (Module ℝ ↥(genuineWeakW22Submodule I μ b rho δ hE A))

def raw {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : GenuineWeakW22T I μ b rho δ hE A) :
    WeakW22Raw I A := u.1

theorem data {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : GenuineWeakW22T I μ b rho δ hE A) :
    GenuineWeakW22Data I μ b rho δ hE A (raw I μ b u) := u.2

@[simp] theorem raw_zero {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} :
    raw I μ b (0 : GenuineWeakW22T I μ b rho δ hE A) = 0 := rfl

@[simp] theorem raw_add {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u v : GenuineWeakW22T I μ b rho δ hE A) :
    raw I μ b (u + v) = raw I μ b u + raw I μ b v := rfl

@[simp] theorem raw_neg {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (u : GenuineWeakW22T I μ b rho δ hE A) :
    raw I μ b (-u) = -raw I μ b u := rfl

@[simp] theorem raw_smul {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} (c : ℝ)
    (u : GenuineWeakW22T I μ b rho δ hE A) :
    raw I μ b (c • u) = c • raw I μ b u := rfl

end GenuineWeakW22T

/-- The real `L²` size of a slot, before quotienting representatives almost everywhere. -/
def weakLpTerm {V : Type*} [NormedAddCommGroup V] (f : M → V) (ν : Measure M) : ℝ :=
  (eLpNorm f 2 ν).toReal

theorem weakLpTerm_nonneg {V : Type*} [NormedAddCommGroup V] (f : M → V) (ν : Measure M) :
    0 ≤ weakLpTerm f ν := ENNReal.toReal_nonneg

theorem weakLpTerm_add_le {V : Type*} [NormedAddCommGroup V]
    {f g : M → V} {ν : Measure M} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    weakLpTerm (f + g) ν ≤ weakLpTerm f ν + weakLpTerm g ν := by
  have hadd := eLpNorm_add_le (f := f) (g := g) (μ := ν) (p := 2) (by norm_num : (1 : ENNReal) ≤ 2)
  have hne : eLpNorm f 2 ν + eLpNorm g 2 ν ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  calc
    weakLpTerm (f + g) ν ≤ (eLpNorm f 2 ν + eLpNorm g 2 ν).toReal :=
      ENNReal.toReal_mono hne hadd
    _ = weakLpTerm f ν + weakLpTerm g ν := ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top

theorem weakLpTerm_neg {V : Type*} [NormedAddCommGroup V] (f : M → V) (ν : Measure M) :
    weakLpTerm (-f) ν = weakLpTerm f ν := by
  simp [weakLpTerm]

theorem weakLpTerm_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (f : M → V) (ν : Measure M) :
    weakLpTerm (c • f) ν = |c| * weakLpTerm f ν := by
  simp [weakLpTerm, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal]

/-- The sum of the three exact weighted `L²` slots.  An `ℓ¹` graph norm is used because it has
the same finite-slot semantics as the usual Hilbert graph norm and keeps the pre-completion
triangle inequality transparent. -/
def genuineWeakW22GraphNorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : GenuineWeakW22T I μ b rho δ hE A) : ℝ :=
  let r := GenuineWeakW22T.raw I μ b u
  weakLpTerm r.fn (MS.mu0 I μ b rho δ) +
    weakLpTerm (gradientVector I hE A r) (MS.mu1 I μ b rho δ) +
    weakLpTerm (hessianVector I hE A r) (MS.mu2 I μ b rho δ)

/-- The three-slot graph functional is an additive-group seminorm on genuine weak
representatives. -/
def genuineWeakW22Seminorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    AddGroupSeminorm (GenuineWeakW22T I μ b rho δ hE A) where
  toFun := genuineWeakW22GraphNorm I μ b rho δ hE A
  map_zero' := by
    simp [genuineWeakW22GraphNorm, weakLpTerm]
  add_le' u v := by
    have hv0 := weakLpTerm_add_le
      (GenuineWeakW22T.data I μ b u).value_mem (GenuineWeakW22T.data I μ b v).value_mem
    have hv1 := weakLpTerm_add_le
      (GenuineWeakW22T.data I μ b u).gradient_mem
      (GenuineWeakW22T.data I μ b v).gradient_mem
    have hv2 := weakLpTerm_add_le
      (GenuineWeakW22T.data I μ b u).hessian_mem
      (GenuineWeakW22T.data I μ b v).hessian_mem
    simp only [genuineWeakW22GraphNorm, GenuineWeakW22T.raw_add,
      WeakW22Raw.fn_add, gradientVector_add, hessianVector_add]
    linarith
  neg' u := by
    simp [genuineWeakW22GraphNorm, weakLpTerm_neg]

instance instSeminormedGenuineWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    SeminormedAddCommGroup (GenuineWeakW22T I μ b rho δ hE A) :=
  (genuineWeakW22Seminorm I μ b rho δ hE A).toSeminormedAddCommGroup

theorem norm_genuineWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : GenuineWeakW22T I μ b rho δ hE A) :
    ‖u‖ = genuineWeakW22GraphNorm I μ b rho δ hE A u := rfl

instance instNormedSpaceGenuineWeakW22T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    NormedSpace ℝ (GenuineWeakW22T I μ b rho δ hE A) := {
  GenuineWeakW22T.instModule (I := I) (μ := μ) (b := b) with
  norm_smul_le c u := by
    rw [norm_genuineWeakW22T, norm_genuineWeakW22T]
    simp [genuineWeakW22GraphNorm, weakLpTerm_smul]
    ring_nf
    apply le_refl
}

/-- For a finite slot, vanishing of its real `L²` term is exactly almost-everywhere vanishing.
The `MemLp` hypothesis rules out the `⊤` branch introduced by `ENNReal.toReal`. -/
theorem weakLpTerm_eq_zero_iff {V : Type*} [NormedAddCommGroup V]
    {f : M → V} {ν : Measure M} (hf : MemLp f 2 ν) :
    weakLpTerm f ν = 0 ↔ f =ᵐ[ν] 0 := by
  simp [weakLpTerm, ENNReal.toReal_eq_zero_iff, hf.eLpNorm_ne_top,
    eLpNorm_eq_zero_iff (by norm_num : (2 : ENNReal) ≠ 0)]

/-- Exact kernel of the graph seminorm: all three genuine weak slots vanish almost everywhere
with respect to their literal weighted measures.  This is the separation statement used by the
completion; it does not identify representatives pointwise. -/
theorem norm_eq_zero_iff_slots_ae (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (u : GenuineWeakW22T I μ b rho δ hE A) :
    ‖u‖ = 0 ↔
      (GenuineWeakW22T.raw I μ b u).fn =ᵐ[MS.mu0 I μ b rho δ] 0 ∧
      gradientVector I hE A (GenuineWeakW22T.raw I μ b u) =ᵐ[MS.mu1 I μ b rho δ] 0 ∧
      hessianVector I hE A (GenuineWeakW22T.raw I μ b u) =ᵐ[MS.mu2 I μ b rho δ] 0 := by
  rw [norm_genuineWeakW22T]
  let a := weakLpTerm (GenuineWeakW22T.raw I μ b u).fn (MS.mu0 I μ b rho δ)
  let g := weakLpTerm (gradientVector I hE A (GenuineWeakW22T.raw I μ b u))
    (MS.mu1 I μ b rho δ)
  let h := weakLpTerm (hessianVector I hE A (GenuineWeakW22T.raw I μ b u))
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
    (weakLpTerm_eq_zero_iff (GenuineWeakW22T.data I μ b u).value_mem)
    (and_congr
      (weakLpTerm_eq_zero_iff (GenuineWeakW22T.data I μ b u).gradient_mem)
      (weakLpTerm_eq_zero_iff (GenuineWeakW22T.data I μ b u).hessian_mem))

/-- The separated completion of the genuinely weak three-slot pre-carrier.  No claim that a
particular classical smooth core is dense or that this completion is surjective onto another
Sobolev model is made here. -/
abbrev GenuineWeakW22Completion (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :=
  UniformSpace.Completion (GenuineWeakW22T I μ b rho δ hE A)

/-- Representatives whose scalar component is `C²`; their linear span is the intrinsic smooth
core of this carrier.  This is deliberately not asserted dense. -/
def smoothRepresentativeSet (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Set (GenuineWeakW22T I μ b rho δ hE A) :=
  {u | ContMDiff I 𝓘(ℝ, ℝ) 2 (GenuineWeakW22T.raw I μ b u).fn}

/-- The algebraic span of genuinely weak representatives having a classical `C²` scalar
representative. -/
def genuineWeakSmoothCore (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    Submodule ℝ (GenuineWeakW22T I μ b rho δ hE A) :=
  Submodule.span ℝ (smoothRepresentativeSet I μ b rho δ hE A)

/-- Canonical inclusion of the smooth-generated core into the genuine weak pre-carrier. -/
def genuineWeakSmoothCoreInclusion (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I) :
    genuineWeakSmoothCore I μ b rho δ hE A →ₗ[ℝ]
      GenuineWeakW22T I μ b rho δ hE A :=
  (genuineWeakSmoothCore I μ b rho δ hE A).subtype

end SteklovLean.GenuineWeakW22

section AxiomCheck

/-- info: 'SteklovLean.GenuineWeakW22.GenuineWeakW22Data.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GenuineWeakW22.GenuineWeakW22Data.add

/-- info: 'SteklovLean.GenuineWeakW22.genuineWeakW22Seminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GenuineWeakW22.genuineWeakW22Seminorm

/-- info: 'SteklovLean.GenuineWeakW22.norm_eq_zero_iff_slots_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GenuineWeakW22.norm_eq_zero_iff_slots_ae

/-- info: 'SteklovLean.GenuineWeakW22.GenuineWeakW22Completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GenuineWeakW22.GenuineWeakW22Completion

/-- info: 'SteklovLean.GenuineWeakW22.genuineWeakSmoothCoreInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GenuineWeakW22.genuineWeakSmoothCoreInclusion

end AxiomCheck
