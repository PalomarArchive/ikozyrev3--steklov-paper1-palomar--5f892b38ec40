module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CoordinateWeakD1
public import SteklovLean.GenuineWeakW22
public import SteklovLean.BilinearHilbertSchmidt
public import SteklovLean.WeakCorrectedHessianGluing

@[expose] public section

/-!
# Coordinate data with invariant weak W22 slots

This module packages the value and first-order weak data of an ambient coordinate together with
one deliberately second-order-only contract.  The value and D1 weighted bounds and the weak-to-
actual D1 semantics are derived from `CoordinateWeakD1Package` and the finite regular-end plus
compact-core theorem; they are not inputs.

The package is not advertised as `GenuineWeakW22T`.  That existing carrier measures vector-valued
coordinate readings in a fibrewise choice orthonormal basis which is explicitly not known
measurable.  Here the first-order slot is instead the invariant operator norm of the intrinsic
covector, and the second-order slot is the basis-independent Hilbert--Schmidt norm.  A later
measurable-bundle repair is required before this package can be promoted honestly to the existing
completion.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SteklovLean.CoordinateInvariantWeakW22

open SteklovLean
open SteklovLean.BilinearHilbertSchmidt
open SteklovLean.CoordinateWeakD1
open SteklovLean.GenuineWeakW22
open SteklovLean.SecondOrderPre
open SteklovLean.ClosableManifold
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.WeakCotangentRiemannian
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Hilbert--Schmidt norm of a bilinear form read in one finite orthonormal basis. -/
def bilinearHilbertSchmidtNormInBasis {T ι : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [Fintype ι]
    (B : T →L[ℝ] T →L[ℝ] ℝ) (e : OrthonormalBasis ι ℝ T) : ℝ :=
  Real.sqrt (∑ a, ∑ c, B (e a) (e c) ^ 2)

/-- The displayed Hilbert--Schmidt norm is independent of the finite orthonormal basis, including
when the two bases have different finite index types. -/
theorem bilinearHilbertSchmidtNormInBasis_eq {T ι κ : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [CompleteSpace T] [FiniteDimensional ℝ T]
    [Fintype ι] [Fintype κ] (B : T →L[ℝ] T →L[ℝ] ℝ)
    (e : OrthonormalBasis ι ℝ T) (f : OrthonormalBasis κ ℝ T) :
    bilinearHilbertSchmidtNormInBasis B e = bilinearHilbertSchmidtNormInBasis B f := by
  unfold bilinearHilbertSchmidtNormInBasis
  rw [sum_sq_apply_eq_sum_sq_apply B e f]

/-- The intrinsic Hilbert--Schmidt magnitude of a covariant two-tensor field.  Although a
fibrewise basis is used to write the scalar, the preceding theorem proves pointwise independence
of that choice. -/
def intrinsicHessianHilbertSchmidtNorm (hE : Module.finrank ℝ E = 2)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
  bilinearHilbertSchmidtNormInBasis (Q p) (pointwiseOrthonormalBasisFin2 I hE p)

/-- The invariant Hessian norm for an immersed surface, with the pullback metric fixed explicitly
instead of depending on an unrelated ambient typeclass instance. -/
def pullbackIntrinsicHessianHilbertSchmidtNorm
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm (I := I) hE Q p

/-- Exact comparison with any other finite orthonormal basis in the same tangent fibre. -/
theorem intrinsicHessianHilbertSchmidtNorm_eq_basis
    (hE : Module.finrank ℝ E = 2)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (p : M) {kappa : Type*} [Fintype kappa]
    (e : OrthonormalBasis kappa ℝ (TangentSpace I p)) :
    intrinsicHessianHilbertSchmidtNorm I hE Q p =
      bilinearHilbertSchmidtNormInBasis (Q p) e :=
  by
    letI : FiniteDimensional ℝ (TangentSpace I p) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
    letI : CompleteSpace (TangentSpace I p) := FiniteDimensional.complete ℝ _
    exact bilinearHilbertSchmidtNormInBasis_eq _ _ _

/-- The countable atlas canonically associated with the genuine chart patches used by the D1
package. -/
def coordinateWeakAtlas (centres : ℕ → M) (V : ℕ → Set E)
    (hV : ∀ n, IsOpen (V n))
    (hcover : ∀ p, ∃ n, p ∈ CoordinateWeakD1.chartPatch I (centres n) (V n)) :
    WeakW22Atlas (M := M) I where
  centres := centres
  patch := fun n ↦ CoordinateWeakD1.chartPatch I (centres n) (V n)
  patch_measurable := fun n ↦ (isOpen_extChartAt_preimage' (centres n) (hV n)).measurableSet
  patch_subset_source := fun _ _ hp ↦ hp.1
  cover := hcover

/-- The only new analytic contract needed after value and D1 have been constructed.  It keeps the
raw chart derivatives separate from the intrinsic Hessian: `rawSecondCoeff` is the weak derivative
of `firstCoeff`, while `hessian_chart_reading` reconstructs `hessian` only after the genuine
Christoffel correction.  Thus no false tensoriality of raw second partial derivatives is built
into the carrier. -/
structure CoordinateWeakD2Input
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (P : CoordinateWeakD1Package I mu b rho delta F i centres V) where
  hessian : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  firstCoeff : ℕ → Fin 2 → M → ℝ
  rawSecondCoeff : ℕ → Fin 2 → Fin 2 → M → ℝ
  first_coeff_measurable : ∀ n a,
    AEStronglyMeasurable (firstCoeff n a)
      ((MS.mu2 I mu b rho delta).restrict
        (CoordinateWeakD1.chartPatch I (centres n) (V n)))
  raw_second_coeff_measurable : ∀ n a c,
    AEStronglyMeasurable (rawSecondCoeff n a c)
      ((MS.mu2 I mu b rho delta).restrict
        (CoordinateWeakD1.chartPatch I (centres n) (V n)))
  hessian_chart_reading : ∀ n,
    ∀ᵐ p ∂(MS.mu2 I mu b rho delta).restrict
      (CoordinateWeakD1.chartPatch I (centres n) (V n)),
      hessian p = WeakCorrectedHessianGluing.localCorrectedHessian
        F b (centres n) (firstCoeff n) (rawSecondCoeff n) p
  hessian_symmetric : ∀ p x y, hessian p x y = hessian p y x
  weak_second_reading : ∀ n a c,
    HasWeakSecondLineDerivAtOnLocallyL2 mu
      (chartRep I (centres n) (F.immersionCoordinate i))
      (fun z ↦ firstCoeff n a ((extChartAt I (centres n)).symm z))
      (fun z ↦ rawSecondCoeff n a c ((extChartAt I (centres n)).symm z))
      (b a) (b c) (V n)
  hessianNorm_memLp : MemLp (pullbackIntrinsicHessianHilbertSchmidtNorm I F hE hessian) 2
    (MS.mu2 I mu b rho delta)

/-- A coordinate package with literal scalar representative, derived weak D1 semantics, and all
three invariant finite weighted slots.  It intentionally stops before the unrepaired
`GenuineWeakW22T` completion. -/
structure CoordinateInvariantWeakW22Package
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) where
  d1 : CoordinateWeakD1Package I mu b rho delta F i centres V
  d2 : CoordinateWeakD2Input I mu b rho delta hE F i centres V d1
  value_mem : MemLp (F.immersionCoordinate i) 2 (MS.mu0 I mu b rho delta)
  gradientInvariant_mem : MemLp (intrinsicCotangentNorm (I := I) d1.glued.field) 2
    (MS.mu1 I mu b rho delta)
  hessianInvariant_mem : MemLp
    (pullbackIntrinsicHessianHilbertSchmidtNorm I F hE d2.hessian) 2
      (MS.mu2 I mu b rho delta)
  gradient_ae_eq_actual :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta, d1.glued.field p = coordinateDifferential F i p

/-- The finite regular-end plus compact-core assembly supplies the coordinate value slot. -/
theorem immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    {kappa : Type*} [Fintype kappa]
    (ends : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((ends e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    MemLp (F.immersionCoordinate i) 2 (MS.mu0 I mu b rho delta) := by
  have hcont : Continuous (F.immersionCoordinate i) :=
    (F.immersionCoordinate_contMDiff_two i).continuous
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (finiteLiteralGraphEnds_globalWeightedSlots I mu b hrho hrhop cov hE hcov
      F ends hK hendCover hdelta i).1

/-- Automatic coordinate consumer: once the D1 package and genuinely D2-only input are present,
all value and D1 semantics and invariant weighted slots are assembled without any value/D1
integrability or representative-equality premise. -/
noncomputable def coordinateInvariantWeakW22PackageOfFiniteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (P : CoordinateWeakD1Package I mu b rho delta F i centres V)
    (D2 : CoordinateWeakD2Input I mu b rho delta hE F i centres V P)
    {kappa : Type*} [Fintype kappa]
    (ends : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((ends e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    CoordinateInvariantWeakW22Package I mu b rho delta hE F i centres V :=
  { d1 := P
    d2 := D2
    value_mem := immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds
      I mu b rho delta hrho hrhop cov hE hcov F ends hK hendCover hdelta i
    gradientInvariant_mem := P.weakNorm_memLp
    hessianInvariant_mem := D2.hessianNorm_memLp
    gradient_ae_eq_actual := P.field_ae_eq_coordinateDifferential }

/-- Simultaneous three-coordinate consumer with the same geometric end/core data. -/
noncomputable def allCoordinateInvariantWeakW22PackagesOfFiniteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (centres : ℕ → M) (V : ℕ → Set E)
    (P : ∀ i : Fin 3, CoordinateWeakD1Package I mu b rho delta F i centres V)
    (D2 : ∀ i : Fin 3, CoordinateWeakD2Input I mu b rho delta hE F i centres V (P i))
    {kappa : Type*} [Fintype kappa]
    (ends : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((ends e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    ∀ i : Fin 3, CoordinateInvariantWeakW22Package I mu b rho delta hE F i centres V :=
  fun i ↦ coordinateInvariantWeakW22PackageOfFiniteLiteralGraphEnds
    I mu b rho delta hrho hrhop cov hE hcov F i centres V (P i) (D2 i)
      ends hK hendCover hdelta

end SteklovLean.CoordinateInvariantWeakW22

section AxiomCheck

/-- info: 'SteklovLean.CoordinateInvariantWeakW22.bilinearHilbertSchmidtNormInBasis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateInvariantWeakW22.bilinearHilbertSchmidtNormInBasis_eq

/-- info: 'SteklovLean.CoordinateInvariantWeakW22.immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateInvariantWeakW22.immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds

/-- info: 'SteklovLean.CoordinateInvariantWeakW22.coordinateInvariantWeakW22PackageOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateInvariantWeakW22.coordinateInvariantWeakW22PackageOfFiniteLiteralGraphEnds

/-- info: 'SteklovLean.CoordinateInvariantWeakW22.allCoordinateInvariantWeakW22PackagesOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateInvariantWeakW22.allCoordinateInvariantWeakW22PackagesOfFiniteLiteralGraphEnds

end AxiomCheck
