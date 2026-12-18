module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCotangentRiemannian
public import SteklovLean.RegularEndCoordinateGlobalAssembly

@[expose] public section

/-!
# Countable noncompact assembly for weak cotangent `L²` fields

Local square integrability on a noncompact cover is not enough for a global `L²` statement.
This module records the missing quantitative hypothesis explicitly: the local square integrals
must be summable.  From that hypothesis and the local `MemLp` facts it derives both global
a.e.-strong measurability and global square integrability of the intrinsic cotangent norm.

The last theorem connects the same first-order slot with the already proved finite-regular-end
plus compact-core assembly for actual ambient coordinate functions.  No second derivative,
completion, Laplacian, or Paper 1 `xco` conclusion is asserted here.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal

noncomputable section

namespace SteklovLean.WeakCotangentCountableL2

open SteklovLean
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCotangentRiemannian
open SteklovLean.ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ E) (rho : M → ℝ) (delta : ℝ)

public abbrev nu : Measure M := weightedMeasure (M := M) I mu b rho delta

/-- A countable measurable cover with summable local square integrals gives a genuine global
weighted `L²` cotangent norm.  Global a.e.-strong measurability is derived by gluing the local
`MemLp` measurability statements; it is not an input. -/
theorem ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I (nu I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      ((nu I mu b rho delta).restrict (U n)))
    (hsum : Summable fun n ↦
      ∫ p in U n, ‖intrinsicCotangentNorm (I := I) G.field p ^ 2‖
        ∂(nu I mu b rho delta)) :
    MemLp (intrinsicCotangentNorm (I := I) G.field) 2 (nu I mu b rho delta) := by
  have hmeasUnion : AEStronglyMeasurable (intrinsicCotangentNorm (I := I) G.field)
      ((nu I mu b rho delta).restrict (⋃ n, U n)) :=
    AEStronglyMeasurable.iUnion (fun n ↦ (hlocal n).aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (intrinsicCotangentNorm (I := I) G.field)
      (nu I mu b rho delta) := by
    rw [hcover, Measure.restrict_univ] at hmeasUnion
    exact hmeasUnion
  apply (memLp_two_iff_integrable_sq hmeas).2
  have hUnion : IntegrableOn
      (fun p ↦ intrinsicCotangentNorm (I := I) G.field p ^ 2)
      (⋃ n, U n) (nu I mu b rho delta) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n ↦ (hlocal n).integrable_sq) hsum
  simpa only [hcover, integrableOn_univ] using hUnion

/-- Estimate-friendly form of countable assembly.  The local square integrals need not be
computed exactly: it is enough to dominate them by a summable real sequence. -/
theorem ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover_of_bounds
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I (nu I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      ((nu I mu b rho delta).restrict (U n)))
    (B : ℕ → ℝ) (hB : Summable B)
    (hbound : ∀ n,
      ∫ p in U n, ‖intrinsicCotangentNorm (I := I) G.field p ^ 2‖
          ∂(nu I mu b rho delta) ≤ B n) :
    MemLp (intrinsicCotangentNorm (I := I) G.field) 2 (nu I mu b rho delta) := by
  have hsum : Summable fun n ↦
      ∫ p in U n, ‖intrinsicCotangentNorm (I := I) G.field p ^ 2‖
        ∂(nu I mu b rho delta) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hbound hB
  exact ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover
    I mu b rho delta centres U G hcover hlocal hsum

/-- A genuinely global weak first-derivative carrier: the chartwise a.e.-glued cotangent field
together with the proved global weighted `L²` bound for its intrinsic norm. -/
structure GlobalWeightedWeakCotangentL2
    (centres : ℕ → M) (U : ℕ → Set M) where
  glued : ChartwiseMeasurableCotangentField I (nu I mu b rho delta) b centres U
  norm_memLp : MemLp (intrinsicCotangentNorm (I := I) glued.field) 2
    (nu I mu b rho delta)

/-- Constructor for the global weak first-derivative carrier from countably many local pieces and
an honest summability estimate. -/
noncomputable def GlobalWeightedWeakCotangentL2.ofCountableCover
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I (nu I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      ((nu I mu b rho delta).restrict (U n)))
    (hsum : Summable fun n ↦
      ∫ p in U n, ‖intrinsicCotangentNorm (I := I) G.field p ^ 2‖
        ∂(nu I mu b rho delta)) :
    GlobalWeightedWeakCotangentL2 I mu b rho delta centres U :=
  { glued := G
    norm_memLp :=
      ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover
        I mu b rho delta centres U G
        hcover hlocal hsum }

/-- Constructor variant accepting a summable sequence of explicit upper bounds. -/
noncomputable def GlobalWeightedWeakCotangentL2.ofCountableCoverOfBounds
    (centres : ℕ → M) (U : ℕ → Set M)
    (G : ChartwiseMeasurableCotangentField I (nu I mu b rho delta) b centres U)
    (hcover : (⋃ n, U n) = (Set.univ : Set M))
    (hlocal : ∀ n, MemLp (intrinsicCotangentNorm (I := I) G.field) 2
      ((nu I mu b rho delta).restrict (U n)))
    (B : ℕ → ℝ) (hB : Summable B)
    (hbound : ∀ n,
      ∫ p in U n, ‖intrinsicCotangentNorm (I := I) G.field p ^ 2‖
          ∂(nu I mu b rho delta) ≤ B n) :
    GlobalWeightedWeakCotangentL2 I mu b rho delta centres U :=
  { glued := G
    norm_memLp :=
      ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover_of_bounds
        I mu b rho delta centres U G hcover hlocal B hB hbound }

section FiniteRegularEnds

open SteklovLean.RegularEndCoordinateGlobalAssembly

variable [T2Space M]
  [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- The finite regular-end plus compact-core theorem already supplies the scalar global first
derivative slot needed by a weak cotangent carrier: the actual norm of the differential of every
ambient coordinate belongs to weighted `L²`.  This does not by itself identify an arbitrary
chartwise weak representative with that actual differential. -/
theorem immersionCoordinate_dfNorm_memLp_two_of_finiteLiteralGraphEnds
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    {kappa : Type*} [Fintype kappa]
    (D : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ i : Fin 3, K ∪ ⋃ e : kappa, ((D e).transport i).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    MemLp (Pointwise.dfNorm I (F.immersionCoordinate i)) 2
      (MS.mu1 I mu b rho delta) := by
  have hcoord1 : ContMDiff I 𝓘(ℝ, ℝ) 1 (F.immersionCoordinate i) :=
    (F.immersionCoordinate_contMDiff_two i).of_le (by norm_num)
  have hdfcont : Continuous (Pointwise.dfNorm I (F.immersionCoordinate i)) :=
    ContGrad.continuous_dfNorm_of_contMDiff I hcoord1
  apply (memLp_two_iff_integrable_sq_norm hdfcont.aestronglyMeasurable).2
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (finiteLiteralGraphEnds_globalWeightedSlots I mu b hrho hrhop cov hE hcov
      F D hK hcover hdelta i).2.1

end FiniteRegularEnds

end SteklovLean.WeakCotangentCountableL2

section AxiomCheck

/-- info: 'SteklovLean.WeakCotangentCountableL2.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentCountableL2.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover

/-- info: 'SteklovLean.WeakCotangentCountableL2.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentCountableL2.ChartwiseMeasurableCotangentField.intrinsicNorm_memLp_two_of_countableCover_of_bounds

/-- info: 'SteklovLean.WeakCotangentCountableL2.GlobalWeightedWeakCotangentL2.ofCountableCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentCountableL2.GlobalWeightedWeakCotangentL2.ofCountableCover

/-- info: 'SteklovLean.WeakCotangentCountableL2.GlobalWeightedWeakCotangentL2.ofCountableCoverOfBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentCountableL2.GlobalWeightedWeakCotangentL2.ofCountableCoverOfBounds

/-- info: 'SteklovLean.WeakCotangentCountableL2.immersionCoordinate_dfNorm_memLp_two_of_finiteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCotangentCountableL2.immersionCoordinate_dfNorm_memLp_two_of_finiteLiteralGraphEnds

end AxiomCheck
