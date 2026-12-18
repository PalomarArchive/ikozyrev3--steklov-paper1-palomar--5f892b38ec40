module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CoordinateWeakD2
public import SteklovLean.CoordinateInvariantWeakW22

@[expose] public section

/-!
# Full invariant weak-W22 packages for ambient coordinates

This module connects the semantic corrected-Hessian package to the D2-only input of the
invariant weak-W22 package.  Raw chart second derivatives remain separate from the intrinsic
Hessian; the adapter introduces no analytic premise.

The simultaneous endpoint packages all three ambient coordinate restrictions with their actual
value, differential/gradient and Hessian/Gauss semantics and invariant weighted slots.  It is not
the old `GenuineWeakW22T` completion: that carrier still needs the route-A corrected-Hessian and
invariant-norm repair.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SteklovLean.CoordinateSemanticInvariantWeakW22

open SteklovLean
open SteklovLean.CoordinateWeakD1
open SteklovLean.CoordinateWeakD2
open SteklovLean.CoordinateInvariantWeakW22
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionLeviCivita
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.RegularEndCoordinateGlobalAssembly
open SteklovLean.WeakCorrectedHessianGluing
open SteklovLean.WeakCotangentRiemannian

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

/-- Premise-free adapter from the semantic corrected-Hessian package to the repaired D2-only
contract.  In particular the weak derivative is the raw second chart coefficient, while the
intrinsic Hessian is its Christoffel correction. -/
noncomputable def coordinateWeakD2PackageToInvariantInput
    (rho : M → ℝ) (delta : ℝ) (F : C2Immersion (M := M) I) (i : Fin 3)
    (hE : Module.finrank ℝ E = 2) (centres : ℕ → M) (V : ℕ → Set E)
    (P : CoordinateWeakD1Package I mu b rho delta F i centres V)
    (Q : CoordinateWeakD2Package F mu (MS.mu2 I mu b rho delta) i b hE centres V
      (fun n ↦ CoordinateWeakD1.chartPatch I (centres n) (V n))) :
    CoordinateWeakD2Input I mu b rho delta hE F i centres V P := by
  exact
    { hessian := Q.glued.field
      firstCoeff := Q.glued.firstCoeff
      rawSecondCoeff := Q.glued.secondCoeff
      first_coeff_measurable := Q.first_coeff_measurable
      raw_second_coeff_measurable := Q.second_coeff_measurable
      hessian_chart_reading := Q.glued.chart_reading
      hessian_symmetric := Q.hessian_symmetric
      weak_second_reading := Q.weak_reading
      hessianNorm_memLp := by
        convert Q.weakNorm_memLp using 1
        all_goals rfl }

/-- One ambient coordinate with actual D1 and corrected-D2 semantics and the value slot.  Every
remaining invariant and actual weighted slot is already carried by `d1` and `d2`. -/
structure CoordinateSemanticInvariantWeakW22Package
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) where
  d1 : CoordinateWeakD1Package I mu b rho delta F i centres V
  d2 : CoordinateWeakD2Package F mu (MS.mu2 I mu b rho delta) i b hE centres V
    (fun n ↦ CoordinateWeakD1.chartPatch I (centres n) (V n))
  value_mem : MemLp (F.immersionCoordinate i) 2 (MS.mu0 I mu b rho delta)

/-- Forget the extra actual-coordinate/Gauss evidence and obtain the invariant package. -/
noncomputable def CoordinateSemanticInvariantWeakW22Package.toInvariantPackage
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    CoordinateInvariantWeakW22Package I mu b rho delta hE F i centres V :=
  { d1 := S.d1
    d2 := coordinateWeakD2PackageToInvariantInput
      I mu b rho delta F i hE centres V S.d1 S.d2
    value_mem := S.value_mem
    gradientInvariant_mem := S.d1.weakNorm_memLp
    hessianInvariant_mem :=
      (coordinateWeakD2PackageToInvariantInput
        I mu b rho delta F i hE centres V S.d1 S.d2).hessianNorm_memLp
    gradient_ae_eq_actual := S.d1.field_ae_eq_coordinateDifferential }

/-- The D1 representative is the actual coordinate differential almost everywhere. -/
theorem CoordinateSemanticInvariantWeakW22Package.gradient_ae_eq_coordinateDifferential
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      S.d1.glued.field p = coordinateDifferential F i p :=
  S.d1.field_ae_eq_coordinateDifferential

/-- The same D1 representative is the metric dual of the actual ambient coordinate gradient. -/
theorem CoordinateSemanticInvariantWeakW22Package.gradient_ae_eq_metricDualGradient
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    ∀ᵐ p ∂MS.mu1 I mu b rho delta,
      S.d1.glued.field p = pullbackInner F p (ImmersionCoordinateGradient.coordinateGradient F p i) :=
  S.d1.field_ae_eq_metricDualGradient

/-- The corrected D2 representative is the actual intrinsic coordinate Hessian. -/
theorem CoordinateSemanticInvariantWeakW22Package.hessian_ae_eq_coordinateIntrinsicHessian
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    ∀ᵐ p ∂MS.mu2 I mu b rho delta,
      S.d2.glued.field p = coordinateIntrinsicHessian F i p :=
  S.d2.field_ae_eq_coordinateHessian

/-- The corrected D2 representative is the ambient-coordinate component of the actual II. -/
theorem CoordinateSemanticInvariantWeakW22Package.hessian_ae_eq_gauss
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    ∀ᵐ p ∂MS.mu2 I mu b rho delta, ∀ X Y,
      S.d2.glued.field p X Y = inner ℝ (ambientStandardVector i)
        (ImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm F p X Y :
          Ambient3) :=
  S.d2.field_ae_eq_gauss

/-- Route-A carrier skeleton.  It keeps raw chart second derivatives separate from the intrinsic
Hessian and uses invariant scalar weighted slots; no completion or vector-space closure is
asserted here. -/
structure RepairedCoordinateWeakW22CarrierSkeleton
    (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) where
  fn : M → ℝ
  gradient : ∀ p : M, TangentSpace I p →L[ℝ] ℝ
  hessian : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  firstCoeff : ℕ → Fin 2 → M → ℝ
  rawSecondCoeff : ℕ → Fin 2 → Fin 2 → M → ℝ
  fn_eq_coordinate : fn = F.immersionCoordinate i
  gradient_ae_eq_actual : ∀ᵐ p ∂MS.mu1 I mu b rho delta,
    gradient p = coordinateDifferential F i p
  hessian_ae_eq_actual : ∀ᵐ p ∂MS.mu2 I mu b rho delta,
    hessian p = coordinateIntrinsicHessian F i p
  hessian_ae_eq_gauss : ∀ᵐ p ∂MS.mu2 I mu b rho delta, ∀ X Y,
    hessian p X Y = inner ℝ (ambientStandardVector i)
      (ImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm F p X Y :
        Ambient3)
  weak_second_reading : ∀ n a c,
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) fn)
      (fun z ↦ firstCoeff n a ((extChartAt I (centres n)).symm z))
      (fun z ↦ rawSecondCoeff n a c ((extChartAt I (centres n)).symm z))
      (b a) (b c) (V n)
  value_mem : MemLp fn 2 (MS.mu0 I mu b rho delta)
  gradientInvariant_mem : MemLp (intrinsicCotangentNorm (I := I) gradient) 2
    (MS.mu1 I mu b rho delta)
  hessianInvariant_mem : MemLp
    (pullbackIntrinsicHessianHilbertSchmidtNorm I F hE hessian) 2
    (MS.mu2 I mu b rho delta)

/-- Exact constructor of the route-A skeleton from the full semantic package. -/
noncomputable def CoordinateSemanticInvariantWeakW22Package.toRepairedCarrierSkeleton
    {rho : M → ℝ} {delta : ℝ} {hE : Module.finrank ℝ E = 2}
    {F : C2Immersion (M := M) I} {i : Fin 3}
    {centres : ℕ → M} {V : ℕ → Set E}
    (S : CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V) :
    RepairedCoordinateWeakW22CarrierSkeleton I mu b rho delta hE F i centres V :=
  { fn := F.immersionCoordinate i
    gradient := S.d1.glued.field
    hessian := S.d2.glued.field
    firstCoeff := S.d2.glued.firstCoeff
    rawSecondCoeff := S.d2.glued.secondCoeff
    fn_eq_coordinate := rfl
    gradient_ae_eq_actual := S.gradient_ae_eq_coordinateDifferential I mu b
    hessian_ae_eq_actual := S.hessian_ae_eq_coordinateIntrinsicHessian I mu b
    hessian_ae_eq_gauss := S.hessian_ae_eq_gauss I mu b
    weak_second_reading := S.d2.weak_reading
    value_mem := S.value_mem
    gradientInvariant_mem := S.d1.weakNorm_memLp
    hessianInvariant_mem :=
      (coordinateWeakD2PackageToInvariantInput
        I mu b rho delta F i hE centres V S.d1 S.d2).hessianNorm_memLp }

/-- Finite regular ends and a compact core supply the actual coordinate value slot. -/
noncomputable def coordinateSemanticInvariantWeakW22PackageOfFiniteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E)
    (P : CoordinateWeakD1Package I mu b rho delta F i centres V)
    (Q : CoordinateWeakD2Package F mu (MS.mu2 I mu b rho delta) i b hE centres V
      (fun n ↦ CoordinateWeakD1.chartPatch I (centres n) (V n)))
    {kappa : Type*} [Fintype kappa]
    (ends : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((ends e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V :=
  { d1 := P
    d2 := Q
    value_mem := immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds
      I mu b rho delta hrho hrhop cov hE hcov F ends hK hendCover hdelta i }

/-- Simultaneous actual-coordinate invariant weak-W22 packages for all three ambient coordinates. -/
noncomputable def allCoordinateSemanticInvariantWeakW22PackagesOfFiniteLiteralGraphEnds
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I) (centres : ℕ → M) (V : ℕ → Set E)
    (P : ∀ i : Fin 3, CoordinateWeakD1Package I mu b rho delta F i centres V)
    (Q : ∀ i : Fin 3,
      CoordinateWeakD2Package F mu (MS.mu2 I mu b rho delta) i b hE centres V
        (fun n ↦ CoordinateWeakD1.chartPatch I (centres n) (V n)))
    {kappa : Type*} [Fintype kappa]
    (ends : kappa → LiteralRegularGraphEndDatum I mu b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((ends e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    ∀ i : Fin 3,
      CoordinateSemanticInvariantWeakW22Package I mu b rho delta hE F i centres V :=
  fun i ↦ coordinateSemanticInvariantWeakW22PackageOfFiniteLiteralGraphEnds
    I mu b rho delta hrho hrhop cov hE hcov F i centres V (P i) (Q i)
      ends hK hendCover hdelta

end SteklovLean.CoordinateSemanticInvariantWeakW22

section AxiomCheck

/-- info: 'SteklovLean.CoordinateSemanticInvariantWeakW22.coordinateWeakD2PackageToInvariantInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticInvariantWeakW22.coordinateWeakD2PackageToInvariantInput

/-- info: 'SteklovLean.CoordinateSemanticInvariantWeakW22.CoordinateSemanticInvariantWeakW22Package.toInvariantPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticInvariantWeakW22.CoordinateSemanticInvariantWeakW22Package.toInvariantPackage

/-- info: 'SteklovLean.CoordinateSemanticInvariantWeakW22.CoordinateSemanticInvariantWeakW22Package.toRepairedCarrierSkeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticInvariantWeakW22.CoordinateSemanticInvariantWeakW22Package.toRepairedCarrierSkeleton

/-- info: 'SteklovLean.CoordinateSemanticInvariantWeakW22.allCoordinateSemanticInvariantWeakW22PackagesOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateSemanticInvariantWeakW22.allCoordinateSemanticInvariantWeakW22PackagesOfFiniteLiteralGraphEnds

end AxiomCheck
