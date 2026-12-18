module

public import SteklovLean.FullChartH32PoissonPlateauPush
public import SteklovLean.FinitePoissonFieldAlgebra
public import SteklovLean.WeakW12Classical
public import SteklovLean.MeasureFinite

@[expose] public section

/-! # Intrinsic weak W¹˒² carriers for the finite Poisson collar

The finite Poisson collar functions used in the boundary construction are
globally smooth and compactly supported.  This file places those literal
functions in the weak `W¹˒²` carrier of an arbitrary continuous Riemannian
metric.  In particular, no immersion or induced metric is used.

The definitions retain the original scalar and its genuine manifold
differential.  They are the concrete finite approximants to which the
intrinsic compact trace and harmonic Robin lift can later be applied.
-/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonW12Carrier

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet
open FiniteDataPoissonTruncation FinitePoissonFieldAlgebra
open WeakW12Carrier WeakW12Classical

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)
  {rho : M → ℝ} {delta : ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- One literal plateau-localized finite Poisson function, regarded as an
element of the classical intrinsic `W¹˒²` core. -/
def localClassical {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    MS.C1dT (I e) mu (b e) rho delta := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 (I e) mu (b e) rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu0 (I e) mu (b e) rho delta hrho hpos
  letI : IsFiniteMeasureOnCompacts (MS.mu1 (I e) mu (b e) rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu1 (I e) mu (b e) rho delta hrho hpos
  exact ⟨surfacePlateauLocalPoisson e C P Q R ha scale g N i,
    ContGrad.mem_C1d_of_contMDiff (I e) mu (b e) rho delta
      ((surfacePlateauLocalPoisson_smooth e C P Q R ha scale g N i).of_le
        (by norm_num))
      (surfacePlateauLocalPoisson_compactSupport e C P Q R ha scale g N i)⟩

/-- The weak carrier of one finite Poisson patch. -/
def localWeak {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    Carrier (I e) mu (b e) rho delta :=
  toWeakRaw (I e) mu (b e)
    (localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i)

/-- The intrinsic weak carrier keeps the exact finite Poisson scalar and its
actual manifold differential. -/
theorem raw_localWeak {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    raw (I e) mu (b e) (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i) =
      (surfacePlateauLocalPoisson e C P Q R ha scale g N i,
        mvfderiv (I e) (surfacePlateauLocalPoisson e C P Q R ha scale g N i)) := by
  exact raw_toWeakRaw (I e) mu (b e)
    (localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i)

/-- Subtraction of boundary data is literal subtraction of the corresponding
classical local collars. -/
theorem localClassical_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g h : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localClassical e mu C P Q R (delta := delta) hrho hpos ha scale (g - h) N i =
      localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i -
        localClassical e mu C P Q R (delta := delta) hrho hpos ha scale h N i := by
  apply Subtype.ext
  exact surfacePlateauLocalPoisson_sub e C P Q R ha scale g h N i

/-- The intrinsic weak local collar is linear under subtraction. -/
theorem localWeak_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g h : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    localWeak e mu C P Q R (delta := delta) hrho hpos ha scale (g - h) N i =
      localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i -
        localWeak e mu C P Q R (delta := delta) hrho hpos ha scale h N i := by
  change (toWeakRawLinear (I e) mu (b e))
      (localClassical e mu C P Q R (delta := delta) hrho hpos ha scale (g - h) N i) = _
  rw [localClassical_sub]
  exact (toWeakRawLinear (I e) mu (b e)).map_sub _ _

/-- A later frequency window applied to already truncated data gives the
same intrinsic weak local carrier as the smaller window. -/
theorem localWeak_poissonTruncData_of_le {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) (i : Fin r) :
    localWeak e mu C P Q R (delta := delta) hrho hpos ha scale
        (poissonTruncData g N) L i =
      localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i := by
  apply Subtype.ext
  change raw (I e) mu (b e)
      (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale
        (poissonTruncData g N) L i) =
    raw (I e) mu (b e)
      (localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i)
  rw [raw_localWeak, raw_localWeak]
  apply Prod.ext
  · exact surfacePlateauLocalPoisson_poissonTruncData_of_le
      e C P Q R ha scale g hNL i
  · exact congrArg (mvfderiv (I e))
      (surfacePlateauLocalPoisson_poissonTruncData_of_le
        e C P Q R ha scale g hNL i)

/-- The full finite Poisson sum in the classical intrinsic `W¹˒²` core. -/
def sumClassical {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    MS.C1dT (I e) mu (b e) rho delta := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 (I e) mu (b e) rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu0 (I e) mu (b e) rho delta hrho hpos
  letI : IsFiniteMeasureOnCompacts (MS.mu1 (I e) mu (b e) rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu1 (I e) mu (b e) rho delta hrho hpos
  exact ⟨surfacePlateauPoissonSum e C P Q R ha scale g N,
    ContGrad.mem_C1d_of_contMDiff (I e) mu (b e) rho delta
      ((surfacePlateauPoissonSum_contMDiff e C P Q R ha scale g N).of_le
        (by norm_num))
      (surfacePlateauPoissonSum_compactSupport e C P Q R ha scale g N)⟩

/-- The full finite Poisson sum as an intrinsic weak `W¹˒²` carrier. -/
def sumWeak {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    Carrier (I e) mu (b e) rho delta :=
  toWeakRaw (I e) mu (b e)
    (sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N)

/-- The finite-sum carrier also retains the exact scalar and differential. -/
theorem raw_sumWeak {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    raw (I e) mu (b e) (sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N) =
      (surfacePlateauPoissonSum e C P Q R ha scale g N,
        mvfderiv (I e) (surfacePlateauPoissonSum e C P Q R ha scale g N)) := by
  exact raw_toWeakRaw (I e) mu (b e)
    (sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N)

/-- The classical carrier of the finite family is exactly the finite sum of
the local classical carriers. -/
theorem sumClassical_eq_sum {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N =
      ∑ i, localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i := by
  apply Subtype.ext
  change MS.C1dT.fn (I e) mu (b e) rho delta
      (sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N) =
    MS.C1dT.fn (I e) mu (b e) rho delta
      (∑ i, localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i)
  rw [show MS.C1dT.fn (I e) mu (b e) rho delta
      (sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N) =
      surfacePlateauPoissonSum e C P Q R ha scale g N from rfl]
  rw [show MS.C1dT.fn (I e) mu (b e) rho delta
      (∑ i, localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i) =
      ∑ i, MS.C1dT.fn (I e) mu (b e) rho delta
        (localClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N i) by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => exact MS.C1dT.fn_zero (I e) mu (b e) rho delta
    | @insert i s hi ih => rw [Finset.sum_insert hi, MS.C1dT.fn_add, ih, Finset.sum_insert hi]]
  rfl

/-- The weak carrier of the finite family is exactly the sum of the local
weak carriers. -/
theorem sumWeak_eq_sum {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N =
      ∑ i, localWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N i := by
  change (toWeakRawLinear (I e) mu (b e))
      (sumClassical e mu C P Q R (delta := delta) hrho hpos ha scale g N) = _
  rw [sumClassical_eq_sum, map_sum]
  rfl

/-- Subtraction of full finite boundary data is literal subtraction of the
corresponding finite-sum weak carriers. -/
theorem sumWeak_sub {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g h : Data r (3 / 2)) (N : ℕ) :
    sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale (g - h) N =
      sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N -
        sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale h N := by
  simp only [sumWeak_eq_sum, localWeak_sub, Finset.sum_sub_distrib]

/-- A later Fourier collar minus level `N` is the later collar of the
omitted datum.  This is the exact algebraic identity needed for the Cauchy
estimate. -/
theorem sumWeak_sub_eq_tail {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) {N L : ℕ} (hNL : N ≤ L) :
    sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale g L -
        sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale g N =
      sumWeak e mu C P Q R (delta := delta) hrho hpos ha scale
        (g - poissonTruncData g N) L := by
  rw [sumWeak_eq_sum, sumWeak_eq_sum, sumWeak_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [localWeak_sub]
  rw [localWeak_poissonTruncData_of_le e mu C P Q R hrho hpos ha scale g hNL i]

end SteklovLean.RiemannianPoissonW12Carrier

/-- info: 'SteklovLean.RiemannianPoissonW12Carrier.raw_localWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Carrier.raw_localWeak

/-- info: 'SteklovLean.RiemannianPoissonW12Carrier.raw_sumWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Carrier.raw_sumWeak

/-- info: 'SteklovLean.RiemannianPoissonW12Carrier.sumWeak_sub_eq_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonW12Carrier.sumWeak_sub_eq_tail
