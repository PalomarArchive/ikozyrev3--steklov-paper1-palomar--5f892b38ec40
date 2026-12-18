module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.FiniteCollarW22Approximation
public import SteklovLean.ChartLocalH2
public import SteklovLean.InducedLeviChristoffelTransition

@[expose] public section

/-!
# Constructing the finite-chart W22 approximation contract

This module discharges the analytic and measure-theoretic fields of
`FiniteCollarW22ChartContract` from existing concrete chart data.  The partition multipliers are
actual `chartPush`es of smooth compactly supported cutoffs.  Their weak first and ordered second
derivatives are produced by the proved weak Leibniz rule, and the target measures are the actual
Riemannian weighted chart measures.  Their domination constants, and the common bound for the
actual chart Christoffel coefficients, are extracted from compactness rather than assumed.

The construction is deliberately an interior-chart construction: its compact buffers lie in
`chartU`, hence in `interior (range I)`.  For a collar meeting `I.boundary M`, the remaining
geometric input is a bounded `W22` extension from a half-space chart to a full Euclidean
neighbourhood.  That extension operator now exists:
`HalfSpaceW22ExtensionOperator.jetExtension : W22Jet →ₗ[ℝ] W22Jet` with the derived operator-norm
bound `fullJetNorm_jetExtension_le`, and `HalfSpaceW22SeamClosure.UpperGreenW22Data.toWholePlaneWeakW22`
turning an upper-half-plane Green carrier into a whole-plane weak `W²,²` graph datum.  The
boundary-meeting-chart analogue of this constructor is `HalfSpaceCollarW22Connector`: it composes
that reflection/seam extension with the collar pullback and lands
`collarW22Energy_toWholePlaneWeakW22_le`, bounding the flat `GraphBase`-collar three-slot `W²,²`
energy — in the exact slot shape consumed by
`CurvedCollarW22Transport.eLpNorm_flat_collarW22_le_curved_derived` — by the finite
reflection-Jacobian-weighted upper-half `L²` data.  This module is not modified to depend on it; the
connector is the additive boundary-chart counterpart.
-/

open Bundle Manifold MeasureTheory Set
open scoped Manifold ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.FiniteCollarW22ContractConstructor

open SteklovLean
open SteklovLean.ChartLocalH2
open SteklovLean.ClosableManifold
open SteklovLean.FiniteCollarW22Approximation
open SteklovLean.InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Scalar basis coefficient of the Christoffel operator of an actual bundled connection. -/
def actualChartChristoffelCoeff
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (centre : M) (i j k : Fin 2) (x : E) : ℝ :=
  b.coord k (chartChristoffel cov centre ((extChartAt I centre).symm x) (b i) (b j))

/--
Concrete finite interior-chart data consumed by the constructor.

`local_w22` is the already existing weighted one-chart predicate, not a density or approximation
premise.  `christoffel_continuous` is regularity of the displayed actual connection coefficient;
compact boundedness is derived below.  The three measures in `local_w22` are exactly the chart
pullbacks of the paper weights.
-/
structure FiniteInteriorChartW22Data {κ : Type*} [Fintype κ] [DecidableEq κ]
    (rho : M → ℝ) (delta : ℝ)
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p)) (f : M → ℝ) where
  centre : κ → M
  cutoff : κ → E → ℝ
  buffer : κ → Set E
  buffer_compact : ∀ a, IsCompact (buffer a)
  cutoff_smooth : ∀ a, ContDiff ℝ ∞ (cutoff a)
  cutoff_compact : ∀ a, HasCompactSupport (cutoff a)
  cutoff_support_interior : ∀ a, tsupport (cutoff a) ⊆ interior (buffer a)
  buffer_subset_chartU : ∀ a, buffer a ⊆ chartU I (centre a)
  partition_on_support : ∀ p ∈ tsupport f,
    ∑ a, ChartPush.chartPush I (centre a) (cutoff a) p = 1
  local_w22 : ∀ a, HasWeightedChartH2 I mu
    (ChartTransport.chartWeightedMeasure I mu b (centre a) rho (2 * delta))
    (ChartTransport.chartWeightedMeasure I mu b (centre a) rho (2 * delta + 2))
    (ChartTransport.chartWeightedMeasure I mu b (centre a) rho (2 * delta + 4))
    (centre a) f
  christoffel_continuous : ∀ a i j k,
    Continuous (actualChartChristoffelCoeff I b cov (centre a) i j k)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {rho : M → ℝ} {delta : ℝ}
  (cov : CovariantDerivative I E (fun p : M => TangentSpace I p)) (f : M → ℝ)
  (D : FiniteInteriorChartW22Data (κ := κ) I mu b rho delta cov f)

/-- The actual weighted measure in slot `t`, restricted to the fixed compact chart buffer. -/
def bufferedChartMeasure (a : κ) (t : ℝ) : Measure E :=
  (ChartTransport.chartWeightedMeasure I mu b (D.centre a) rho t).restrict (D.buffer a)

/-- The actual Christoffel coefficient, localized only outside the buffer seen by the measures. -/
def bufferedChristoffelCoeff (a : κ) (i j k : Fin 2) : E → ℝ :=
  (D.buffer a).indicator (actualChartChristoffelCoeff I b cov (D.centre a) i j k)

omit [T2Space M] in
set_option maxHeartbeats 1000000 in
/--
The load-bearing constructor.  It derives a complete finite-chart approximation contract from
the concrete cutoffs, weighted chart witnesses, and actual connection.

The first target measure is the sum of the first- and second-weight chart measures.  This is
intentional: it simultaneously controls the intrinsic gradient slot and the lower-order term in
the Christoffel correction, and makes `second_measure_le_first` a theorem of measures.
-/
theorem exists_finiteCollarW22ChartContract
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ∃ C : FiniteCollarW22ChartContract (ι := Fin 2) (κ := κ) I mu b f,
      C.centre = D.centre ∧
      C.chi = (fun a => ChartPush.chartPush I (D.centre a) (D.cutoff a)) ∧
      C.valueMeasure = (fun a => bufferedChartMeasure I mu b cov f D a (2 * delta)) ∧
      C.firstMeasure = (fun a _ =>
        bufferedChartMeasure I mu b cov f D a (2 * delta + 2) +
          bufferedChartMeasure I mu b cov f D a (2 * delta + 4)) ∧
      C.secondMeasure = (fun a _ _ =>
        bufferedChartMeasure I mu b cov f D a (2 * delta + 4)) ∧
      ∀ a i j k x, x ∈ D.buffer a →
        C.Gamma a i j k x = actualChartChristoffelCoeff I b cov (D.centre a) i j k x := by
  classical
  have hbufferTarget (a : κ) : D.buffer a ⊆ (extChartAt I (D.centre a)).target :=
    (D.buffer_subset_chartU a).trans (ChartPush.chartU_subset_target' I (D.centre a))
  choose C0 hC0pos hC0 using fun a =>
    ChartTransport.chartWeightedMeasure_restrict_le_smul I mu b (D.centre a)
      hrho hrhop (2 * delta) (D.buffer_compact a) (hbufferTarget a)
  choose C1 hC1pos hC1 using fun a =>
    ChartTransport.chartWeightedMeasure_restrict_le_smul I mu b (D.centre a)
      hrho hrhop (2 * delta + 2) (D.buffer_compact a) (hbufferTarget a)
  choose C2 hC2pos hC2 using fun a =>
    ChartTransport.chartWeightedMeasure_restrict_le_smul I mu b (D.centre a)
      hrho hrhop (2 * delta + 4) (D.buffer_compact a) (hbufferTarget a)
  have Hproduct (a : κ) : HasChartH2 I mu (D.centre a)
      (fun p => ChartPush.chartPush I (D.centre a) (D.cutoff a) p * f p) :=
    HasWeightedChartH2.mul_chartPush_cutoff_toHasChartH2_chartWeightedMeasure
      I mu b rho delta (D.centre a) (D.local_w22 a) hrho hrhop
      (D.cutoff_smooth a) (D.cutoff_compact a)
      ((D.cutoff_support_interior a).trans
        (interior_subset.trans (D.buffer_subset_chartU a)))
  choose first second hvalue hfirst hsecond hweak using Hproduct
  choose B hB using fun a i j k =>
    (D.buffer_compact a).exists_bound_of_continuousOn
      (D.christoffel_continuous a i j k).abs.continuousOn
  let GammaBound : κ → ℝ := fun a =>
    ∑ q : Fin 2 × Fin 2 × Fin 2, (|B a q.1 q.2.1 q.2.2| + 1)
  have hGammaBoundNonneg (a : κ) : 0 ≤ GammaBound a := by
    dsimp [GammaBound]
    positivity
  have hGammaBound (a : κ) (i j k : Fin 2) (x : E) :
      |bufferedChristoffelCoeff I mu b cov f D a i j k x| ≤ GammaBound a := by
    by_cases hx : x ∈ D.buffer a
    · rw [bufferedChristoffelCoeff, Set.indicator_of_mem hx]
      calc
        |actualChartChristoffelCoeff I b cov (D.centre a) i j k x| ≤ B a i j k :=
          by simpa [Real.norm_eq_abs] using hB a i j k x hx
        _ ≤ |B a i j k| + 1 := by linarith [le_abs_self (B a i j k)]
        _ ≤ GammaBound a := by
          dsimp [GammaBound]
          exact Finset.single_le_sum
            (s := Finset.univ)
            (f := fun q : Fin 2 × Fin 2 × Fin 2 => |B a q.1 q.2.1 q.2.2| + 1)
            (fun q _ => by positivity) (Finset.mem_univ (i, j, k))
    · rw [bufferedChristoffelCoeff, Set.indicator_of_notMem hx, abs_zero]
      exact hGammaBoundNonneg a
  have hdom0 (a : κ) : bufferedChartMeasure I mu b cov f D a (2 * delta) ≤
      ENNReal.ofReal (C0 a) • mu := by
    exact (hC0 a).trans
      (smul_le_smul_left (ENNReal.ofReal (C0 a)) Measure.restrict_le_self)
  have hdom1 (a : κ) :
      bufferedChartMeasure I mu b cov f D a (2 * delta + 2) +
          bufferedChartMeasure I mu b cov f D a (2 * delta + 4) ≤
        (ENNReal.ofReal (C1 a) + ENNReal.ofReal (C2 a)) • mu := by
    calc
      _ ≤ ENNReal.ofReal (C1 a) • mu + ENNReal.ofReal (C2 a) • mu :=
        add_le_add
          ((hC1 a).trans
            (smul_le_smul_left (ENNReal.ofReal (C1 a)) Measure.restrict_le_self))
          ((hC2 a).trans
            (smul_le_smul_left (ENNReal.ofReal (C2 a)) Measure.restrict_le_self))
      _ = _ := (add_smul _ _ _).symm
  have hdom2 (a : κ) : bufferedChartMeasure I mu b cov f D a (2 * delta + 4) ≤
      ENNReal.ofReal (C2 a) • mu := by
    exact (hC2 a).trans
      (smul_le_smul_left (ENNReal.ofReal (C2 a)) Measure.restrict_le_self)
  let C : FiniteCollarW22ChartContract (ι := Fin 2) (κ := κ) I mu b f :=
    { centre := D.centre
      chi := fun a => ChartPush.chartPush I (D.centre a) (D.cutoff a)
      S := fun a => tsupport (D.cutoff a)
      K := D.buffer
      S_compact := D.cutoff_compact
      S_subset_interior_K := D.cutoff_support_interior
      K_subset_chartU := D.buffer_subset_chartU
      partition_on_support := D.partition_on_support
      piece_zero_off := by
        intro a p hp
        have hz : ChartPush.chartPush I (D.centre a) (D.cutoff a) p = 0 :=
          CompactReturn.chartPush_eq_zero_off_chartPiece I (D.centre a) (Set.Subset.rfl) hp
        simp [hz]
      first := fun a i => first a (b i)
      rawSecond := fun a i j => second a (b i) (b j)
      value_memLp := hvalue
      first_memLp := fun a i => hfirst a (b i)
      rawSecond_memLp := fun a i j => hsecond a (b i) (b j)
      weak_first := fun a i => (hweak a (b i) (b i)).1
      weak_second := fun a i j => (hweak a (b i) (b j)).2
      valueMeasure := fun a => bufferedChartMeasure I mu b cov f D a (2 * delta)
      firstMeasure := fun a _ =>
        bufferedChartMeasure I mu b cov f D a (2 * delta + 2) +
          bufferedChartMeasure I mu b cov f D a (2 * delta + 4)
      secondMeasure := fun a _ _ => bufferedChartMeasure I mu b cov f D a (2 * delta + 4)
      valueConstant := fun a => ENNReal.ofReal (C0 a)
      firstConstant := fun a _ => ENNReal.ofReal (C1 a) + ENNReal.ofReal (C2 a)
      secondConstant := fun a _ _ => ENNReal.ofReal (C2 a)
      value_measure_le := hdom0
      first_measure_le := fun a _ => hdom1 a
      second_measure_le := fun a _ _ => hdom2 a
      second_measure_le_first := fun a _ _ _ => Measure.le_add_left le_rfl
      Gamma := fun a i j k => bufferedChristoffelCoeff I mu b cov f D a i j k
      GammaBound := GammaBound
      GammaBound_nonneg := hGammaBoundNonneg
      Gamma_bound := hGammaBound
      Gamma_measurable := by
        intro a i j k
        exact (D.christoffel_continuous a i j k).aestronglyMeasurable.indicator
          (D.buffer_compact a).measurableSet }
  refine ⟨C, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a i j k x hx
  exact Set.indicator_of_mem hx _

end SteklovLean.FiniteCollarW22ContractConstructor

section AxiomCheck
/-- info: 'SteklovLean.FiniteCollarW22ContractConstructor.exists_finiteCollarW22ChartContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCollarW22ContractConstructor.exists_finiteCollarW22ChartContract
end AxiomCheck
