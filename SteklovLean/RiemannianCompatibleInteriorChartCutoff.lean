module

public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.LocalWeakSecondCutoff

@[expose] public section

/-!
# Localizing intrinsic Riemannian-compatible functions for a new chart

All global weak source data are constructed from the original local weak
contract. The cutoff lies in the open interior of a full chart. This supplies
the global hypotheses of the nonlinear chart transport theorem without assuming
weak differentiability in any newly selected target chart.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleInteriorChartCutoff

open GenuineWeakW22 InvariantWeakW22
open WeakDeriv ClosableManifold ChartLocalH2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (n : ℕ) (ψ : E → ℝ)


variable (u : RiemannianCompatibleWeakW22.CompatibleWeakW22 I μ b rho δ hE (C.fullAtlas I))

/-- The original scalar localized by an actual chart-supported multiplier. -/
def scalar (p : M) : ℝ :=
  ChartPush.chartPush I (C.centres n) ψ p * (InvariantWeakW22T.raw I μ b u.1).fn p

/-- The localized original first coefficient in the source chart. -/
def first (i : Fin 2) : E → ℝ :=
  LocalWeakSecondCutoff.first ψ
    (chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn)
    (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i) (b i)

/-- The localized original ordered second coefficient in the source chart. -/
def second (i j : Fin 2) : E → ℝ :=
  LocalWeakSecondCutoff.second ψ
    (chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn)
    (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i)
    (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j)
    (rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j) (b i) (b j)

/-- Global source weak derivatives and global L² slots follow from the
intrinsic compatible local weak graph and the support of the smooth cutoff. -/
theorem global_jet (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ WeakW22Atlas.testDomain I (C.fullAtlas I) n) :
    (∀ i j, HasWeakSecondLineDerivAt μ
      (chartRep I (C.centres n) (scalar I μ b rho δ hE C n ψ u))
      (first I μ b rho δ hE C n ψ u i) (second I μ b rho δ hE C n ψ u i j) (b i) (b j)) ∧
    MemLp (chartRep I (C.centres n) (scalar I μ b rho δ hE C n ψ u)) 2 μ ∧
    (∀ i, MemLp (first I μ b rho δ hE C n ψ u i) 2 μ) ∧
    (∀ i j, MemLp (second I μ b rho δ hE C n ψ u i j) 2 μ) := by
  have hu := InvariantWeakW22T.data I μ b u.1
  have H (i j : Fin 2) := hu.weak_reading n i j
  have Hw (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn)
      (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j)
      (b j) (WeakW22Atlas.testDomain I (C.fullAtlas I) n) := by
    refine ⟨(H j j).1.1, ?_⟩
    intro K hK hKU
    exact ⟨((H j j).2 K hK hKU).1, ((H j j).2 K hK hKU).2.1⟩
  have HG (i j : Fin 2) := LocalWeakSecondCutoff.global_jet
    (WeakW22Atlas.isOpen_testDomain I (C.fullAtlas I) n) (H i j) (Hw j) hψ hψc hs
  have he : chartRep I (C.centres n) (scalar I μ b rho δ hE C n ψ u) =
      fun z ↦ ψ z * chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z :=
    chartRep_chartPush_mul I (C.centres n) ψ _
  refine ⟨?_, ?_, fun i ↦ (HG i 0).2.2.1, fun i j ↦ (HG i j).2.2.2⟩
  · intro i j
    rw [he]
    exact (HG i j).1
  · rw [he]
    exact (HG 0 0).2.1

/-- Localization retains the original scalar wherever the chart cutoff is one. -/
theorem scalar_eq_of_one {p : M} (hp : p ∈ (extChartAt I (C.centres n)).source)
    (hψ : ψ (extChartAt I (C.centres n) p) = 1) :
    scalar I μ b rho δ hE C n ψ u p = (InvariantWeakW22T.raw I μ b u.1).fn p := by
  have hp' : p ∈ (chartAt H (C.centres n)).source := by simpa only [extChartAt_source] using hp
  simp only [scalar, ChartPush.chartPush_eq_of_mem I (C.centres n) ψ hp', hψ, one_mul]

end SteklovLean.RiemannianCompatibleInteriorChartCutoff

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartCutoff.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartCutoff.scalar

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartCutoff.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartCutoff.first

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartCutoff.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartCutoff.second

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartCutoff.global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartCutoff.global_jet

/-- info: 'SteklovLean.RiemannianCompatibleInteriorChartCutoff.scalar_eq_of_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorChartCutoff.scalar_eq_of_one

end AxiomCheck
