module

public import SteklovLean.CompatibleWeakTraceW12Local
public import SteklovLean.FullChartGlobalL2Traces
public import SteklovLean.WeakW12TraceCompatibility

@[expose] public section

/-! # The original physical second-order trace factors through full weak W12
Both old physical trace constructions are retained. Their actual patch readings
prove the global operator equality, and geometry supplies all required readings.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompatibleWeakTraceW12Global
open ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartBoundaryTransition FullChartGlobalBoundaryMeasure
open FullChartCompactBoundaryCompatibility

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "I" => (ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e)
local notation "b" => halfSpaceBasis e
local notation "X2" => Domain e μ C F rho δ hE
local notation "L" => CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos

/-- The two existing local operators give exactly the same line L2 class. -/
theorem patchTrace_eq (P : Patch I C) (x : X2) :
    valueTrace e μ C F rho δ hE hrho hpos P x =
      WeakW12GlobalTrace.patchTrace e μ C hrho hpos P (L x) :=
  CompatibleWeakTraceW12Local.coordinateTrace_eq e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    P.modelPoint P.support_interior P.modelPoint_mem_frontier x

variable (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

/-- Every existing second-order value operator with the proved physical
readings is the full weak trace composed with the actual inclusion. -/
theorem value_eq_weak_trace
    (V N : X2 →L[ℝ] BoundaryL2 e C F hboundary)
    (hV : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary)
    (hT : WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T) :
    V = T.comp L := by
  obtain ⟨r, P, hcover⟩ := exists_finite_cover I C hboundary
  apply ContinuousLinearMap.ext
  intro x
  apply FiniteL2Gluing.unique (boundaryMeasure e C F hboundary) (fun i ↦ coreBoundary e C (P i))
  · rw [iUnion_coreBoundary e C P hcover]
    exact (boundaryMeasure_spec e C F hboundary).2.1
  · intro i
    have hv := (hV (P i) x).1
    rw [patchTrace_eq e μ C F rho δ hE hrho hpos (P i) x] at hv
    exact hv.trans (hT (P i) (L x)).symm

/-- The actual old and full weak physical operators, with their original readings. -/
def HasCompatibleTraces : Prop :=
    ∃ (V N : X2 →L[ℝ] BoundaryL2 e C F hboundary)
      (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T ∧
      IsCompactOperator T ∧ V = T.comp L ∧ IsCompactOperator V

/-- Both sets of original operators and all readings are constructed from
geometry. Their value traces coincide and the second-order physical value
trace is compact. No density, trace or compatibility is an input. -/
theorem exists_compatible_traces :
    ∃ (V N : X2 →L[ℝ] BoundaryL2 e C F hboundary)
      (T : WeakW12.Space I μ b rho δ →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N ∧
      WeakW12TraceCompatibility.Reads e μ C F hrho hpos hboundary T ∧
      IsCompactOperator T ∧ V = T.comp L ∧ IsCompactOperator V := by
  obtain ⟨V, N, _, _, _, hV⟩ :=
    FullChartGlobalL2Traces.exists_global_operators e μ C F rho δ hE hrho hpos hboundary
  obtain ⟨T, ⟨hc, hT⟩, _⟩ :=
    WeakW12TraceCompatibility.exists_unique_compact_trace e μ C F hrho hpos hboundary (δ := δ)
  have he := value_eq_weak_trace e μ C F rho δ hE hrho hpos hboundary V N hV T hT
  refine ⟨V, N, T, hV, hT, hc, he, ?_⟩
  rw [he]
  exact hc.comp_clm L

end SteklovLean.CompatibleWeakTraceW12Global

/-- info: 'SteklovLean.CompatibleWeakTraceW12Global.patchTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Global.patchTrace_eq

/-- info: 'SteklovLean.CompatibleWeakTraceW12Global.value_eq_weak_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Global.value_eq_weak_trace

/-- info: 'SteklovLean.CompatibleWeakTraceW12Global.HasCompatibleTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Global.HasCompatibleTraces

/-- info: 'SteklovLean.CompatibleWeakTraceW12Global.exists_compatible_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakTraceW12Global.exists_compatible_traces
