module

public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.CompactChartConvergence

@[expose] public section

/-! # Local L2 control of intrinsic Riemannian coordinate loads -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCoordinateLoadL2

open RiemannianChartArea FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The intrinsic area density pulled back by a chart inverse is continuous
on every compact subset of the chart target. -/
theorem area_continuous (c : M) {K : Set E}
    (hKT : K ⊆ (extChartAt I c).target) :
    ContinuousOn (fun z ↦ area I b c ((extChartAt I c).symm z)) K := by
  exact (continuousOn_area I b c).comp
    ((continuousOn_extChartAt_symm c).mono hKT) (fun z hz ↦ by
      simpa only [extChartAt_source] using
        (extChartAt I c).map_target (hKT hz))

/-- A compact physical L2 load becomes an area-weighted local L2 source in
every intrinsic chart. -/
theorem on_compact {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    MemLp (fun z ↦ area I b c ((extChartAt I c).symm z) *
      (S.indicator ρ) ((extChartAt I c).symm z)) 2 (μ.restrict K) := by
  have hglobal : MemLp (S.indicator ρ) 2
      (Pointwise.riemannianMeasure I μ b) :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hρ
  have hl := hglobal.restrict (s := (extChartAt I c).symm '' K)
  have ht : Tendsto (fun _ : ℕ ↦ (eLpNorm (fun x ↦
      (S.indicator ρ) x - (S.indicator ρ) x) 2
      ((Pointwise.riemannianMeasure I μ b).restrict
        ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0) := by
    simp
  have hm := (CompactChartConvergence.original I μ b c hK hKT
    (fun _ : ℕ ↦ hl) hl ht).1
  exact WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    hm hK (area_continuous I b c hKT)

end SteklovLean.RiemannianCoordinateLoadL2

/-- info: 'SteklovLean.RiemannianCoordinateLoadL2.area_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLoadL2.area_continuous

/-- info: 'SteklovLean.RiemannianCoordinateLoadL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCoordinateLoadL2.on_compact
