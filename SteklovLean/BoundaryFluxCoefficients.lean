module

public import SteklovLean.BoundaryCoordinateFlux

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryFluxCoefficients
open ImmersionCoordinates ImmersionChartConormal ImmersionChartFlux ImmersionFluxDerivatives
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The original normal principal coefficient is strictly positive even on
the geometric boundary, by the actual induced Gram matrix. -/
theorem normal_pos {p : M} (hp : p ∈ (chartAt H c).source) :
    0 < fluxCoeff F b c 0 0 p := by
  rw [fluxCoeff_eq_adjugate_div F b c p hp]
  simpa [Matrix.adjugate_fin_two, gram] using
    div_pos (metricCoeff_diag_pos F b c p hp 1) (area_pos F b c p hp)

/-- The original coefficients have C1 regularity within the full chart target,
without an extension of the metric across the boundary. -/
theorem contDiffOn_target (i j : Fin 2) :
    ContDiffOn ℝ 1 ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) (extChartAt I c).target := by
  intro z hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  exact ((contMDiffAt_fluxCoeff F b c _ hp i j).comp_contMDiffWithinAt z
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c z hz)).contDiffWithinAt

end SteklovLean.BoundaryFluxCoefficients

/-- info: 'SteklovLean.BoundaryFluxCoefficients.normal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxCoefficients.normal_pos

/-- info: 'SteklovLean.BoundaryFluxCoefficients.contDiffOn_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxCoefficients.contDiffOn_target
