module

public import SteklovLean.ImmersionFluxDerivatives
public import SteklovLean.ClosableManifold

@[expose] public section

/-! # The actual flux coefficients on the open chart test domain
The coefficients are C1 only locally; no global extension or higher regularity
of the immersion is assumed. Their derivatives are ordinary partial derivatives
on the original open chart domain used by the weak Sobolev graph.
-/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionChartFluxCalculus
open ImmersionCoordinates ImmersionChartConormal ImmersionChartFlux
open ImmersionMetricDerivatives ImmersionFluxDerivatives ChartDirectionalDerivative
open ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Symmetry belongs to the actual area-weighted inverse matrix. -/
theorem fluxCoeff_symm (p : M) (hp : p ∈ (chartAt H c).source) (i j : Fin 2) :
    fluxCoeff F b c i j p = fluxCoeff F b c j i p := by
  rw [fluxCoeff_eq_adjugate_div F b c p hp, fluxCoeff_eq_adjugate_div F b c p hp]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, gram, metricCoeff_symm F b c p 1 0]

omit [T2Space M] in
/-- The actual flux coefficients are valid C1 weak multipliers on the whole chartU. -/
theorem contDiffOn_fluxCoeff (i j : Fin 2) :
    ContDiffOn ℝ 1 ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) (chartU I c) := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hi : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I c).symm (chartU I c) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c).mono (chartU_subset_target I c)
  intro z hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  exact ((contMDiffAt_fluxCoeff F b c _ hp i j).comp z
    (hi.contMDiffAt ((isOpen_chartU I c).mem_nhds hz))).contDiffAt.contDiffWithinAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- On the open test domain there is no distinction between within and ordinary derivatives. -/
theorem fderiv_fluxCoeff {z : E} (hz : z ∈ chartU I c) (i j k : Fin 2) :
    fderiv ℝ ((fluxCoeff F b c j k) ∘ (extChartAt I c).symm) z (b i) =
      D I b c i (fluxCoeff F b c j k) ((extChartAt I c).symm z) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  rw [eq_fderivWithin I b c hp
    ((contMDiffAt_fluxCoeff F b c _ hp j k).mdifferentiableAt (by simp)),
    (extChartAt I c).right_inv hz.1,
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2)]

/-- The contracted identity uses the same ordinary partial derivatives as weak Leibniz. -/
theorem divergence_fluxCoeff_interior {z : E} (hz : z ∈ chartU I c) (j : Fin 2) :
    (∑ i, fderiv ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) z (b i)) =
      -(∑ i, ∑ k, fluxCoeff F b c i k ((extChartAt I c).symm z) *
        gamma F b c j i k ((extChartAt I c).symm z)) := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  simpa only [fderiv_fluxCoeff F b c hz] using divergence_fluxCoeff F b c _ hp j

end SteklovLean.ImmersionChartFluxCalculus

/-- info: 'SteklovLean.ImmersionChartFluxCalculus.fluxCoeff_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFluxCalculus.fluxCoeff_symm

/-- info: 'SteklovLean.ImmersionChartFluxCalculus.contDiffOn_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFluxCalculus.contDiffOn_fluxCoeff

/-- info: 'SteklovLean.ImmersionChartFluxCalculus.fderiv_fluxCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFluxCalculus.fderiv_fluxCoeff

/-- info: 'SteklovLean.ImmersionChartFluxCalculus.divergence_fluxCoeff_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartFluxCalculus.divergence_fluxCoeff_interior
