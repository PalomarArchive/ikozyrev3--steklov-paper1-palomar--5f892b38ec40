module

public import SteklovLean.BoundaryFluxPlanarTransport

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryCombinationFlux
open PlanarFluxReflection ImmersionCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (L : Plane ≃L[ℝ] E) (c : M) (α : Fin 3 → ℝ)

def flux (z : Plane) : Plane := ∑ a, α a • BoundaryFluxPlanarTransport.flux F L c a z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- The same linear combination of genuine coordinate fluxes is C1 on the
entire relative chart target, including boundary points. -/
theorem contDiffOn_flux : ContDiffOn ℝ 1 (flux F L c α) (L ⁻¹' (extChartAt I c).target) := by
  apply ContDiffOn.sum
  intro a _
  exact (BoundaryFluxPlanarTransport.contDiffOn_flux F L c a).const_smul (α a)

/-- Minimality gives zero divergence of every fixed ambient coordinate
combination; a divergence equation for the combination is not an input. -/
theorem divergence_eq_zero (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : Plane} (hz : L z ∈ ClosableManifold.chartU I c) :
    divergence (fderiv ℝ (flux F L c α) z) = 0 := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hd (a : Fin 3) : DifferentiableAt ℝ (BoundaryFluxPlanarTransport.flux F L c a) z := by
    have hn : L ⁻¹' ClosableManifold.chartU I c ∈ 𝓝 z :=
      ((ClosableManifold.isOpen_chartU I c).preimage L.continuous).mem_nhds hz
    exact ((BoundaryFluxPlanarTransport.contDiffOn_flux F L c a).mono
      (fun y hy ↦ ClosableManifold.chartU_subset_target I c hy)).contDiffAt hn
      |>.differentiableAt (by norm_num)
  have hsum := fderiv_fun_sum (u := Finset.univ) (fun a _ ↦ (hd a).const_smul (α a))
  dsimp only [Pi.smul_apply] at hsum
  unfold flux
  rw [hsum]
  have he : divergence (∑ a, fderiv ℝ (α a • BoundaryFluxPlanarTransport.flux F L c a) z) =
      ∑ a, α a * divergence (fderiv ℝ (BoundaryFluxPlanarTransport.flux F L c a) z) := by
    simp_rw [fderiv_const_smul (hd _) ]
    simp [divergence, Fin.sum_univ_three, mul_add]
    ring
  rw [he]
  simp only [BoundaryFluxPlanarTransport.divergence_eq_zero F L c hE hminimal _ hz,
    mul_zero, Finset.sum_const_zero]

end SteklovLean.BoundaryCombinationFlux

/-- info: 'SteklovLean.BoundaryCombinationFlux.contDiffOn_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationFlux.contDiffOn_flux

/-- info: 'SteklovLean.BoundaryCombinationFlux.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationFlux.divergence_eq_zero
