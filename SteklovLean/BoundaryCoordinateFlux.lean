module

public import SteklovLean.MinimalCoordinateChartFlux
public import SteklovLean.ContGrad

@[expose] public section

/-! # Intrinsic coordinate flux through the boundary chart
The differential is evaluated on the actual tangent frame, including boundary
points. Its regularity follows from the original C2 immersion.
-/
noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryCoordinateFlux
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal ImmersionChartFlux
open ImmersionFluxDerivatives
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The flux uses the intrinsic differential even at the model boundary. -/
def flux (a : Fin 3) (i : Fin 2) (p : M) : ℝ :=
  ∑ j, fluxCoeff F b c i j p * coordinateDifferential F a p (axis b c j p)

/-- The actual first coordinate jet is C1 on the entire chart source. -/
theorem contMDiffAt_coordinateJet (a : Fin 3) (j : Fin 2) {p : M}
    (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun q ↦ coordinateDifferential F a q (axis b c j q)) p := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  exact ContGrad.contMDiffAt_mvfderiv_frame I (n := 1)
    (F.immersionCoordinate_contMDiff_two a)
    (trivializationAt E (TangentSpace I) c) b hp j

/-- C1 flux regularity includes the geometric boundary. -/
theorem contMDiffAt_flux (a : Fin 3) (i : Fin 2) {p : M}
    (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (flux F b c a i) p := by
  apply ContMDiffAt.sum
  intro j _
  exact (contMDiffAt_fluxCoeff F b c p hp i j).mul
    (contMDiffAt_coordinateJet F b c a j hp)

/-- The same flux has one-sided C1 regularity on the full extended chart target. -/
theorem contDiffOn_target (a : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ 1 ((flux F b c a i) ∘ (extChartAt I c).symm)
      (extChartAt I c).target := by
  intro z hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  exact ((contMDiffAt_flux F b c a i hp).comp_contMDiffWithinAt z
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c z hz)).contDiffWithinAt

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

omit [T2Space M] in
/-- On the interior this is exactly the previously proved minimal coordinate flux. -/
theorem eq_coordinateFlux (a : Fin 3) (i : Fin 2) {z : E}
    (hz : z ∈ ClosableManifold.chartU I c) :
    flux F b c a i ((extChartAt I c).symm z) =
      MinimalCoordinateChartFlux.coordinateFlux F b c a i z := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  unfold flux MinimalCoordinateChartFlux.coordinateFlux
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change ChartDirectionalDerivative.D I b c j (F.immersionCoordinate a)
    ((extChartAt I c).symm z) = _
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
    ((F.immersionCoordinate_contMDiff_two a).mdifferentiableAt (by norm_num)),
    (extChartAt I c).right_inv hz.1,
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2),
    ClosableManifold.fderiv_chartRep I c _ hz]

/-- Minimality supplies the divergence equation for this same boundary-defined flux. -/
theorem divergence_eq_zero (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (a : Fin 3) {z : E} (hz : z ∈ ClosableManifold.chartU I c) :
    (∑ i, fderiv ℝ ((flux F b c a i) ∘ (extChartAt I c).symm) z (b i)) = 0 := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have heq (i : Fin 2) : ((flux F b c a i) ∘ (extChartAt I c).symm) =ᶠ[𝓝 z]
      MinimalCoordinateChartFlux.coordinateFlux F b c a i := by
    filter_upwards [(ClosableManifold.isOpen_chartU I c).mem_nhds hz] with w hw
    exact eq_coordinateFlux F b c a i hw
  simp_rw [(heq _).fderiv_eq]
  exact MinimalCoordinateChartFlux.divergence_eq_zero F b c hE hminimal a hz

end SteklovLean.BoundaryCoordinateFlux

/-- info: 'SteklovLean.BoundaryCoordinateFlux.contMDiffAt_coordinateJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateFlux.contMDiffAt_coordinateJet

/-- info: 'SteklovLean.BoundaryCoordinateFlux.contMDiffAt_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateFlux.contMDiffAt_flux

/-- info: 'SteklovLean.BoundaryCoordinateFlux.contDiffOn_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateFlux.contDiffOn_target

/-- info: 'SteklovLean.BoundaryCoordinateFlux.eq_coordinateFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateFlux.eq_coordinateFlux

/-- info: 'SteklovLean.BoundaryCoordinateFlux.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateFlux.divergence_eq_zero
