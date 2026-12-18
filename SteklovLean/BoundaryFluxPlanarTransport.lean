module

public import SteklovLean.LocalFluxDivergence
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.BasisPairJacobian

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryFluxPlanarTransport
open PlanarFluxReflection PlanarFluxOneSided ImmersionCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (L : Plane ≃L[ℝ] E) (c : M)

/-- The chart basis is the image of the standard planar axes. -/
def basis : Basis (Fin 2) ℝ E := (Basis.finTwoProd ℝ).map L.toLinearEquiv

/-- The actual geometric flux read in linear planar coordinates. -/
def flux (a : Fin 3) (z : Plane) : Plane :=
  (BoundaryCoordinateFlux.flux F (basis L) c a 0 ((extChartAt I c).symm (L z)),
   BoundaryCoordinateFlux.flux F (basis L) c a 1 ((extChartAt I c).symm (L z)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Linear transport retains the full one-sided chart regularity. -/
theorem contDiffOn_flux (a : Fin 3) :
    ContDiffOn ℝ 1 (flux F L c a) (L ⁻¹' (extChartAt I c).target) := by
  exact ((BoundaryCoordinateFlux.contDiffOn_target F (basis L) c a 0).comp
    L.contDiff.contDiffOn (fun _ hz ↦ hz)).prodMk
    ((BoundaryCoordinateFlux.contDiffOn_target F (basis L) c a 1).comp
      L.contDiff.contDiffOn (fun _ hz ↦ hz))

/-- The chain rule transports the original minimality equation with its exact basis. -/
theorem divergence_eq_zero (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (a : Fin 3) {z : Plane} (hz : L z ∈ ClosableManifold.chartU I c) :
    divergence (fderiv ℝ (flux F L c a) z) = 0 := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let A : Fin 2 → E → ℝ := fun i ↦
    (BoundaryCoordinateFlux.flux F (basis L) c a i) ∘ (extChartAt I c).symm
  have hA (i : Fin 2) : DifferentiableAt ℝ (A i) (L z) := by
    exact (((BoundaryCoordinateFlux.contDiffOn_target F (basis L) c a i).mono
      (ClosableManifold.chartU_subset_target I c)).contDiffAt
        ((ClosableManifold.isOpen_chartU I c).mem_nhds hz)).differentiableAt (by norm_num)
  have h0 := (hA 0).hasFDerivAt.comp z L.hasFDerivAt
  have h1 := (hA 1).hasFDerivAt.comp z L.hasFDerivAt
  have hpair := h0.prodMk h1
  have he : fderiv ℝ (flux F L c a) z =
      ((fderiv ℝ (A 0) (L z)).comp L.toContinuousLinearMap).prod
        ((fderiv ℝ (A 1) (L z)).comp L.toContinuousLinearMap) := hpair.fderiv
  rw [he]
  have hd := BoundaryCoordinateFlux.divergence_eq_zero F (basis L) c hE hminimal a hz
  simpa [divergence, Fin.sum_univ_two, basis, A] using hd

/-- Minimality and the genuine chart produce a C2 conjugate potential near a
boundary point, after a specified linear identification of the model half-space. -/
theorem exists_boundary_primitive
    (hI : L ⁻¹' range I = positive)
    (hp : (L.symm (extChartAt I c c)).1 = 0)
    (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE) (a : Fin 3) :
    ∃ r > 0, ∃ v : Plane → ℝ,
      ContDiffOn ℝ 2 v (Metric.ball (L.symm (extChartAt I c c)) r) ∧
      ∀ z ∈ positive ∩ Metric.ball (L.symm (extChartAt I c c)) r,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm (Basis.finTwoProd ℝ)
          (fun i y ↦ if i = 0 then (flux F L c a y).1 else (flux F L c a y).2) z) z := by
  let p := L.symm (extChartAt I c c)
  have hm : MapsTo L positive (range I) := by
    intro y hy
    change y ∈ L ⁻¹' range I
    rwa [hI]
  have ht : L ⁻¹' (extChartAt I c).target ∈ 𝓝[positive] p := by
    have h := (L.continuous.continuousWithinAt (x := p) (s := positive)).tendsto_nhdsWithin hm
    apply h
    simpa only [p, L.apply_symm_apply] using extChartAt_target_mem_nhdsWithin (I := I) c
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  have hv : ContDiffOn ℝ 1 (flux F L c a) (positive ∩ Metric.ball p R) :=
    (contDiffOn_flux F L c a).mono (fun z hz ↦ hsub ⟨hz.2, hz.1⟩)
  have hd : ∀ z ∈ Metric.ball p R, 0 < z.1 →
      divergence (fderiv ℝ (flux F L c a) z) = 0 := by
    intro z hz hz0
    apply divergence_eq_zero F L c hE hminimal a
    refine ⟨hsub ⟨hz, hz0.le⟩, ?_⟩
    have hopen : IsOpen (L '' {y : Plane | 0 < y.1}) :=
      L.toHomeomorph.isOpenMap _ (isOpen_lt continuous_const continuous_fst)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (hopen.mem_nhds ⟨z, hz0, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact hm (show 0 ≤ y.1 from hy.le)
  obtain ⟨v, hv, hdv⟩ := LocalFluxDivergence.exists_primitive hp hR hv hd
  exact ⟨R / 12, by positivity, v, hv, hdv⟩

end SteklovLean.BoundaryFluxPlanarTransport

/-- info: 'SteklovLean.BoundaryFluxPlanarTransport.contDiffOn_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxPlanarTransport.contDiffOn_flux

/-- info: 'SteklovLean.BoundaryFluxPlanarTransport.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxPlanarTransport.divergence_eq_zero

/-- info: 'SteklovLean.BoundaryFluxPlanarTransport.exists_boundary_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxPlanarTransport.exists_boundary_primitive
