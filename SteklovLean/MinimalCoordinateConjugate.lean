module

public import SteklovLean.MinimalCoordinateChartFlux
public import SteklovLean.PlanarFluxPrimitive

@[expose] public section

/-! # Constructed conjugates of original minimal ambient coordinates

On every convex open subset of an interior chart, each original ambient
coordinate has a C2 conjugate whose differential is its rotated metric flux.
The chart and its metric are unchanged. These are geometric auxiliary
functions; no regularity of an arbitrary weak harmonic function is asserted.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.MinimalCoordinateConjugate
open ImmersionCoordinates ImmersionPullbackMetric ImmersionInducedMetric
open MinimalCoordinateChartFlux ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- Immersion injectivity supplies a nonconstant ambient coordinate in the
first chart direction at each interior chart point. -/
theorem exists_coordinate_derivative_ne_zero {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) ≠ 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let p := (extChartAt I c).symm z
  have hp : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  by_contra h
  push Not at h
  have hzero : ambientDifferential F p (ImmersionChartConormal.axis b c 0 p) = 0 := by
    ext a
    have ha := h a
    rw [CoordinateWeakD1.fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame
      I F a c hz, chartFrame_eq_symmL I hp, coordinateDifferential_eq] at ha
    exact ha
  have he := ImmersionDifferentialInjective.ambientDifferential_injective F p
    (hzero.trans (map_zero (ambientDifferential F p)).symm)
  exact ImmersionChartConormal.axis_ne_zero b c p hp 0 he

/-- The conjugate is constructed from the actual C2 minimal immersion on any
convex open interior chart domain. The derivative is the original metric flux. -/
theorem exists_conjugate_on_convex (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {U : Set E} (hU : IsOpen U) (hconvex : Convex ℝ U) (hsub : U ⊆ chartU I c)
    (a : Fin 3) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v U ∧
      ∀ z ∈ U, HasFDerivAt v
        (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z := by
  exact PlanarFluxPrimitive.exists_contDiffOn_primitive b hU hconvex
    (fun i ↦ (contDiffOn_coordinateFlux F b c a i).mono hsub)
    (fun z hz ↦ divergence_eq_zero F b c hE hminimal a (hsub hz))

/-- One ball is chosen before the coordinate index; all three original
coordinate restrictions acquire genuine C2 conjugates on that ball. -/
theorem exists_local_conjugates (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ chartU I c ∧
      ∀ a : Fin 3, ∃ v : E → ℝ, ContDiffOn ℝ 2 v (Metric.ball z r) ∧
        ∀ w ∈ Metric.ball z r, HasFDerivAt v
          (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_chartU I c) z hz
  exact ⟨r, hr, hsub, fun a ↦ exists_conjugate_on_convex F b c hE hminimal
    Metric.isOpen_ball (convex_ball z r) hsub a⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
private theorem flux_energy_pos (a : Fin 3) {z : E} (hz : z ∈ chartU I c)
    (hne : fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) ≠ 0) :
    0 < fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) *
        coordinateFlux F b c a 0 z +
      fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1) *
        coordinateFlux F b c a 1 z := by
  let p := (extChartAt I c).symm z
  have hp : p ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  let x := fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0)
  let y := fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1)
  let g00 := ImmersionChartConormal.metricCoeff F b c 0 0 p
  let g01 := ImmersionChartConormal.metricCoeff F b c 0 1 p
  let g11 := ImmersionChartConormal.metricCoeff F b c 1 1 p
  let Q := g11 * x ^ 2 - 2 * g01 * x * y + g00 * y ^ 2
  have ha := ImmersionChartFlux.area_pos F b c p hp
  have hg := ImmersionChartConormal.metricCoeff_diag_pos F b c p hp 0
  have hdet := ImmersionChartFlux.det_gram_pos F b c p hp
  have hsq : 0 < (ImmersionChartFlux.gram F b c p).det * x ^ 2 :=
    mul_pos hdet (sq_pos_of_ne_zero hne)
  have hcomplete : g00 * Q = (ImmersionChartFlux.gram F b c p).det * x ^ 2 +
      (g00 * y - g01 * x) ^ 2 := by
    rw [ImmersionChartFlux.det_gram]
    dsimp [g00, g01, g11, Q]
    ring
  have hQ : 0 < Q := by
    change 0 < g00 at hg
    nlinarith only [hcomplete, hsq, sq_nonneg (g00 * y - g01 * x), hg]
  have he : ImmersionChartFlux.area F b c p *
      (x * coordinateFlux F b c a 0 z + y * coordinateFlux F b c a 1 z) = Q := by
    unfold coordinateFlux
    simp only [Fin.sum_univ_two]
    change ImmersionChartFlux.area F b c p *
      (x * (ImmersionFluxDerivatives.fluxCoeff F b c 0 0 p * x +
        ImmersionFluxDerivatives.fluxCoeff F b c 0 1 p * y) +
      y * (ImmersionFluxDerivatives.fluxCoeff F b c 1 0 p * x +
        ImmersionFluxDerivatives.fluxCoeff F b c 1 1 p * y)) = Q
    simp_rw [ImmersionFluxDerivatives.fluxCoeff_eq_adjugate_div F b c p hp]
    simp only [Matrix.adjugate_fin_two, ImmersionChartFlux.gram,
      ImmersionChartConormal.metricCoeff_symm F b c p 1 0]
    dsimp [Q, g00, g01, g11, x, y]
    field_simp [ha.ne']
    ring
  change 0 < x * coordinateFlux F b c a 0 z + y * coordinateFlux F b c a 1 z
  exact (mul_pos_iff_of_pos_left ha).mp (he.symm ▸ hQ)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- The coordinate and its constructed conjugate have positive Jacobian
where the first coordinate direction has nonzero derivative. -/
theorem conjugate_jacobian_pos (a : Fin 3) {z : E} (hz : z ∈ chartU I c)
    (hne : fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) ≠ 0)
    {v : E → ℝ} (hv : HasFDerivAt v
      (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z) :
    0 < fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) * fderiv ℝ v z (b 1) -
      fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1) * fderiv ℝ v z (b 0) := by
  rw [hv.fderiv]
  simpa [PlanarFluxPrimitive.rotatedForm_apply] using flux_energy_pos F b c a hz hne

/-- Every honest interior chart point admits a chosen original coordinate
and a constructed C2 conjugate with strictly positive Jacobian at that point.
No local inverse or weak-PDE transport is included in this endpoint. -/
theorem exists_local_nondegenerate_conjugate (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ chartU I c ∧
      ∃ a : Fin 3, ∃ v : E → ℝ, ContDiffOn ℝ 2 v (Metric.ball z r) ∧
        (∀ w ∈ Metric.ball z r, HasFDerivAt v
          (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w) ∧
        0 < fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 0) * fderiv ℝ v z (b 1) -
          fderiv ℝ (chartRep I c (F.immersionCoordinate a)) z (b 1) * fderiv ℝ v z (b 0) := by
  obtain ⟨r, hr, hsub, hall⟩ := exists_local_conjugates F b c hE hminimal hz
  obtain ⟨a, ha⟩ := exists_coordinate_derivative_ne_zero F b c hz
  obtain ⟨v, hv, hdv⟩ := hall a
  exact ⟨r, hr, hsub, a, v, hv, hdv,
    conjugate_jacobian_pos F b c a hz ha (hdv z (Metric.mem_ball_self hr))⟩

end SteklovLean.MinimalCoordinateConjugate

/-- info: 'SteklovLean.MinimalCoordinateConjugate.exists_coordinate_derivative_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateConjugate.exists_coordinate_derivative_ne_zero

/-- info: 'SteklovLean.MinimalCoordinateConjugate.exists_conjugate_on_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateConjugate.exists_conjugate_on_convex

/-- info: 'SteklovLean.MinimalCoordinateConjugate.exists_local_conjugates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateConjugate.exists_local_conjugates

/-- info: 'SteklovLean.MinimalCoordinateConjugate.conjugate_jacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateConjugate.conjugate_jacobian_pos

/-- info: 'SteklovLean.MinimalCoordinateConjugate.exists_local_nondegenerate_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalCoordinateConjugate.exists_local_nondegenerate_conjugate
