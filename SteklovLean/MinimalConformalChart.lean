module

public import SteklovLean.PlanarLocalInverse
public import SteklovLean.MinimalConjugateMetric

@[expose] public section

/-! # A genuine local C2 conformal coordinate change on the minimal surface

The chart is constructed from an original ambient coordinate and its constructed
conjugate. It has an actual C2 inverse and positive Jacobian on its whole source.
The exact Jacobian-normalized transformation of the original divergence matrix
is the identity. Transport of a weak PDE is a separate subsequent step.
-/

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators Matrix
namespace SteklovLean.MinimalConformalChart
open ImmersionCoordinates ImmersionPullbackMetric ClosableManifold
open MinimalCoordinateChartFlux MinimalCoordinateConjugate MinimalConjugateMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

omit [T2Space M] in
/-- The matrix in the metric identity is the actual derivative of the
forward coordinate change, evaluated on the original basis. -/
theorem fderiv_change_basis (a : Fin 3) {v : E → ℝ} {f : E → ℝ × ℝ}
    (hf : ∀ x, f x = (chartRep I c (F.immersionCoordinate a) x, v x))
    {z : E} (hz : z ∈ chartU I c)
    (hv : HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z) :
    ∀ j : Fin 2, fderiv ℝ f z (b j) =
      (derivativeMatrix F b c a v z 0 j, derivativeMatrix F b c a v z 1 j) := by
  have hu := (CoordinateWeakSecondDerivatives.contDiffAt_coordinate_chartRep F a c hz).differentiableAt
    (by norm_num)
  rw [show f = (fun x ↦ (chartRep I c (F.immersionCoordinate a) x, v x)) from funext hf,
    hu.fderiv_prodMk hv.differentiableAt]
  intro j
  fin_cases j <;> rfl

/-- At every honest interior chart point, the original minimal immersion
constructs a local C2 coordinate change with exact forward readings, a C2 inverse,
positive Jacobian, and the normalized identity coefficient matrix. -/
theorem exists_local_conformal_change (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ x, e x = (chartRep I c (F.immersionCoordinate a) x, v x)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ∀ x ∈ e.source,
        (e x).1 = F.immersionCoordinate a ((extChartAt I c).symm x) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (derivativeMatrix F b c a v x 0 j, derivativeMatrix F b c a v x 1 j)) ∧
        0 < (derivativeMatrix F b c a v x).det ∧
        (derivativeMatrix F b c a v x).det⁻¹ •
          (derivativeMatrix F b c a v x * fluxMatrix F b c ((extChartAt I c).symm x) *
            (derivativeMatrix F b c a v x).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨r, hr, hsub, a, v, hv, hdv, hj⟩ :=
    exists_local_nondegenerate_conjugate F b c hE hminimal hz
  have hu : ContDiffOn ℝ 2 (chartRep I c (F.immersionCoordinate a)) (Metric.ball z r) :=
    fun x hx ↦ (CoordinateWeakSecondDerivatives.contDiffAt_coordinate_chartRep
      F a c (hsub hx)).contDiffWithinAt
  obtain ⟨e, hze, heU, he, hce, hci, hje⟩ := PlanarLocalInverse.exists_local_inverse b
    Metric.isOpen_ball hu hv (Metric.mem_ball_self hr) hj
  refine ⟨a, v, e, hze, heU.trans hsub, he, hce, hci, ?_⟩
  intro x hx
  have hdx := hdv x (heU hx)
  have hjx : 0 < (derivativeMatrix F b c a v x).det := by
    simpa [derivativeMatrix, Matrix.det_fin_two, PlanarLocalInverse.jacobian] using hje x hx
  refine ⟨?_, hdx, fderiv_change_basis F b c a he (hsub (heU hx)) hdx, hjx,
    normalized_transformed_fluxMatrix F b c a (hsub (heU hx)) hdx hjx⟩
  rw [he x]
  exact chartRep_eq_of_mem I c (F.immersionCoordinate a) (hsub (heU hx))

end SteklovLean.MinimalConformalChart

/-- info: 'SteklovLean.MinimalConformalChart.fderiv_change_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalChart.fderiv_change_basis

/-- info: 'SteklovLean.MinimalConformalChart.exists_local_conformal_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalChart.exists_local_conformal_change
