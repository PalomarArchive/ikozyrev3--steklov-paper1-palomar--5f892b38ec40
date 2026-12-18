module

public import SteklovLean.ConformalBoundaryMeasure
public import SteklovLean.RiemannianBoundaryL2Infinite

@[expose] public section

/-! # Infinite dimension for the original canonical boundary length -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold
namespace SteklovLean.ConformalBoundaryL2Infinite
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- One actual nonempty boundary chart yields infinitely many physical L² directions. -/
theorem not_finiteDimensional
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) (hne : (I.boundary M).Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (ConformalBoundaryMeasure.measureOf I e hI g hb)) := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  exact RiemannianBoundaryL2Infinite.not_finiteDimensional e g C hb hne

end SteklovLean.ConformalBoundaryL2Infinite

/-- info: 'SteklovLean.ConformalBoundaryL2Infinite.not_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryL2Infinite.not_finiteDimensional
