module

public import SteklovLean.BoundaryConvexCoefficientRegion
public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.HalfSpaceTangentialTranslation

@[expose] public section

noncomputable section
open Set Manifold Module
open scoped Topology Manifold ContDiff
namespace SteklovLean.HalfSpaceTangentCoefficientBound
open FullChartAffineWeakJet ImmersionCoordinates ImmersionFluxDerivatives
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every signed displacement in the actual tangent basis direction preserves the model range. -/
theorem range_shift {x : E} (hx : x ∈ range I) (a : ℝ) :
    x + a • halfSpaceBasis e 1 ∈ range I := by
  rw [ModelWithCorners.transContinuousLinearEquiv_range] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y + a • EuclideanSpace.single 1 1, ?_, ?_⟩
  · rw [range_modelWithCornersEuclideanHalfSpace] at hy ⊢
    simpa using hy
  · have hb : e (EuclideanSpace.single 1 1) = halfSpaceBasis e 1 := by
      rw [← halfSpaceBasis_image e 1, ContinuousLinearEquiv.apply_symm_apply]
    simp only [map_add, map_smul, hb]

/-- The literal half-plane shift uncentres to the actual model tangent basis displacement. -/
theorem uncenter_shift (z : E) (x : HalfSpaceW22Extension.CoordinatePlane) (a : ℝ) :
    (AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)).symm
        (HalfSpaceTangentialTranslation.tangentShift a x) =
      (AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)).symm x +
        a • halfSpaceBasis e 1 := by
  apply (coordinateFrame e).injective
  simp only [AffineHaarWeakTransport.affine_symm_apply, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]
  ext i
  fin_cases i <;> simp [HalfSpaceTangentialTranslation.tangentShift,
    HalfSpaceW22SeamClosure.boundaryPoint, HalfSpaceW22SeamClosure.coordinateAxis] <;> ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- Original tangential coefficient quotients on a constructed chart region.
No shifted-point range assumption remains; constants precede step and base point. -/
theorem coefficient_bound (F : C2Immersion (M := M) I) (c : M)
    {z : E} (hz : z ∈ (extChartAt I c).target) (i j : Fin 2) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      Metric.closedBall z r ∩ range I ⊆ (extChartAt I c).target ∧
      ∀ x ∈ Metric.closedBall z (r/2) ∩ range I, ∀ a : ℝ,
        a ≠ 0 → ‖a • halfSpaceBasis e 1‖ ≤ r/2 →
        ‖(fluxCoeff F (halfSpaceBasis e) c i j
            ((extChartAt I c).symm (x + a • halfSpaceBasis e 1)) -
          fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm x)) / a‖ ≤ C := by
  obtain ⟨r, C, hr, hC, hregion, hb⟩ :=
    BoundaryConvexCoefficientRegion.coefficient_bound c F (halfSpaceBasis e) hz i j
  refine ⟨r, max (C * ‖halfSpaceBasis e 1‖) 1, hr,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), hregion, ?_⟩
  intro x hx a ha hsmall
  exact (hb x hx (halfSpaceBasis e 1) a ha hsmall (range_shift e hx.2 a)).trans
    (le_max_left _ _)

end SteklovLean.HalfSpaceTangentCoefficientBound

/-- info: 'SteklovLean.HalfSpaceTangentCoefficientBound.range_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentCoefficientBound.range_shift

/-- info: 'SteklovLean.HalfSpaceTangentCoefficientBound.coefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentCoefficientBound.coefficient_bound

/-- info: 'SteklovLean.HalfSpaceTangentCoefficientBound.uncenter_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentCoefficientBound.uncenter_shift
