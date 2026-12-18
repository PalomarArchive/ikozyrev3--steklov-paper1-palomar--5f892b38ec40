module

public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.BoundaryInverseParameter

@[expose] public section

/-!
# Returning the original circle traces to physical boundary L²

On a compact physical chart piece inside the prescribed fundamental window,
the actual inverse angle gives a bounded map from circle L² to the physical
piece L². A periodized original line reading returns exactly that line field
in physical coordinates. Both the measure bound and inverse reading are proved.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryCircleToPiece

open BoundaryInteriorAtlas FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianBoundaryLengthMeasure RiemannianPhysicalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2 BoundaryRealL2 BoundaryLinePeriodization
open BoundaryInverseParameter
open FullChartPhysicalBoundaryMeasure (isCompact_coordinate_image)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (z : E) (c : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {S : Set M} (hS : IsCompact S)
  (hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
  (hSb : S ⊆ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)
  {scale : ℝ} (hs : 0 < scale)
  (hwindow : boundaryCoordinate e z c '' S ⊆ Ioc (-scale * Real.pi) (scale * Real.pi))

include hz hS hSc hSb hs hwindow in
/-- Original periodized line readings return to physical pieces by a bounded
linear operator at the prescribed scale, for arbitrary a.e. representatives. -/
theorem exists_circleToPiece :
    ∃ (T : CircleL2 →L[ℝ] Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict S)) (B : ℝ),
      0 ≤ B ∧ (∀ v, ‖T v‖ ≤ B * ‖v‖) ∧
      ∀ (v : CircleL2) (q : ℝ → ℝ), (v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        q ∘ parameter scale → (T v : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict S]
          q ∘ boundaryCoordinate e z c := by
  let ν := lengthMeasure e z c g (boundaryCoordinate e z c '' S)
  have hT := isCompact_coordinate_image e z c hS hSc
  have hD : boundaryCoordinate e z c '' S ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hSc hp) (hSb hp)
  obtain ⟨a, b, _, _, _, hhi⟩ := exists_lengthMeasure_comparison e z c g hz hT hD
  have hangle := angleParameter_measurable scale
  have hdom : ν.map (angleParameter scale) ≤
      (ENNReal.ofReal b * ENNReal.ofReal (2 * Real.pi * scale)) • CircleMeasure := by
    calc
      _ ≤ Measure.map (angleParameter scale)
          (ENNReal.ofReal b • volume.restrict (boundaryCoordinate e z c '' S)) :=
        Measure.map_mono hhi hangle
      _ = ENNReal.ofReal b • Measure.map (angleParameter scale)
          (volume.restrict (boundaryCoordinate e z c '' S)) := Measure.map_smul _ hangle.aemeasurable
      _ ≤ ENNReal.ofReal b • (ENNReal.ofReal (2 * Real.pi * scale) • CircleMeasure) := by
        gcongr
        exact map_angleParameter_le hs (hwindow.trans Ioc_subset_Icc_self)
      _ = _ := smul_smul _ _ _
  have hfinite : ENNReal.ofReal b * ENNReal.ofReal (2 * Real.pi * scale) ≠ (⊤ : ℝ≥0∞) := by finiteness
  let V : CircleL2 →L[ℝ] Lp ℝ 2 (ν.map (angleParameter scale)) :=
    Lp.LpToLpOfMeasureLeSMul hfinite hdom
  let R := (AEL2Pullback.pullback (μ := ν) hangle.aemeasurable rfl).toContinuousLinearMap.comp V
  let J := pieceEquiv e C g hboundary z c hz hS hSc hSb
  let T := J.toContinuousLinearEquiv.toContinuousLinearMap.comp R
  refine ⟨T, ‖T‖, norm_nonneg _, T.le_opNorm, ?_⟩
  intro v q hv
  have hv' : (V v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[ν.map (angleParameter scale)] q ∘ parameter scale :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul hfinite hdom v).trans
      ((Measure.absolutelyContinuous_of_le_smul hdom).ae_eq hv)
  have hr : (R v : ℝ → ℝ) =ᵐ[ν] (q ∘ parameter scale) ∘ angleParameter scale :=
    AEL2Pullback.pullback_rep hangle.aemeasurable rfl (V v) hv'
  apply pieceEquiv_rep e C g hboundary z c hz hS hSc hSb (R v)
  have hmem : ∀ᵐ t ∂ν, t ∈ boundaryCoordinate e z c '' S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hT.measurableSet)
  filter_upwards [hr, hmem] with t ht hmem
  simpa only [comp_apply, parameter_angleParameter hs (hwindow hmem)] using ht

end SteklovLean.RiemannianBoundaryCircleToPiece

section AxiomCheck

/-- info: 'SteklovLean.RiemannianBoundaryCircleToPiece.exists_circleToPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryCircleToPiece.exists_circleToPiece

end AxiomCheck
