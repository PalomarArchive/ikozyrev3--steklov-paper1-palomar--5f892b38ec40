module

public import SteklovLean.ConformalNormalizationNonuniqueness
public import SteklovLean.HigherCodimensionCoordinateNormalization

@[expose] public section

/-!
# Non-uniqueness of coordinate normalization with excess end modes

The physical coordinate data have rank at most the ambient dimension.  When
the coefficient half-space has larger dimension, the exact affine family
therefore contains two distinct compatible Lagrangian complements.  For an
exterior surface in `ℝ³` with order one at every end, this applies as soon as
there are at least two ends because the half-dimension is `3 * L`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionMultiEndNormalization

open ConformalArticleAsymptoticExtraction
open ConformalHarmonicSelection
open ConformalKreinClassification
open ConformalLagrangianDictionary
open ConformalNormalizationNonuniqueness
open ConformalPhysicalInteractionMap
open ConformalPhysicalLagrangianNormalization
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateNormalization
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- If the number of retained end modes exceeds the ambient dimension, the
literal coordinate-compatible normalization is genuinely non-unique. -/
theorem coordinate_normalization_not_unique_of_ambient_lt_modeCount
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l)
    [DecidableEq (ModeIndex J order)]
    (hlarge : n < Fintype.card (ModeIndex J order)) :
    ∃ (D : CorrectedModes order G)
      (L₁ L₂ : Submodule ℝ
        (EuclideanCoefficients J order × EuclideanCoefficients J order)),
      IsCompl (euclideanInteractionMap order G D).graph L₁ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₁ ∧
      EuclideanCoordinateDataSpace F order G ≤ L₁ ∧
      IsCompl (euclideanInteractionMap order G D).graph L₂ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₂ ∧
      EuclideanCoordinateDataSpace F order G ≤ L₂ ∧ L₁ ≠ L₂ := by
  classical
  obtain ⟨D, hbij, _hdimK, _hrawGraph⟩ :=
    exists_interactionMap_with_kernel_graph order p R G hcomponent
  have hgraph := euclideanKernelDataSpace_eq_graph order G D hbij
  have hV := euclideanCoordinateDataSpace_isotropic
    F order G hmetric hfree hout horder
  have hdisj := euclideanCoordinateDataSpace_disjoint_kernelDataSpace
    F order G hmetric hfree hout hcomponent horder
  have htrans : Disjoint (euclideanInteractionMap order G D).graph
      (EuclideanCoordinateDataSpace F order G) := by
    rw [← hgraph]
    exact hdisj
  have hQ := euclideanInteractionMap_symmetric order G D horder
  have hVlt : Module.finrank ℝ (EuclideanCoordinateDataSpace F order G) <
      Fintype.card (ModeIndex J order) := by
    calc
      Module.finrank ℝ (EuclideanCoordinateDataSpace F order G) =
          Module.finrank ℝ (CoordinateFunctionSpace F order G) := by
        rw [finrank_euclideanCoordinateDataSpace
          F order G hmetric hfree hout hcomponent horder,
          finrank_coordinateFunctionSpace]
      _ ≤ n := finrank_coordinateFunctionSpace_le_ambient F order G
      _ < Fintype.card (ModeIndex J order) := hlarge
  obtain ⟨L₁, L₂, hL₁c, hL₁l, hL₁v,
      hL₂c, hL₂l, hL₂v, hne⟩ :=
    normalization_not_unique_of_finrank_lt
      (euclideanInteractionMap order G D) hQ
      (EuclideanCoordinateDataSpace F order G) hV htrans hVlt
  exact ⟨D, L₁, L₂, hL₁c, hL₁l, hL₁v,
    hL₂c, hL₂l, hL₂v, hne⟩

/-- In ambient dimension three, order one at at least two ends retains
`3 * L > 3` modes, so coordinate-compatible normalization is non-unique. -/
theorem orderOne_coordinate_normalization_not_unique_of_two_le_card
    [DecidableEq J]
    (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hends : 2 ≤ Fintype.card J) :
    ∃ (D : CorrectedModes (fun _ : J ↦ 1) G)
      (L₁ L₂ : Submodule ℝ
        (EuclideanCoefficients J (fun _ ↦ 1) ×
          EuclideanCoefficients J (fun _ ↦ 1))),
      IsCompl (euclideanInteractionMap (fun _ ↦ 1) G D).graph L₁ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₁ ∧
      EuclideanCoordinateDataSpace F (fun _ ↦ 1) G ≤ L₁ ∧
      IsCompl (euclideanInteractionMap (fun _ ↦ 1) G D).graph L₂ ∧
      IsLagrangian ConformalLagrangianDictionary.omega L₂ ∧
      EuclideanCoordinateDataSpace F (fun _ ↦ 1) G ≤ L₂ ∧ L₁ ≠ L₂ := by
  apply coordinate_normalization_not_unique_of_ambient_lt_modeCount
    F (fun _ ↦ 1) p R G hmetric hfree hout hcomponent (by simp)
  rw [show Fintype.card (ModeIndex J (fun _ ↦ 1)) =
      3 * Fintype.card J by simp [ModeIndex, mul_comm]]
  omega

end SteklovLean.HigherCodimensionMultiEndNormalization

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionMultiEndNormalization.coordinate_normalization_not_unique_of_ambient_lt_modeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMultiEndNormalization.coordinate_normalization_not_unique_of_ambient_lt_modeCount

/-- info: 'SteklovLean.HigherCodimensionMultiEndNormalization.orderOne_coordinate_normalization_not_unique_of_two_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionMultiEndNormalization.orderOne_coordinate_normalization_not_unique_of_two_le_card
