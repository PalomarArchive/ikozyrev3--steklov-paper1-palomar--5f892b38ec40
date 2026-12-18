module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateCompatibility
public import SteklovLean.Palomar.Paper1.Bridge.ParameterEquivalence

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalBoundedAsymptoticSurjectivity ConformalPhysicalInteractionMap ConformalHarmonicSelection ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P))



open HigherCodimensionCoordinateNormalization HigherCodimensionCoordinateSpectral
open ConformalArticleAsymptoticExtraction ConformalVariableOrderAsymptoticData
open ConformalPhysicalLagrangianNormalization ConformalLagrangianDictionary

theorem unique_library_coordinate_parameter (hn : Nonplanar S) :
    ∃! N : LibraryCoeff →ₗ[ℝ] LibraryCoeff, N.IsSymmetric ∧
      EuclideanCoordinateDataSpace (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) ≤
        normalization (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D) N := by
  classical
  let Q := euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D
  let V := EuclideanCoordinateDataSpace (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P)
  have hQ : Q.IsSymmetric := euclideanInteractionMap_symmetric (fun _ : Unit ↦ 1)
    (punctureGeometry S P) D (by simp)
  obtain ⟨hc, hl, hu⟩ := unique_coordinate_normalization_of_full_rank
    (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) (punctureGeometry_metric S P)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData q hq)
    (fun q hq ↦ (surfaceExteriorFBMS S).boundaryPointData_outwardConormal q hq)
    S.component_boundary (by simp) D (by
      simpa only [EuclideanCoefficients, finrank_euclideanSpace] using coordinate_rank_full S P hn)
  obtain ⟨N, ⟨hN, hV⟩, huniq⟩ := (lagrangian_dictionary Q hQ V).mp ⟨hc, hl⟩
  refine ⟨N, ⟨hN, hV.le⟩, ?_⟩
  rintro N' ⟨hN', hV'⟩
  have he := hu (normalization Q N') (normalization_isCompl Q N')
    ((normalization_isLagrangian_iff Q N' hQ).mpr hN') hV'
  exact huniq N' ⟨hN', he.symm⟩

theorem unique_public_coordinate_parameter (hn : Nonplanar S) :
    ∃! M₀ : Coeff →ₗ[ℝ] Coeff, ∃ hM : M₀.IsSymmetric,
      Compatible S (boundaryMeasure S) (boundaryOperator S P D M₀ hM).S := by
  obtain ⟨N, ⟨hN, hV⟩, hu⟩ := unique_library_coordinate_parameter S P D hn
  refine ⟨publicParameter N, ⟨publicParameter_symmetric N hN, ?_⟩, ?_⟩
  · apply (boundary_compatible_iff S P D _ _ hn).mpr
    simpa only [libraryParameter_publicParameter] using hV
  · rintro M₀ ⟨hM, hc⟩
    have he := hu (libraryParameter M₀) ⟨libraryParameter_symmetric M₀ hM,
      (boundary_compatible_iff S P D M₀ hM hn).mp hc⟩
    simpa only [publicParameter_libraryParameter] using congrArg publicParameter he

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.unique_public_coordinate_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.unique_public_coordinate_parameter
