module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateTrace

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
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) (M₀ : Coeff →ₗ[ℝ] Coeff)

  (hM : M₀.IsSymmetric)


open HigherCodimensionCoordinateNormalization HigherCodimensionCoordinateTransversality
open HigherCodimensionAdmissibleCoordinates ConformalArticleAsymptoticExtraction
open ConformalPhysicalLagrangianNormalization

theorem boundary_compatible_iff (hn : Nonplanar S) :
    Compatible S (boundaryMeasure S) (boundaryOperator S P D M₀ hM).S ↔
      EuclideanCoordinateDataSpace (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) ≤
        ConformalLagrangianDictionary.normalization
          (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D) (libraryParameter M₀) := by
  rw [← HigherCodimensionPhysicalCoordinateCriterion.coordinates_eigen_neg_one_iff_compatible
    (surfaceC2Immersion S) (surfaceExteriorFBMS S) (fun _ : Unit ↦ 1) (punctureGeometry S P)
    (punctureGeometry_metric S P) (by simp) D (libraryParameter M₀) (libraryParameter_symmetric M₀ hM)]
  rw [coordinateValueMap_all_iff]
  constructor
  · intro h i
    obtain ⟨f, hf, _, hfe⟩ := h i
    have he : libraryL2Equiv S P (coordinateValueMap S P (ambientBasis i)) = f := by
      apply MeasureTheory.Lp.ext
      filter_upwards [coordinateValueMap_trace S P i, hf] with p hp hpf
      exact hp.trans hpf.symm
    have hm : libraryL2Equiv S P (coordinateValueMap S P (ambientBasis i)) ∈
        (boundaryOperator S P D M₀ hM).eigenspace (-1) := by
      rw [he]
      exact hfe
    exact (IsometricSteklovSpectralTransport.eigenspace_mem_iff (libraryL2Equiv S P)
      (libraryOperator S P D M₀ hM) (boundaryOperator S P D M₀ hM)
      (conjugatePartial_graph _ _) (-1) _).mp hm
  · intro h i
    refine ⟨libraryL2Equiv S P (coordinateValueMap S P (ambientBasis i)),
      coordinateValueMap_trace S P i, ?_, ?_⟩
    · intro hz
      exact coordinateValueMap_ne_zero S P hn i
        ((libraryL2Equiv S P).injective (hz.trans (map_zero _).symm))
    · exact (IsometricSteklovSpectralTransport.eigenspace_mem_iff (libraryL2Equiv S P)
        (libraryOperator S P D M₀ hM) (boundaryOperator S P D M₀ hM)
        (conjugatePartial_graph _ _) (-1) _).mpr (h i)

end Palomar.Paper1.Bridge
