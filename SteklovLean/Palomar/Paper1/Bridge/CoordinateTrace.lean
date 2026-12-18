module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateRank
public import SteklovLean.Palomar.Paper1.Bridge.BoundarySpectral
public import SteklovLean.IsometricSteklovSpectralTransport
public import SteklovLean.HigherCodimensionPhysicalCoordinateCriterion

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

open HigherCodimensionAdmissibleCoordinates HigherCodimensionCoordinateTransversality
open ConformalArticleAsymptoticExtraction ConformalVariableOrderAsymptoticData

def ambientAdmissible : Ambient →ₗ[ℝ]
    AdmissibleDirections (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) where
  toFun a := ⟨a, by rw [admissibleDirections_eq_top]; trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateValueMap : Ambient →ₗ[ℝ] libraryHilbert S P :=
  (boundaryValueMap (fun _ : Unit ↦ 1) (punctureGeometry S P)).comp
    ((coordinate (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P)).comp
      (ambientAdmissible S P))

abbrev ambientBasis (i : Fin 3) : Ambient := EuclideanSpace.single i 1

theorem coordinateValueMap_trace (i : Fin 3) :
    Trace (boundaryMeasure S) (fun p ↦ S.position p i)
      (libraryL2Equiv S P (coordinateValueMap S P (ambientBasis i))) := by
  have hh := libraryL2Equiv_toL2 S P
    (ConformalHarmonicSelection.boundaryTrace (fun _ : Unit ↦ 1) (fun _ ↦ P.radius)
      (fun _ ↦ P.chart) (punctureGeometry S P).metric
      (coordinate (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P)
        (ambientAdmissible S P (ambientBasis i))))
  filter_upwards [hh] with p hp
  exact hp.trans (by
    change HigherCodimensionConformalCoordinateHarmonic.linearCoordinate (surfaceC2Immersion S)
      (ambientBasis i) p = S.position p i
    rw [HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_apply]
    change inner ℝ (ambientBasis i) (S.position p) = S.position p i
    simp [ambientBasis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply])

theorem coordinateValueMap_ne_zero (h : Nonplanar S) (i : Fin 3) :
    coordinateValueMap S P (ambientBasis i) ≠ 0 := by
  apply HigherCodimensionCoordinateNonplanarity.boundaryValue_ne_zero_of_not_contained
    (surfaceC2Immersion S) (surfaceExteriorFBMS S) (fun _ : Unit ↦ 1) (punctureGeometry S P)
    (punctureGeometry_metric S P) ((public_nonplanar_iff S).mp h)
    (ambientAdmissible S P (ambientBasis i))
  change ambientBasis i ≠ 0
  intro hz
  have hi := congrArg (fun a : Ambient ↦ a i) hz
  simpa [ambientBasis] using hi

theorem coordinateValueMap_all_iff (T : Submodule ℝ (libraryHilbert S P)) :
    (∀ a : AdmissibleDirections (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P),
      boundaryValueMap (fun _ : Unit ↦ 1) (punctureGeometry S P)
        (coordinate (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) a) ∈ T) ↔
    ∀ i : Fin 3, coordinateValueMap S P (ambientBasis i) ∈ T := by
  constructor
  · intro h i; exact h (ambientAdmissible S P (ambientBasis i))
  · intro h a
    change coordinateValueMap S P a.val ∈ T
    have he : a.val = ∑ i : Fin 3, a.val i • ambientBasis i := by
      ext j
      simp [ambientBasis, Pi.single_apply]
    rw [he, map_sum]
    exact T.sum_mem (fun i _ ↦ by rw [map_smul]; exact T.smul_mem _ (h i))

end Palomar.Paper1.Bridge
