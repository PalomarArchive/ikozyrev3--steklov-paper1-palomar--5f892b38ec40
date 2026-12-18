module
public import SteklovLean.Palomar.Paper1.BridgeV2.ExteriorGeometry
public import SteklovLean.Palomar.Paper1.BridgeV2.DataUniqueness
public import SteklovLean.HigherCodimensionCoordinateNormalization
import all Mathlib.Basic.Real.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean HigherCodimensionAdmissibleCoordinates
open ConformalArticleAsymptoticExtraction HigherCodimensionCoordinateNormalization
open HigherCodimensionConformalCoordinateHarmonic
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L n : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ) (S : V2.Exterior G n)
theorem linearCoordinate_eq (a : EuclideanSpace ℝ (Fin n)) :
    linearCoordinate (surfaceC2Immersion S) a = fun p ↦ inner ℝ a (S.position p) := by
  funext p
  exact linearCoordinate_apply _ _ _

abbrev nativeDirections := AdmissibleDirections (surfaceC2Immersion S) order (analyticGeometry G)
abbrev nativeVanishing := VanishingDirections (surfaceC2Immersion S) order (analyticGeometry G)
theorem X_eq_native : V2.X G order S = nativeDirections G order S := by
  unfold V2.X
  have he : {a | V2.Admissible G order (fun p ↦ inner ℝ a (S.position p))} =
      (nativeDirections G order S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext a
    simpa only [nativeDirections,Set.mem_ofPred_eq,SetLike.mem_coe,
      mem_admissibleDirections_iff,linearCoordinate_eq] using
      (admissible_iff_publicHarmonicSpace G order (fun p ↦ inner ℝ a (S.position p)))
  rw [he,Submodule.span_eq]

theorem X_carrier : (V2.X G order S : Set _) =
    {a | V2.Admissible G order (fun p ↦ inner ℝ a (S.position p))} := by
  rw [X_eq_native]
  ext a
  simpa only [nativeDirections,Set.mem_ofPred_eq,SetLike.mem_coe,
    mem_admissibleDirections_iff,linearCoordinate_eq] using
    (admissible_iff_publicHarmonicSpace G order (fun p ↦ inner ℝ a (S.position p))).symm

def ambientVanishing : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (nativeVanishing G order S).map (nativeDirections G order S).subtype

theorem mem_ambientVanishing (a : EuclideanSpace ℝ (Fin n)) :
    a ∈ ambientVanishing G order S ↔ a ∈ V2.X G order S ∧
      ∀ p, inner ℝ a (S.position p) = 0 := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨?_,?_⟩
    · rw [X_eq_native]
      exact b.property
    · have h := (mem_vanishingDirections_iff _ _ _ b).mp hb
      intro p
      simpa only [linearCoordinate_eq,Pi.zero_apply,Submodule.subtype_apply] using congrFun h p
  · rintro ⟨ha,hzero⟩
    rw [X_eq_native] at ha
    refine ⟨⟨a,ha⟩,?_,rfl⟩
    apply (mem_vanishingDirections_iff _ _ _ _).mpr
    funext p
    simpa only [linearCoordinate_eq,Pi.zero_apply] using hzero p

theorem Xzero_eq_native : V2.X₀ G order S = ambientVanishing G order S := by
  unfold V2.X₀
  have he : {a | a ∈ V2.X G order S ∧ ∀ p, inner ℝ a (S.position p) = 0} =
      (ambientVanishing G order S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext a
    exact (mem_ambientVanishing G order S a).symm
  rw [he,Submodule.span_eq]

theorem Xzero_carrier : (V2.X₀ G order S : Set _) =
    {a | a ∈ V2.X G order S ∧ ∀ p, inner ℝ a (S.position p) = 0} := by
  rw [Xzero_eq_native]
  ext a
  exact mem_ambientVanishing G order S a

theorem finrank_Xzero : Module.finrank ℝ (V2.X₀ G order S) =
    Module.finrank ℝ (nativeVanishing G order S) := by
  rw [Xzero_eq_native]
  exact (Submodule.equivMapOfInjective (nativeDirections G order S).subtype
    (nativeDirections G order S).subtype_injective (nativeVanishing G order S)).finrank_eq.symm

theorem coordinateRank_eq : V2.coordinateRank G order S =
    Module.finrank ℝ (nativeDirections G order S) -
      Module.finrank ℝ (nativeVanishing G order S) := by
  unfold V2.coordinateRank
  rw [X_eq_native,finrank_Xzero]

def coordinateDataSpace : Submodule ℝ (V2.Data order) :=
  EuclideanCoordinateDataSpace (surfaceC2Immersion S) order (analyticGeometry G)

theorem coordinateDataSpace_carrier : (coordinateDataSpace G order S : Set _) =
    V2.coordinateData G order S := by
  ext q
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_,?_⟩
    · rw [X_eq_native]
      exact a.property
    · simpa only [coordinate_coe,linearCoordinate_eq] using
        (hasData_iff_publicDataMap G order (coordinate (surfaceC2Immersion S)
        order (analyticGeometry G) a) q).mpr ha
  · rintro ⟨a,ha,hd⟩
    rw [X_eq_native] at ha
    let a' : nativeDirections G order S := ⟨a,ha⟩
    refine ⟨a',?_⟩
    apply (hasData_iff_publicDataMap G order (coordinate (surfaceC2Immersion S)
      order (analyticGeometry G) a') q).mp
    simpa only [coordinate_coe,linearCoordinate_eq] using hd
end Palomar.Paper1.BridgeV2
