module

public import SteklovLean.Palomar.Paper1.Bridge.CoordinateAdmissibility
public import SteklovLean.Palomar.Paper1.Bridge.AsymptoticData
public import SteklovLean.HigherCodimensionCoordinateNonplanarity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean RegularEndSmoothConformalEnd RegularEndConformalEmbedding
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

open HigherCodimensionAdmissibleCoordinates HigherCodimensionCoordinateNonplanarity
open ConformalPhysicalInteractionMap ConformalArticleAsymptoticExtraction ConformalVariableOrderAsymptoticData

theorem public_nonplanar_iff : Nonplanar S ↔ ¬ ContainedInOriginHyperplane (surfaceC2Immersion S) := by
  simp only [Nonplanar, ContainedInOriginHyperplane]
  constructor
  · intro h ⟨a, ha, hall⟩
    exact h ⟨a, ha, fun p ↦ hall ⟨p, rfl⟩⟩
  · intro h ⟨a, ha, hall⟩
    exact h ⟨a, ha, by rintro z ⟨p, rfl⟩; exact hall p⟩

theorem admissibleDirections_eq_top :
    AdmissibleDirections (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P) = ⊤ := by
  apply top_unique
  intro a _
  rw [mem_admissibleDirections_iff]
  change HigherCodimensionConformalCoordinateHarmonic.linearCoordinate (surfaceC2Immersion S) a ∈ publicHarmonicSpace S P
  have he : HigherCodimensionConformalCoordinateHarmonic.linearCoordinate (surfaceC2Immersion S) a =
      ∑ i : Fin 3, a i • (fun p ↦ S.position p i) := by
    funext p
    rw [HigherCodimensionConformalCoordinateHarmonic.linearCoordinate_apply]
    change inner ℝ a (S.position p) = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    ((admissible_iff_publicHarmonicSpace S P _).mp (coordinate_admissible_any_puncture S P i))

theorem coordinate_rank_full (h : Nonplanar S) :
    Module.finrank ℝ (AdmissibleDirections (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P)) -
      Module.finrank ℝ (VanishingDirections (surfaceC2Immersion S) (fun _ : Unit ↦ 1) (punctureGeometry S P)) =
        Module.finrank ℝ (EuclideanCoefficients Unit (fun _ ↦ 1)) := by
  rw [vanishingDirections_eq_bot_of_not_contained (surfaceC2Immersion S) (fun _ : Unit ↦ 1)
    (punctureGeometry S P) ((public_nonplanar_iff S).mp h), admissibleDirections_eq_top]
  simp [EuclideanCoefficients, ConformalVariableOrderAsymptoticData.ModeIndex]

end Palomar.Paper1.Bridge
