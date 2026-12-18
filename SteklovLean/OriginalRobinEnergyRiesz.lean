module

public import SteklovLean.CompactL2Gluing
public import SteklovLean.RobinEnergyLocalL2Restriction
public import SteklovLean.EnergyLocalL2Restriction
public import SteklovLean.OriginalRobinEnergyLocalL2
public import SteklovLean.RobinCompactEnergyControl
public import SteklovLean.RobinEnergyDefinite
public import SteklovLean.CompactCoverIntegral
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalRobinEnergyRiesz
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open BoundaryInteriorAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The actual Robin energy completion has compatible physical local L2
readings and global locally L2 representatives, and every L2 boundary load has a
unique Riesz vector in this same completion. All maps are constructed from the
geometry; weak-gradient and conormal identifications are not yet asserted. -/
theorem exists_family (F : C2Immersion (M := M) I)
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := FullChartGlobalBoundaryMeasure.boundaryMeasure e A F hb
    let : IsFiniteMeasure ν := (FullChartGlobalBoundaryMeasure.boundaryMeasure_spec e A F hb).1
    ∃ T : ∀ K : {K : Set M // IsCompact K},
        RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K.val),
      (∀ K (u : RobinEnergySeminorm.Test I μ ν), T K (u : RobinEnergyCompletion.Space I μ ν) =
        RobinEnergyTestLocalL2.reading I μ ν K.val K.property u) ∧
      (∀ w, ∃ f : M → ℝ, Measurable f ∧
        ∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧ MemLp f 2 (μ.restrict K.val)) ∧
      ∀ (ρ : M → ℝ), MemLp ρ 2 ν → ∃! u : RobinEnergyCompletion.Space I μ ν,
        ∀ v : RobinEnergyCompletion.Space I μ ν, inner ℝ u v =
          ∫ x, ρ x * (RobinEnergyCompletion.boundary I μ ν v : M → ℝ) x ∂ν := by
  intro g instMetric instContinuous μ instFinite ν instBoundaryFinite
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    isClosed_le continuous_const (by fun_prop)
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := hclosed.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  classical
  have H (K : {K : Set M // IsCompact K}) :=
    (OriginalRobinEnergyLocalL2.exists_reading e F A hb K.property (fun k _ ↦ hcomponent k)).exists
  choose T hT using H
  have hR (K L : {K : Set M // IsCompact K}) (hKL : K.val ⊆ L.val) :
      (EnergyLocalL2Restriction.restrict μ hKL).comp (T L) = T K :=
    RobinEnergyLocalL2Restriction.compatible I μ ν K.property L.property hKL (T K) (T L) (hT K) (hT L)
  have hOverlap := RobinEnergyLocalL2Restriction.family_overlap I μ ν T hR
  exact ⟨T, hT, fun w ↦ CompactL2Gluing.exists_representative μ (fun K ↦ T K w)
    (fun K L ↦ hOverlap K L w), RobinEnergyCompletion.exists_unique_boundary_load I μ ν⟩

end SteklovLean.OriginalRobinEnergyRiesz

/-- info: 'SteklovLean.OriginalRobinEnergyRiesz.exists_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinEnergyRiesz.exists_family
