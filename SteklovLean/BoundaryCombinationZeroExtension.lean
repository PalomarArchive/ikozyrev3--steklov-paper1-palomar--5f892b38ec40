module

public import SteklovLean.BoundaryCombinationReading
public import SteklovLean.HalfSpaceScalarExtension

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryCombinationZeroExtension
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive BoundaryCombinationReading
open PlanarFluxReflection PlanarFluxOneSided
open BoundaryInteriorAtlas FullChartGlobalBoundaryMeasure FullChartCenteredBoundaryGeometry
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- A point on the planar seam reads an actual manifold boundary point. -/
theorem boundary_point (c : M) {z : Plane} (hz : z.1 = 0)
    (ht : fromPair e z ∈ (extChartAt I c).target) :
    (extChartAt I c).symm (fromPair e z) ∈ (I).boundary M := by
  have hfr : fromPair e z ∈ frontier (range I) := by
    have hefr : frontier (e '' range (𝓡∂ 2)) = e '' frontier (range (𝓡∂ 2)) :=
      (e.toHomeomorph.image_frontier _).symm
    rw [ModelWithCorners.transContinuousLinearEquiv_range, hefr]
    refine ⟨e.symm (fromPair e z), ?_, by simp⟩
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (e.symm (fromPair e z)) 0
    rw [← normal_coordinate e, ContinuousLinearEquiv.symm_apply_apply, hz]
  apply ((ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e).isBoundaryPoint_iff_of_mem_atlas (n := 1) (by decide)
    (chart_mem_atlas (EuclideanHalfSpace 2) c)
    (show (extChartAt I c).symm (fromPair e z) ∈ (chartAt (EuclideanHalfSpace 2) c).source by
      simpa only [extChartAt_source] using (extChartAt I c).map_target ht)).mpr
  change extChartAt I c ((extChartAt I c).symm (fromPair e z)) ∈ frontier (extChartAt I c).target
  rw [(extChartAt I c).right_inv ht, mem_frontier_iff_notMem_interior ht]
  exact fun h ↦ hfr.2 (interior_mono (extChartAt_target_subset_range c) h)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- Physical zero Cauchy data imply zero ordinary first jets of any C2
extension agreeing with the original combination on the half-domain. -/
theorem planar_cauchy (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ) (c : M)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt I c).target)
    (heq : EqOn u (fun y ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e y)))) (positive ∩ U))
    (hzero : ∀ p ∈ (I).boundary M, linear α (F.toFun p) = 0 ∧
      mvfderiv I (fun q ↦ linear α (F.toFun q)) p = 0)
    {z : Plane} (hz : z ∈ U) (hz0 : z.1 = 0) : u z = 0 ∧ fderiv ℝ u z = 0 := by
  have hpos : z ∈ positive ∩ U := ⟨by change 0 ≤ z.1; simp [hz0], hz⟩
  have ht := htarget z hpos
  have hq := hzero _ (boundary_point e c hz0 ht)
  refine ⟨(heq hpos).trans hq.1, ?_⟩
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ linear α (F.toFun p)) :=
    (linear α).contMDiff.comp F.contMDiff_two
  apply ContinuousLinearMap.coe_injective
  apply (Basis.finTwoProd ℝ).ext
  intro i
  change fderiv ℝ u z (Basis.finTwoProd ℝ i) = 0
  rw [HalfSpaceChartJet.derivative_axis e c hU hpos ht
    (hf.mdifferentiableAt (by norm_num))
    ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) heq i, hq.2]
  rfl

/-- Original minimality and physical zero Cauchy data construct a C2 zero
extension near every actual boundary point, retaining its original reading. -/
theorem exists_zero_extension (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ)
    (hE : Module.finrank ℝ E = 2) (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (hzero : ∀ p ∈ (I).boundary M, linear α (F.toFun p) = 0 ∧
      mvfderiv I (fun q ↦ linear α (F.toFun q)) p = 0)
    (c : M) (hc : c ∈ (I).boundary M) :
    ∃ r > 0, ∃ w : Plane → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r,
        fromPair e z ∈ (extChartAt I c).target) ∧
      EqOn w (fun z ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e z))))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ linear α (F.toFun p)) :=
    (linear α).contMDiff.comp F.contMDiff_two
  obtain ⟨r, hr, u, hu, ht, heq⟩ := HalfSpaceScalarExtension.exists_extension e hf c hc
  refine ⟨r, hr, FlatZeroExtension.extend u, ?_, ht, ?_, ?_⟩
  · apply BoundaryCombinationReading.contDiffOn_zero_extension e F α c hE hminimal
      Metric.isOpen_ball hu ht heq
    exact fun z hz hz0 ↦ planar_cauchy e F α c Metric.isOpen_ball hu ht heq hzero hz hz0
  · intro z hz
    simpa only [FlatZeroExtension.extend, ite_eq_left (show 0 ≤ z.1 from hz.1)] using heq hz
  · intro z hz
    simp [FlatZeroExtension.extend, not_le.mpr hz]

/-- An almost everywhere zero original boundary combination and the actual
exterior free-boundary geometry supply the Cauchy data, hence a constructed
C2 zero extension. No zero first jet or planar PDE is assumed. -/
theorem exists_zero_extension_of_ae_zero (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ)
    (hE : Module.finrank ℝ E = 2) (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    (C : CountableChartCover (M := M) I) (hboundary : IsCompact ((I).boundary M))
    (hunit : ∀ p ∈ (I).boundary M, ‖F.toFun p‖ = 1)
    (horth : ∀ p ∈ (I).boundary M, ∀ w : Ambient3, inner ℝ (F.toFun p) w = 0 →
      inner ℝ (ambientDifferential F p (conormal F (halfSpaceBasis e) p p)) w = 0)
    (hext : ∀ p ∈ (I).boundary M,
      IsLocalMinOn (fun y ↦ ‖F.toFun (centeredExtChartInv e p y)‖ ^ 2) (range I) 0)
    (hz : (fun p ↦ linear α (F.toFun p)) =ᵐ[boundaryMeasure e C F hboundary] 0)
    (c : M) (hc : c ∈ (I).boundary M) :
    ∃ r > 0, ∃ w : Plane → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r,
        fromPair e z ∈ (extChartAt I c).target) ∧
      EqOn w (fun z ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e z))))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt I c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  exact exists_zero_extension e F α hE hminimal
    (AmbientLinearBoundaryCauchy.cauchy_of_ae_zero e F C hboundary hunit horth hext (linear α) hz) c hc

end SteklovLean.BoundaryCombinationZeroExtension

/-- info: 'SteklovLean.BoundaryCombinationZeroExtension.boundary_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationZeroExtension.boundary_point

/-- info: 'SteklovLean.BoundaryCombinationZeroExtension.planar_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationZeroExtension.planar_cauchy

/-- info: 'SteklovLean.BoundaryCombinationZeroExtension.exists_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationZeroExtension.exists_zero_extension

/-- info: 'SteklovLean.BoundaryCombinationZeroExtension.exists_zero_extension_of_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationZeroExtension.exists_zero_extension_of_ae_zero
