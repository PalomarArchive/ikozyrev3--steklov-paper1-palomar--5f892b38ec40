module

public import SteklovLean.RiemannianBoundaryL2Localization
public import SteklovLean.BoundaryPatchParameterSupport

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.RiemannianRobinValueLocalization
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open RiemannianGlobalBoundaryMeasure BoundaryLinePeriodization
open FullChartBoundaryParameter
open BoundaryPatchParameterSupport FullChartBoundaryNormalizedCoefficient
open FullChartBoundaryTransition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => boundaryMeasure e C g hb

/-- A physical L2 class gives the literal cutoff value trace in line L2.
The bound is chosen before the class and uses the actual boundary measure
and chart Jacobian. No pointwise regularity of its representative is needed. -/
theorem exists_bound (P : Patch I C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : BoundaryL2 e C g hb) (u : M → ℝ),
      (τ : M → ℝ) =ᵐ[ν] u →
      let v := fun t ↦ a (boundaryPoint t) *
        u (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
      MemLp v 2 volume ∧ (∫ t, (v t)^2) ≤ B * ‖τ‖^2 := by
  obtain ⟨hS, hSc, hSb, hcover⟩ := boundaryPiece_spec e C P
  have hs : tsupport (fun t ↦ a (boundaryPoint t)) ⊆
      boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) '' boundaryPiece e C P :=
    ((tsupport_comp_subset_preimage a HalfSpaceWeakTraceOperator.continuous_boundaryPoint).trans
      (fun t ht ↦ support_boundary_mem_buffer e C P a hplateau ht)).trans hcover
  obtain ⟨L, _, _, _, hL⟩ := RiemannianBoundaryL2Localization.exists_lineLocalization
    e C g hb P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
    hS hSc hSb (fun t ↦ a (boundaryPoint t))
      (ha.continuous.comp HalfSpaceWeakTraceOperator.continuous_boundaryPoint) hs
  refine ⟨‖L‖^2, sq_nonneg _, ?_⟩
  intro τ u hτ v
  have he := hL τ u hτ
  refine ⟨(Lp.memLp (L τ)).ae_eq he, ?_⟩
  have hsq : (∫ t, (v t)^2) = ‖L τ‖^2 := by
    rw [Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp (L τ))]
    exact integral_congr_ae (he.symm.mono fun t ht ↦ congrArg (fun q : ℝ ↦ q^2) ht)
  rw [hsq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

end SteklovLean.RiemannianRobinValueLocalization

/-- info: 'SteklovLean.RiemannianRobinValueLocalization.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinValueLocalization.exists_bound
