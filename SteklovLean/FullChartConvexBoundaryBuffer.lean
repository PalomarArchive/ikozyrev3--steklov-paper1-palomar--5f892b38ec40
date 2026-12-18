module

public import SteklovLean.FullChartBoundaryBuffer
public import SteklovLean.FullChartBoundaryDensityDifference

@[expose] public section

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace SteklovLean.FullChartConvexBoundaryBuffer
open FullChartBoundaryParameter FullChartBoundaryBuffer FullChartBoundaryLength
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- The boundary parameters of the actual convex model buffer are convex. -/
theorem convex_parameters {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (boundaryParameters e z K) := by
  intro t ht s hs a b ha hb hab
  have h := hK ht hs ha hb hab
  change linePoint e z (a • t + b • s) ∈ K
  have heq : linePoint e z (a • t + b • s) =
      a • linePoint e z t + b • linePoint e z s := by
    dsimp only [linePoint]
    rw [smul_add, smul_add]
    have hz : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    calc
      _ = (a • z + b • z) + (a • t + b • s) • FullChartAffineWeakJet.halfSpaceBasis e 1 := by rw [hz]
      _ = _ := by module
  rw [heq]
  exact h

/-- The original boundary density has positive mass and bounded differences
on the boundary portion of the same compact convex bulk coefficient buffer.
The estimate also includes the zero step, whose difference is zero. -/
theorem density_bounds {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
    (F : ImmersionCoordinates.C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    ∃ β L : ℝ, 0 < β ∧ 0 < L ∧
      (∀ t ∈ boundaryParameters e z K, β ≤ density e z c F t) ∧
      ∀ t ∈ boundaryParameters e z K, ∀ a : ℝ,
        t + a ∈ boundaryParameters e z K →
        |BoundaryLineDifference.difference (density e z c F) a t| ≤ L := by
  obtain ⟨β, U, L, hβ, _hU, hL, hb, hd⟩ :=
    FullChartBoundaryDensityDifference.exists_bounds e z c F hz
      (isCompact_boundaryParameters e z hK) (convex_parameters e z hconv)
      (boundaryParameters_subset_domain e z c hKT)
  refine ⟨β, L, hβ, hL, fun t ht ↦ (hb t ht).1, ?_⟩
  intro t ht a hta
  by_cases ha : a = 0
  · subst a
    simpa only [BoundaryLineDifference.difference, add_zero, sub_self, zero_div, abs_zero]
      using hL.le
  · exact hd t ht a ha hta

end SteklovLean.FullChartConvexBoundaryBuffer

/-- info: 'SteklovLean.FullChartConvexBoundaryBuffer.convex_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConvexBoundaryBuffer.convex_parameters

/-- info: 'SteklovLean.FullChartConvexBoundaryBuffer.density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConvexBoundaryBuffer.density_bounds
