module

public import SteklovLean.ImmersionChartFluxCalculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Matrix
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxPositive
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal
open ImmersionChartFlux ImmersionFluxDerivatives
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The original induced chart Gram matrix is positive definite, because it
is the ambient Gram matrix of the immersion axes and its determinant is positive. -/
theorem gram_posDef (p : M) (hp : p ∈ (chartAt H c).source) :
    (ImmersionChartFlux.gram F b c p).PosDef := by
  have hg : ImmersionChartFlux.gram F b c p =
      Matrix.gram ℝ (fun i ↦ ambientDifferential F p (axis b c i p)) := rfl
  have hsemi : (ImmersionChartFlux.gram F b c p).PosSemidef := by
    rw [hg]
    exact Matrix.posSemidef_gram ℝ _
  exact hsemi.posDef_iff_det_ne_zero.mpr (det_gram_pos F b c p hp).ne'

/-- The coefficients in the actual weak Poisson equation are positive definite;
no ellipticity assumption is supplied separately from the original immersion. -/
theorem flux_posDef (p : M) (hp : p ∈ (chartAt H c).source) :
    Matrix.PosDef (fun i j ↦ area F b c p * (ImmersionChartFlux.gram F b c p)⁻¹ i j) := by
  exact ((gram_posDef F b c p hp).inv).smul (area_pos F b c p hp)

/-- Strict positivity of the genuine coordinate energy on every nonzero
coordinate covector. This is pointwise ellipticity, not yet a uniform compact bound. -/
theorem quadratic_pos (p : M) (hp : p ∈ (chartAt H c).source)
    (ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, ξ i * (area F b c p * (ImmersionChartFlux.gram F b c p)⁻¹ i j) * ξ j := by
  have h := (flux_posDef F b c p hp).dotProduct_mulVec_pos hξ
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_assoc] using h

end SteklovLean.ImmersionFluxPositive

/-- info: 'SteklovLean.ImmersionFluxPositive.gram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxPositive.gram_posDef

/-- info: 'SteklovLean.ImmersionFluxPositive.flux_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxPositive.flux_posDef

/-- info: 'SteklovLean.ImmersionFluxPositive.quadratic_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxPositive.quadratic_pos
