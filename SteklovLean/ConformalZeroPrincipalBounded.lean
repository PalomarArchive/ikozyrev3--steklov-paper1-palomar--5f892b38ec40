module

public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.ConformalBoundedDirichletOperator
public import SteklovLean.ConformalBoundedNormalPairing

@[expose] public section

/-!
# Zero principal part implies global boundedness

For an element of the literal article harmonic space, vanishing canonical
principal coefficients makes every end reading bounded.  Compactness of the
physical core and finiteness of the end set then give one global bound.  This
is the concrete bridge needed to apply the already proved compactified energy
positivity to a difference with zero asymptotic data.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalZeroPrincipalBounded

open ConformalArticleAsymptoticExtraction
open ConformalBoundedDirichletOperator
open ConformalGlobalAdmissibleSpace
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Vanishing canonical principal coefficients force a literal admissible
harmonic function to be globally bounded. -/
theorem bounded_of_principalCoefficientMap_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (hcoeff : principalCoefficientMap order G u = 0) :
    ∃ C : ℝ, ∀ q, |u.1 q| ≤ C := by
  have hadm := globalCoefficientMap_hasCoefficients order R
    G.standing.radius_pos p
    (admissibleHarmonicToAdmissible order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric)) u)
  change HasCoefficients order R (chartReadings p u.1)
    (principalCoefficientMap order G u) at hadm
  rw [hcoeff] at hadm
  choose Cend hCend using hadm
  obtain ⟨Ccore, hCcore⟩ :=
    G.standing.core_compact.exists_bound_of_continuousOn
      u.property.2.1.continuous.continuousOn
  refine ⟨|Ccore| + ∑ l, |Cend l|, fun q ↦ ?_⟩
  by_cases hq : q ∈ G.standing.core
  · exact (hCcore q hq).trans <| (le_abs_self Ccore).trans <|
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have hqunion : q ∈ ⋃ l, (p l).source := by
      rw [← G.standing.outside_core_eq]
      exact hq
    simp only [mem_iUnion] at hqunion
    obtain ⟨l, hql⟩ := hqunion
    have hz : p l q ∈ ball (0 : ℂ) (R l) \ {0} := by
      rw [← G.standing.target_eq l]
      exact (p l).map_source hql
    have hend := hCend l (p l q) hz
    simp [chartReadings_apply,
      HigherOrderPuncturePrincipalParts.principalPart] at hend
    rw [(p l).left_inv hql] at hend
    exact hend.trans <| le_trans (le_abs_self (Cend l)) <|
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cend i)) (Finset.mem_univ l)).trans <|
        le_add_of_nonneg_left (abs_nonneg Ccore)

/-- The same field, packaged in the bounded harmonic carrier used by the
physical compactification and energy theorem. -/
def toBoundedHarmonic
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (hcoeff : principalCoefficientMap order G u = 0) :
    boundedHarmonicSpace (metricAtOne G.metric) :=
  ⟨u.1, u.property.2,
    bounded_of_principalCoefficientMap_eq_zero order G u hcoeff⟩

@[simp] theorem toBoundedHarmonic_coe
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (hcoeff : principalCoefficientMap order G u = 0) :
    (toBoundedHarmonic order G u hcoeff : M → ℝ) = u.1 := rfl

/-- The compactified Green theorem gives nonnegative physical boundary
energy for every admissible harmonic field with zero principal part. -/
theorem boundary_energy_nonneg_of_principalCoefficientMap_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (u : HarmonicSpace order G)
    (hcoeff : principalCoefficientMap order G u = 0) :
    0 ≤ ∫ q,
      ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
          (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
          G.metric u.1 q * u.1 q
      ∂ConformalBoundaryMeasure.measure (metricAtOne G.metric)
        (G.standing.core_compact.of_isClosed_subset
          ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
          G.standing.boundary_subset_core) := by
  let ub := toBoundedHarmonic order G u hcoeff
  have h := ConformalBoundedNormalPairing.pairing_properties
    p R G.standing G.chart_smooth G.chart_inverse_smooth G.metric
      G.factor G.conformal G.factor_smooth hcomponent G.factor_pos ub ub
  exact h.2.2

end SteklovLean.ConformalZeroPrincipalBounded

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalZeroPrincipalBounded.bounded_of_principalCoefficientMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalZeroPrincipalBounded.bounded_of_principalCoefficientMap_eq_zero

/-- info: 'SteklovLean.ConformalZeroPrincipalBounded.boundary_energy_nonneg_of_principalCoefficientMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalZeroPrincipalBounded.boundary_energy_nonneg_of_principalCoefficientMap_eq_zero
