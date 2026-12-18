module

public import SteklovLean.ConformalPhysicalConormalDecomposition

@[expose] public section

/-! # Literal trace, conormal and coefficients of admissible harmonic selections -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.ConformalHarmonicSelection
open ConformalSmoothBoundaryData ConformalSmoothHarmonicSpace
open ConformalGlobalAdmissibleSpace ConformalVariableOrderAsymptoticData
open ConformalBoundedDirichletOperator ConformalSmoothNormalTrace
open ConformalPhysicalConormalDecomposition FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (order : J → ℕ) (R : J → ℝ) (p : J → OpenPartialHomeomorph M ℂ)
  (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
local notation "H" => paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)
local notation "S" => smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
local notation "B" => smoothBoundaryData (M := M)

/-- Actual pointwise trace on the full admissible harmonic carrier. -/
def boundaryTrace : H →ₗ[ℝ] B where
  toFun u := ⟨boundaryRestriction (𝓡∂ 2) u.1, boundaryRestriction_mem u.property.2.1⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

/-- Actual outward conormal trace, with the same metric as harmonicity. -/
def normalTrace : H →ₗ[ℝ] B :=
  (harmonicNormalTrace g).comp ((H).subtype.codRestrict S (fun u ↦ u.property.2))

/-- Principal coefficient extraction in the Euclidean coordinates used by Psi. -/
def coefficients (hR : ∀ l, 0 < R l) : H →ₗ[ℝ] EuclideanCoefficients J order :=
  (coefficientLinearEquiv J order).symm.toLinearMap.comp
    (harmonicCoefficientMap order R hR p S)

/-- Every globally bounded harmonic function is admissible with zero growing
coefficients, for every finite choice of orders. -/
def boundedToPaper : boundedHarmonicSpace (metricAtOne g) →ₗ[ℝ] H :=
  (boundedHarmonicSpace (metricAtOne g)).subtype.codRestrict H (fun u ↦
    ⟨⟨0, ConformalArticleDirichletLift.hasCoefficients_zero_of_bounded order R p u.1 u.property.2⟩,
      u.property.1⟩)

/-- The corrected geometric mode family, valued in the literal harmonic space. -/
def modeToPaper
    (D : ConformalGlobalCorrectedModes.Data order R p S (boundaryRestriction (𝓡∂ 2))) :
    EuclideanCoefficients J order →ₗ[ℝ] H :=
  (D.raw.comp (coefficientLinearEquiv J order).toLinearMap).codRestrict H (fun a ↦
    ⟨⟨coefficientLinearEquiv J order a, D.raw_hasCoefficients _⟩, D.raw_mem_smoothHarmonic _⟩)

theorem coefficients_bounded (hR : ∀ l, 0 < R l)
    (u : boundedHarmonicSpace (metricAtOne g)) :
    coefficients order R p g hR (boundedToPaper order R p g u) = 0 := by
  have h := globalCoefficientMap_eq_of_hasCoefficients order R hR p
    (admissibleHarmonicToAdmissible order R p S (boundedToPaper order R p g u)) 0
    (ConformalArticleDirichletLift.hasCoefficients_zero_of_bounded order R p u.1 u.property.2)
  change (coefficientLinearEquiv J order).symm
    (globalCoefficientMap order R hR p
      (admissibleHarmonicToAdmissible order R p S (boundedToPaper order R p g u))) = 0
  rw [h, map_zero]

theorem coefficients_mode (hR : ∀ l, 0 < R l)
    (D : ConformalGlobalCorrectedModes.Data order R p S (boundaryRestriction (𝓡∂ 2)))
    (a : EuclideanCoefficients J order) :
    coefficients order R p g hR (modeToPaper order R p g D a) = a := by
  have h := globalCoefficientMap_eq_of_hasCoefficients order R hR p
    (admissibleHarmonicToAdmissible order R p S (modeToPaper order R p g D a))
    (coefficientLinearEquiv J order a) (D.raw_hasCoefficients _)
  change (coefficientLinearEquiv J order).symm
    (globalCoefficientMap order R hR p
      (admissibleHarmonicToAdmissible order R p S (modeToPaper order R p g D a))) = a
  rw [h, LinearEquiv.symm_apply_apply]

theorem boundaryTrace_mode
    (D : ConformalGlobalCorrectedModes.Data order R p S (boundaryRestriction (𝓡∂ 2)))
    (a : EuclideanCoefficients J order) :
    boundaryTrace order R p g (modeToPaper order R p g D a) = 0 := by
  apply Subtype.ext
  exact D.raw_trace _

theorem normalTrace_mode
    (D : ConformalGlobalCorrectedModes.Data order R p S (boundaryRestriction (𝓡∂ 2)))
    (a : EuclideanCoefficients J order) :
    normalTrace order R p g (modeToPaper order R p g D a) =
      normalModes g D (coefficientLinearEquiv J order a) := rfl

end SteklovLean.ConformalHarmonicSelection

/-- info: 'SteklovLean.ConformalHarmonicSelection.coefficients_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelection.coefficients_bounded

/-- info: 'SteklovLean.ConformalHarmonicSelection.coefficients_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelection.coefficients_mode
