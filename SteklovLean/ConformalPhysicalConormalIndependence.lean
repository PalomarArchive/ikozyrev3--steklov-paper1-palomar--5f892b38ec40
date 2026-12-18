module

public import SteklovLean.ConformalCauchyUniqueness

@[expose] public section

/-! # Independence of the actual smooth physical conormal modes

The geometric Cauchy uniqueness theorem annihilates the literal corrected
harmonic combination. Its proved principal coefficients then recover the
coefficient vector, without a supplied boundary uniqueness hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalPhysicalConormalIndependence
open ConformalSmoothNormalTrace ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity ConformalPhysicalConormalDecomposition
open ConformalVariableOrderAsymptoticData ConformalVariableOrderPunctureAdmissibility
open ConformalGlobalAdmissibleSpace

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  {order : J → ℕ} {R : J → ℝ} {p : J → OpenPartialHomeomorph M ℂ}

/-- A zero physical normal-mode relation has zero principal coefficient vector. -/
theorem eq_zero_of_normalModes_eq_zero
    (hcomponent : ∀ q : M, ∃ c ∈ connectedComponent q, c ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (hR : ∀ l, 0 < R l) (a : Coefficients J order) (ha : normalModes g D a = 0) : a = 0 := by
  have hu := ConformalCauchyUniqueness.harmonic_eq_zero hcomponent g
    ⟨D.raw a, D.raw_mem_smoothHarmonic a⟩ (D.raw_trace a) (congrArg Subtype.val ha)
  have hraw : D.raw a = D.raw 0 := (congrArg Subtype.val hu).trans (D.raw.map_zero).symm
  have hcoeff := D.raw_hasCoefficients a
  rw [hraw] at hcoeff
  exact coefficients_unique order R hR hcoeff (D.raw_hasCoefficients 0)

/-- Injectivity on all finite end/order blocks, including the empty block. -/
theorem normalModes_injective
    (hcomponent : ∀ q : M, ∃ c ∈ connectedComponent q, c ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (hR : ∀ l, 0 < R l) : Function.Injective (normalModes g D) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_normalModes_eq_zero hcomponent g D hR (a - b)
  rw [map_sub, hab, sub_self]

/-- The individual physical smooth conormals of the prescribed principal modes
are linearly independent on the actual boundary. -/
theorem normalModeFamily_linearIndependent
    (hcomponent : ∀ q : M, ∃ c ∈ connectedComponent q, c ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (hR : ∀ l, 0 < R l) :
    LinearIndependent ℝ (fun i : ModeIndex J order ↦ normalModes g D (coefficientUnit J order i)) := by
  exact (coefficientUnit_linearIndependent J order).map' (normalModes g D)
    (LinearMap.ker_eq_bot.mpr (normalModes_injective hcomponent g D hR))

end SteklovLean.ConformalPhysicalConormalIndependence

/-- info: 'SteklovLean.ConformalPhysicalConormalIndependence.normalModeFamily_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalConormalIndependence.normalModeFamily_linearIndependent
