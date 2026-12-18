module

public import SteklovLean.ConformalPhysicalLagrangianNormalization

@[expose] public section

/-! # Reverse physical normalization criterion

Equality with the actual smooth Krein action forces the physical asymptotic
normalization, using independence of genuine conormal modes.
-/
noncomputable section
set_option autoImplicit false
open Manifold Set
open scoped ContDiff
namespace SteklovLean.ConformalPhysicalNormalizationConverse
open ConformalHarmonicSelection
open ConformalArticleAsymptoticExtraction ConformalBoundedAsymptoticSurjectivity
open ConformalPhysicalLagrangianNormalization ConformalPhysicalInteractionMap
open ConformalPhysicalGram ConformalPhysicalConormalDecomposition
open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
open ConformalVariableOrderAsymptoticData ConformalLagrangianDictionary
open FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

theorem data_mem_normalization_of_normal_eq_smoothAction
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (f : smoothBoundaryData (M := M)) (u : HarmonicSpace order G)
    (htrace : boundaryTrace order R p G.metric u = f)
    (hnormal : normalTrace order R p G.metric u =
      ConformalPhysicalSpectralRealization.smoothAction p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) D M₀ f) :
    euclideanDataMap order G u ∈ normalization (euclideanInteractionMap order G D) M₀ := by
  let c := euclideanPrincipalMap order G u
  let cM := M₀ (ConformalKreinClassification.coreTranspose
    (toL2 (metricAtOne G.metric) (boundaryCompact G))
    (psi G.metric (boundaryCompact G) D) f)
  let v := extensionWithPrincipal order G hcomponent D f cM
  have hvdata : euclideanDataMap order G v ∈
      normalization (euclideanInteractionMap order G D) M₀ :=
    (extension_data_mem_physical_normalization order G horder hcomponent D M₀ f cM).mpr rfl
  have hvnormal := normalized_extension_normal_eq_smoothAction order G horder hcomponent
    D M₀ f v (boundaryTrace_extensionWithPrincipal order G hcomponent D f cM) hvdata
  have hext := eq_extensionWithPrincipal order G hcomponent D u
  rw [htrace] at hext
  have hn : normalTrace order R p G.metric
      (extensionWithPrincipal order G hcomponent D f c) =
    normalTrace order R p G.metric v := by
    rw [← hext]
    exact hnormal.trans hvnormal.symm
  change normalTrace order R p G.metric
      (referenceHarmonicLift order G hcomponent f + modeToPaper order R p G.metric D c) =
    normalTrace order R p G.metric
      (referenceHarmonicLift order G hcomponent f + modeToPaper order R p G.metric D cM) at hn
  rw [map_add, map_add, normalTrace_mode, normalTrace_mode] at hn
  have hc : c = cM := (coefficientLinearEquiv J order).injective <|
    ConformalPhysicalConormalIndependence.normalModes_injective hcomponent G.metric D
      G.standing.radius_pos (add_left_cancel hn)
  rw [hext]
  change euclideanDataMap order G
    (extensionWithPrincipal order G hcomponent D f c) ∈ _
  rw [hc]
  exact hvdata

end SteklovLean.ConformalPhysicalNormalizationConverse

/-- info: 'SteklovLean.ConformalPhysicalNormalizationConverse.data_mem_normalization_of_normal_eq_smoothAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNormalizationConverse.data_mem_normalization_of_normal_eq_smoothAction
