module

public import SteklovLean.ConformalBoundarySmoothReduction
public import SteklovLean.ConformalCutoffPrincipalRegularFamily

@[expose] public section

/-!
# Smooth harmonicity of the canonical corrected conformal modes

The constructed family is smooth on the physical interior and at the
physical boundary. Density extends its interior harmonicity to the boundary,
giving membership in the paper's literal smooth harmonic submodule.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ConformalCutoffPrincipalBoundaryEndpoint

open ConformalBoundarySmoothReduction
open ConformalCutoffPrincipalFamily
open ConformalCutoffPrincipalRegularFamily
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily
open FinitePunctureValueGluing
open FullChartAffineWeakJet

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Every member of the constructed regular family belongs to the literal
smooth harmonic space; boundary regularity is supplied by that family. -/
theorem ValueRegularity.mem_smoothHarmonic
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (c : Coefficients J order)
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))]
    {v : Filling (M := M) (J := J) → ℝ}
    (hreg : ValueRegularity order p R data g c v) :
    (fun x ↦ v (ofOriginal x) + cutoffPrincipal order p data c x) ∈
      smoothHarmonicSubmodule (𝓡∂ 2) g := by
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  exact mem_smoothHarmonicSubmodule_of_interior_of_boundary
    (𝓡∂ 2) g (halfSpaceBasis e).addHaar (halfSpaceBasis e)
      hreg.smooth_original_interior hreg.smooth_original_boundary
      hreg.harmonic_original_interior

end SteklovLean.ConformalCutoffPrincipalBoundaryEndpoint

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalBoundaryEndpoint.ValueRegularity.mem_smoothHarmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalBoundaryEndpoint.ValueRegularity.mem_smoothHarmonic

end AxiomCheck
