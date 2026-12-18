module

public import SteklovLean.ConformalCutoffPrincipalCorrectedModes
public import SteklovLean.ConformalLiteralKernelUniqueness

@[expose] public section

/-! # Geometric corrected modes and the exact literal kernel dimension

The cutoff--Poisson construction, including physical boundary regularity,
provides the actual corrected modes without an assumed smooth correction.
The geometric inputs use smooth charts and a conformal coefficient smooth
only on the punctured disk.
Combining them with removable-singularity uniqueness gives the dimension
formula for the paper's literal zero-boundary harmonic space.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology BigOperators

namespace SteklovLean.ConformalGeometricCorrectedModes

open ConformalCutoffPrincipalEnergyFamily
open ConformalCutoffPrincipalFamily
open ConformalCutoffPrincipalLoad
open ConformalCutoffPrincipalModelTransport
open ConformalCutoffPrincipalPoisson
open ConformalFilledContinuousPunctureBound
open ConformalGlobalAdmissibleSpace
open ConformalPaperF1
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing
open FullChartAffineWeakJet
open RiemannianCoordinateLaplacian

open ConformalCutoffPrincipalRegularFamily ConformalSmoothHarmonicSpace

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- The geometric hypotheses construct the full linear family of smooth
harmonic zero-boundary modes with all prescribed principal coefficients. -/
theorem exists_correctedModes
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hr : ∀ l, 0 < r l) :
    Nonempty (ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2))) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  obtain ⟨D⟩ := exists_linear_interior_regular_corrected_family
    order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data hr
  refine ⟨D.toGlobalCorrectedModes order p R geom data (metricAtOne g) ?_⟩
  intro q hq
  exact (FinitePunctureBoundary.ofOriginal_isBoundaryPoint_iff p R
    geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv q).2 hq

/-- Exact kernel dimension, with corrected modes and coefficient uniqueness
both derived from geometry rather than assumed as inputs. -/
theorem finrank_paperZeroBoundaryKernel [Nonempty J]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hr : ∀ l, 0 < r l) :
    Module.finrank ℝ
      (paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)) =
        ∑ l, (2 * order l + 1) := by
  obtain ⟨D⟩ := exists_correctedModes
    order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data hr
  exact ConformalLiteralKernelUniqueness.finrank_paperZeroBoundaryKernel_of_correctedModes
    order R r ρ p geom hp hpInv hcomponent g μ hconformal hμ data D

end SteklovLean.ConformalGeometricCorrectedModes

/-- info: 'SteklovLean.ConformalGeometricCorrectedModes.exists_correctedModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalGeometricCorrectedModes.exists_correctedModes

/-- info: 'SteklovLean.ConformalGeometricCorrectedModes.finrank_paperZeroBoundaryKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalGeometricCorrectedModes.finrank_paperZeroBoundaryKernel

