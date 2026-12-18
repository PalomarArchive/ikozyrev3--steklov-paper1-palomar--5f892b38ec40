module

public import SteklovLean.ConformalInteriorSupport
public import SteklovLean.ConformalBoundaryLocalUniqueness
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! # Global intrinsic Cauchy uniqueness on the original surface

The actual harmonic scalar has open support at interior points by the proved
variable-coefficient UCP. Zero physical Cauchy data exclude boundary points
from its support. The resulting clopen support misses every component because
each component meets the actual boundary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalCauchyUniqueness
open ConformalSmoothNormalTrace ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Zero actual Cauchy data make the actual harmonic support clopen in M. -/
theorem isClopen_tsupport
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (hzero : boundaryRestriction (𝓡∂ 2) u.1 = 0)
    (hnormal : normalDerivative g u.1 = 0) : IsClopen (tsupport u.1) := by
  refine ⟨isClosed_tsupport _, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro c hc
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint c with hi | hb
  · exact ConformalInteriorSupport.support_mem_nhds_of_harmonic g u c hi hc
  · have hz := ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_harmonic
      g u hzero hnormal c hb
    exact False.elim ((notMem_tsupport_iff_eventuallyEq.mpr hz) hc)

/-- Paper 1, lem:UCP: global uniqueness for arbitrary smooth intrinsic metrics
and all components meeting the boundary. Analytic continuation is proved,
not supplied as an assumption. No connectedness of the entire surface is needed. -/
theorem harmonic_eq_zero
    (hcomponent : ∀ p : M, ∃ c ∈ connectedComponent p, c ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (hzero : boundaryRestriction (𝓡∂ 2) u.1 = 0)
    (hnormal : normalDerivative g u.1 = 0) : u = 0 := by
  have hcl := (isClopen_tsupport g u hzero hnormal).compl
  apply Subtype.ext
  funext p
  obtain ⟨c, hcp, hc⟩ := hcomponent p
  have hz := ConformalBoundaryLocalUniqueness.eventually_eq_zero_of_harmonic
    g u hzero hnormal c hc
  have hc0 : c ∈ (tsupport u.1)ᶜ := notMem_tsupport_iff_eventuallyEq.mpr hz
  have hsub := isPreconnected_connectedComponent.subset_isClopen hcl ⟨c, hcp, hc0⟩
  exact image_eq_zero_of_notMem_tsupport (hsub mem_connectedComponent)

end SteklovLean.ConformalCauchyUniqueness

/-- info: 'SteklovLean.ConformalCauchyUniqueness.harmonic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCauchyUniqueness.harmonic_eq_zero
