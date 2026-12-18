module

public import SteklovLean.ConformalCutoffPrincipalBoundaryEndpoint
public import SteklovLean.ConformalGlobalCorrectedModes
public import SteklovLean.FinitePunctureBoundary

@[expose] public section

/-!
# Packaging the canonical cutoff--Poisson family as corrected modes

The energy construction produces corrections on the compact filling, while
the paper's corrected modes live on the original surface.  This module forms
their literal sum with the cutoff principal family and packages it into
`ConformalGlobalCorrectedModes.Data`.  Boundary smoothness is proved as part of the canonical regular family.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace SteklovLean

open ConformalCutoffPrincipalBoundaryEndpoint
open ConformalCutoffPrincipalFamily
open ConformalCutoffPrincipalRegularFamily
open ConformalGlobalCorrectedModes
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureBoundary
open FinitePunctureCutoffFamily
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

namespace ConformalCutoffPrincipalRegularFamily.Data

/-- The literal corrected physical family: restrict the compact correction
to the old surface and add its prescribed cutoff principal part. -/
def correctedPhysical
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))]
    (D : Data order p R data g) :
    Coefficients J order →ₗ[ℝ] (M → ℝ) where
  toFun c q := D.raw c (ofOriginal q) + cutoffPrincipal order p data c q
  map_add' c d := by
    funext q
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' a c := by
    funext q
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem correctedPhysical_apply
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))]
    (D : Data order p R data g) (c : Coefficients J order) (q : M) :
    D.correctedPhysical order p R data g c q =
      D.raw c (ofOriginal q) + cutoffPrincipal order p data c q :=
  rfl

/-- The complete regular family gives the exact corrected-mode package used
by the dimension theorem. Harmonicity, exact coefficients, and zero trace
are derived from the family and geometric boundary identification. -/
def toGlobalCorrectedModes
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))]
    (D : Data order p R data g)
    (hboundaryMap : ∀ q ∈ (𝓡∂ 2).boundary M,
      ofOriginal q ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J))) :
    ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) g)
      (boundaryRestriction (𝓡∂ 2)) := by
  let raw := D.correctedPhysical order p R data g
  refine {
    raw := raw
    raw_mem_smoothHarmonic := ?_
    raw_hasCoefficients := ?_
    raw_trace := ?_ }
  · intro c
    exact
      ConformalCutoffPrincipalBoundaryEndpoint.ValueRegularity.mem_smoothHarmonic
        order p R data g c (D.regular c)
  · intro c
    exact (D.regular c).hasCoefficients
  · intro c
    rw [boundaryRestriction_eq_zero_iff]
    intro q hq
    have hqFilled : ofOriginal q ∈
        (𝓡∂ 2).boundary (Filling (M := M) (J := J)) :=
      hboundaryMap q hq
    have hprincipal := congrFun
      (boundaryRestriction_cutoffPrincipal_eq_zero
        order p geom data c) ⟨q, hq⟩
    change D.raw c (ofOriginal q) + cutoffPrincipal order p data c q = 0
    rw [(D.regular c).zero_boundary (ofOriginal q) hqFilled]
    simpa only [boundaryRestriction_apply, Pi.zero_apply, zero_add] using
      hprincipal

end ConformalCutoffPrincipalRegularFamily.Data

end SteklovLean

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalRegularFamily.Data.toGlobalCorrectedModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalRegularFamily.Data.toGlobalCorrectedModes

end AxiomCheck
