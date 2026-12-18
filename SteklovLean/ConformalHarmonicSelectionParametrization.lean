module

public import SteklovLean.ConformalHarmonicSelection

@[expose] public section

/-! # Parametrization of all literal linear harmonic selections -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open Bundle Manifold Set Metric
open scoped ContDiff Manifold
namespace SteklovLean.ConformalHarmonicSelectionParametrization
open ConformalSmoothHarmonicSpace ConformalSmoothBoundaryData
open ConformalVariableOrderAsymptoticData ConformalGlobalAdmissibleSpace
open ConformalHarmonicSelection ConformalBoundedDirichletOperator
open ConformalPhysicalConormalDecomposition
open FinitePunctureStandingGeometry FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
    (order : J → ℕ)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))

variable
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)

local notation "H" => paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)
local notation "B" => smoothBoundaryData (M := M)
local notation "S" => smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
local notation "C₀" => coefficients order R p g geom.radius_pos
local notation "T" => boundaryTrace order R p g
local notation "N" => ConformalHarmonicSelection.normalTrace order R p g
local notation "S₀" => ConformalPhysicalDtN.dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos

/-- The bounded geometric lift, now valued in the full literal admissible space. -/
def referenceLift : B →ₗ[ℝ] H :=
  (boundedToPaper order R p g).comp
    (boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos)
local notation "L₀" => referenceLift order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos

/-- Construct an actual harmonic selection from any linear coefficient map. -/
def selection
    (D : ConformalGlobalCorrectedModes.Data order R p S (boundaryRestriction (𝓡∂ 2)))
    (G : B →ₗ[ℝ] EuclideanCoefficients J order) : B →ₗ[ℝ] H :=
  L₀ + (modeToPaper order R p g D).comp G

variable (D : ConformalGlobalCorrectedModes.Data order R p
  (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
local notation "U" => selection order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos D

theorem trace_reference (f : B) : T (L₀ f) = f :=
  trace_boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f

theorem coefficients_reference (f : B) : C₀ (L₀ f) = 0 :=
  coefficients_bounded order R p g geom.radius_pos _

theorem normal_reference (f : B) : N (L₀ f) = S₀ f := rfl

/-- Every constructed selection is a right inverse of the physical trace. -/
theorem trace_selection (G : B →ₗ[ℝ] EuclideanCoefficients J order) (f : B) :
    T (U G f) = f := by
  change T (L₀ f + modeToPaper order R p g D (G f)) = f
  rw [map_add, trace_reference, boundaryTrace_mode, add_zero]

/-- Canonical extraction recovers the prescribed coefficients exactly. -/
theorem coefficients_selection (G : B →ₗ[ℝ] EuclideanCoefficients J order) (f : B) :
    C₀ (U G f) = G f := by
  change C₀ (L₀ f + modeToPaper order R p g D (G f)) = G f
  rw [map_add, coefficients_reference, coefficients_mode, zero_add]

/-- The constructed harmonic selection has exactly the physical affine conormal. -/
theorem normal_selection (G : B →ₗ[ℝ] EuclideanCoefficients J order) (f : B) :
    N (U G f) = S₀ f + normalModes g D (coefficientLinearEquiv J order (G f)) := by
  change N (L₀ f + modeToPaper order R p g D (G f)) = _
  rw [map_add, normal_reference, normalTrace_mode]

/-- Pointwise harmonic decomposition for any geometrically valid corrected
mode family, with the actual bounded lift and canonical coefficients. -/
theorem decomposition (u : H) : u = L₀ (T u) + modeToPaper order R p g D (C₀ u) := by
  let v : H := L₀ (T u) + modeToPaper order R p g D (C₀ u)
  have ht : T u = T v := by
    simp only [v, map_add, trace_reference, boundaryTrace_mode, add_zero]
  have hc : C₀ u = C₀ v := by
    simp only [v, map_add, coefficients_reference, coefficients_mode, zero_add]
  apply ConformalArticleHarmonicDecomposition.eq_of_boundary_of_coefficients
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  · intro q hq
    exact congrArg (fun f : B ↦ f.1 ⟨q, hq⟩) ht
  · exact (coefficientLinearEquiv J order).symm.injective hc

/-- Every linear harmonic right inverse is the constructed selection of its
canonical coefficient map. No continuity of that right inverse is assumed. -/
theorem selection_eq (W : B →ₗ[ℝ] H) (hW : ∀ f, T (W f) = f) :
    W = U ((C₀).comp W) := by
  apply LinearMap.ext
  intro f
  have h := decomposition order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos D (W f)
  rw [hW f] at h
  exact h

/-- Existence and uniqueness concern linear maps on the literal smooth
boundary carrier, not just separate coefficient vectors for each datum. -/
theorem existsUnique_coefficients (W : B →ₗ[ℝ] H) (hW : ∀ f, T (W f) = f) :
    ∃! G : B →ₗ[ℝ] EuclideanCoefficients J order, W = U G := by
  refine ⟨(C₀).comp W, selection_eq order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos D W hW, ?_⟩
  intro G hG
  apply LinearMap.ext
  intro f
  have h := congrArg (fun A : B →ₗ[ℝ] H ↦ C₀ (A f)) hG
  rw [coefficients_selection] at h
  exact h.symm

/-- Equality of the actual conormal operators for every linear harmonic choice. -/
theorem normal_operator_eq (W : B →ₗ[ℝ] H) (hW : ∀ f, T (W f) = f) :
    (N).comp W = S₀ + (normalModes g D).comp
      ((coefficientLinearEquiv J order).toLinearMap.comp ((C₀).comp W)) := by
  apply LinearMap.ext
  intro f
  have h := congrArg (fun A : B →ₗ[ℝ] H ↦ N (A f))
    (selection_eq order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos D W hW)
  exact h.trans (normal_selection order p R geom hp hpInv g μ hconformal hμ hcomponent hμpos D ((C₀).comp W) f)

end SteklovLean.ConformalHarmonicSelectionParametrization

/-- info: 'SteklovLean.ConformalHarmonicSelectionParametrization.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelectionParametrization.decomposition

/-- info: 'SteklovLean.ConformalHarmonicSelectionParametrization.existsUnique_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelectionParametrization.existsUnique_coefficients

/-- info: 'SteklovLean.ConformalHarmonicSelectionParametrization.normal_operator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelectionParametrization.normal_operator_eq

/-- info: 'SteklovLean.ConformalHarmonicSelectionParametrization.trace_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelectionParametrization.trace_selection

/-- info: 'SteklovLean.ConformalHarmonicSelectionParametrization.coefficients_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalHarmonicSelectionParametrization.coefficients_selection
