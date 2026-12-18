module

public import SteklovLean.ConformalPhysicalDtN

@[expose] public section

/-! # Smooth physical conormal modes and the literal boundary decomposition

The corrected modes and bounded harmonic lift already exist geometrically.
Apply the actual smooth normal trace to their literal function identity.
No boundary Cauchy uniqueness or independence is asserted in this module.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalPhysicalConormalDecomposition

open ConformalSmoothBoundaryData ConformalBoundedDirichletOperator
open ConformalSmoothNormalTrace ConformalSmoothHarmonicSpace ConformalPhysicalDtN
open ConformalGlobalCorrectedModes ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureStandingGeometry FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The actual smooth conormal family of any constructed corrected modes. -/
def normalModes {order : J → ℕ} {R : J → ℝ}
    {p : J → OpenPartialHomeomorph M ℂ}
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : Data order R p (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2))) :
    Coefficients J order →ₗ[ℝ] smoothBoundaryData (M := M) :=
  (harmonicNormalTrace g).comp (D.raw.codRestrict _ D.raw_mem_smoothHarmonic)

@[simp] theorem normalModes_apply {order : J → ℕ} {R : J → ℝ}
    {p : J → OpenPartialHomeomorph M ℂ}
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (D : Data order R p (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2)))
    (a : Coefficients J order) (q : (𝓡∂ 2).boundary M) :
    (normalModes g D a).1 q = normalDerivative g (D.raw a) q := rfl

/-- For one geometrically constructed mode family, every literal admissible
harmonic function has the physical conormal reading S₀(trace u) + Ψ(coeff u).
This covers arbitrary finite end sets and orders, including no ends. -/
theorem exists_normalDerivative_decomposition [Nonempty M]
    (order : J → ℕ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    : ∃ D : Data order R p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)),
      ∀ u : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
        ∃ f : smoothBoundaryData (M := M),
          f.1 = boundaryRestriction (𝓡∂ 2) u.1 ∧
          normalDerivative g u.1 = (dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f).1 +
            (normalModes g D (harmonicCoefficientMap order R geom.radius_pos p
              (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u)).1 := by
  obtain ⟨D, hD⟩ := ConformalArticleHarmonicDecomposition.exists_decomposition
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  refine ⟨D, ?_⟩
  intro u
  obtain ⟨v, hvb, _hvc, hvBound, heq⟩ := hD u
  let vb : boundedHarmonicSpace (metricAtOne g) := ⟨v.1, v.property.2, hvBound⟩
  refine ⟨trace (metricAtOne g) vb, ?_, ?_⟩
  · funext q
    exact hvb q.2
  · rw [dtn_trace]
    let S := smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
    let a := harmonicCoefficientMap order R geom.radius_pos p S u
    let uh : S := ⟨u.1, u.property.2⟩
    let vh : S := ⟨v.1, v.property.2⟩
    let mh : S := ⟨D.raw a, D.raw_mem_smoothHarmonic a⟩
    have hsum : uh = vh + mh := Subtype.ext heq
    have hnormal := congrArg (harmonicNormalTrace g) hsum
    rw [map_add] at hnormal
    exact congrArg Subtype.val hnormal

end SteklovLean.ConformalPhysicalConormalDecomposition

/-- info: 'SteklovLean.ConformalPhysicalConormalDecomposition.exists_normalDerivative_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalConormalDecomposition.exists_normalDerivative_decomposition
