module

public import SteklovLean.ConformalGeometricCorrectedModes

@[expose] public section

/-! # Corrected modes from the smooth punctured-end hypotheses

All cutoffs and their radii are constructed here. Only smoothness and
positivity of the old conformal coefficient off zero are assumed. The
original surface and its end charts are smooth, with no analytic hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold BigOperators

namespace SteklovLean.ConformalArticleCorrectedModes

open ConformalPaperF1 ConformalSmoothHarmonicSpace
open FinitePunctureCutoffFamily FinitePunctureConformalMetricOverlap
open FinitePunctureStandingGeometry FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Smooth corrected modes with every prescribed principal coefficient,
constructed from punctured-end geometry and a metric smooth on the surface. -/
theorem exists_correctedModes
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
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
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z) :
    Nonempty (ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2))) := by
  let r : J → ℝ := fun l ↦ R l / 4
  let ρ : J → ℝ := fun l ↦ R l / 2
  have hr : ∀ l, 0 < r l := fun l ↦ div_pos (geom.radius_pos l) (by norm_num)
  have hrρ : ∀ l, r l < ρ l := by
    intro l
    dsimp [r, ρ]
    linarith [geom.radius_pos l]
  have hρR : ∀ l, ρ l < R l := by
    intro l
    dsimp [ρ]
    linarith [geom.radius_pos l]
  obtain ⟨data⟩ := exists_endPatchData_family μ R r ρ
    (fun l ↦ (hr l).le) hrρ hρR hμ hμpos
  exact ConformalGeometricCorrectedModes.exists_correctedModes
    order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data hr

/-- The dimension formula for the paper's literal zero-boundary kernel under
the smooth punctured-end hypotheses, with no cutoff packet as input. -/
theorem finrank_paperZeroBoundaryKernel [Nonempty J]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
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
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z) :
    Module.finrank ℝ
      (paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)) =
        ∑ l, (2 * order l + 1) := by
  let r : J → ℝ := fun l ↦ R l / 4
  let ρ : J → ℝ := fun l ↦ R l / 2
  have hr : ∀ l, 0 < r l := fun l ↦ div_pos (geom.radius_pos l) (by norm_num)
  have hrρ : ∀ l, r l < ρ l := by
    intro l
    dsimp [r, ρ]
    linarith [geom.radius_pos l]
  have hρR : ∀ l, ρ l < R l := by
    intro l
    dsimp [ρ]
    linarith [geom.radius_pos l]
  obtain ⟨data⟩ := exists_endPatchData_family μ R r ρ
    (fun l ↦ (hr l).le) hrρ hρR hμ hμpos
  exact ConformalGeometricCorrectedModes.finrank_paperZeroBoundaryKernel
    order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data hr

/-- Each principal-coefficient vector has exactly one literal zero-boundary
smooth harmonic representative; in particular this gives every basis mode. -/
theorem existsUnique_kernel_with_coefficients [Nonempty J]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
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
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z) (c : ConformalVariableOrderAsymptoticData.Coefficients J order) :
    ∃! u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g),
      ConformalGlobalAdmissibleSpace.kernelCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
        (boundaryRestriction (𝓡∂ 2)) u = c := by
  let r : J → ℝ := fun l ↦ R l / 4
  let ρ : J → ℝ := fun l ↦ R l / 2
  have hr : ∀ l, 0 < r l := fun l ↦ div_pos (geom.radius_pos l) (by norm_num)
  have hrρ : ∀ l, r l < ρ l := by
    intro l
    dsimp [r, ρ]
    linarith [geom.radius_pos l]
  have hρR : ∀ l, ρ l < R l := by
    intro l
    dsimp [ρ]
    linarith [geom.radius_pos l]
  obtain ⟨data⟩ := exists_endPatchData_family μ R r ρ
    (fun l ↦ (hr l).le) hrρ hρR hμ hμpos
  obtain ⟨D⟩ := ConformalGeometricCorrectedModes.exists_correctedModes
    order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data hr
  have hinj := ConformalGlobalKernelDimension.coefficientMap_injective_of_zero_unique
    order R geom.radius_pos p (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (boundaryRestriction (𝓡∂ 2))
    (fun u hu ↦ ConformalLiteralKernelUniqueness.eq_zero_of_kernelCoefficient_eq_zero
      order R r ρ p geom hp hpInv hcomponent g μ hconformal hμ data u hu)
  refine ⟨D.modes c, D.kernelCoefficientMap_modes geom.radius_pos c, ?_⟩
  intro v hv
  exact hinj (hv.trans (D.kernelCoefficientMap_modes geom.radius_pos c).symm)

end SteklovLean.ConformalArticleCorrectedModes

/-- info: 'SteklovLean.ConformalArticleCorrectedModes.exists_correctedModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleCorrectedModes.exists_correctedModes

/-- info: 'SteklovLean.ConformalArticleCorrectedModes.finrank_paperZeroBoundaryKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleCorrectedModes.finrank_paperZeroBoundaryKernel

/-- info: 'SteklovLean.ConformalArticleCorrectedModes.existsUnique_kernel_with_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleCorrectedModes.existsUnique_kernel_with_coefficients
