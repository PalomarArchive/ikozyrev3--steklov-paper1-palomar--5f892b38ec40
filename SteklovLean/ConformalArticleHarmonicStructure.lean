module

public import SteklovLean.ConformalPhysicalConormalIndependence
public import SteklovLean.ConformalAdmissibilityRadius

@[expose] public section

/-! # Literal geometric harmonic structure, including empty end sets

The existing geometric corrected modes and harmonic decomposition are joined
to the proved physical conormal independence. Principal coefficient extraction
on the literal kernel is bijective for every finite end set, including empty.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold BigOperators

namespace SteklovLean.ConformalArticleHarmonicStructure
open ConformalSmoothHarmonicSpace ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData ConformalPhysicalConormalDecomposition
open FinitePunctureStandingGeometry FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- The finite endwise coefficient vector is the sum of its individual modes. -/
theorem coefficient_expansion (order : J → ℕ) (c : Coefficients J order) :
    c = ∑ i : ModeIndex J order, c i.1 i.2 • coefficientUnit J order i := by
  classical
  ext l m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single m]
    · simp [coefficientUnit]
    · intro n _ hnm
      simp [coefficientUnit, hnm]
    · simp
  · intro k _ hkl
    simp [coefficientUnit, hkl]
  · simp

/-- The regular part of a literal admissible intrinsic harmonic function
extends harmonically over every filled puncture. The end equation and all
cutoff data are constructed from the original metric and smooth end charts. -/
theorem exists_regularPart_extension
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (u : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)) (l : J) :
    ∃ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v (ball 0 (R l)) ∧
      EqOn v (chartReadings p u.1 l - HigherOrderPuncturePrincipalParts.principalPart (order l)
        (harmonicCoefficientMap order R geom.radius_pos p
          (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u l))
        (ball 0 (R l) \ {0}) := by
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
  obtain ⟨data⟩ := FinitePunctureCutoffFamily.exists_endPatchData_family μ R r ρ
    (fun l ↦ (hr l).le) hrρ hρR hμ hμpos
  have hreading := ConformalPunctureReadingHarmonicity.harmonicOnNhd_chartReadings_of_intrinsic
    R r ρ p geom.target_eq hp hpInv g μ hconformal data u.1 u.property.2.1 u.property.2.2
  have hcoeff := globalCoefficientMap_hasCoefficients order R geom.radius_pos p
    (admissibleHarmonicToAdmissible order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u)
  obtain ⟨B, hB⟩ := hcoeff l
  exact HigherOrderPunctureRegularPart.exists_regularPart_extension (order l) _
    (geom.radius_pos l) (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
    (hreading l) (fun z hz ↦ (hB z hz).trans (le_max_left B 1))

/-- Principal coefficients are injective on the actual zero-boundary kernel,
without a Nonempty J restriction. -/
theorem kernelCoefficient_injective
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    : Function.Injective (kernelCoefficientMap order R geom.radius_pos p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2))) := by
  intro u v hc
  let S := smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
  let T := boundaryRestriction (𝓡∂ 2) (M := M)
  let inc := zeroBoundaryToHarmonic order R p S T
  have hb : EqOn (u : M → ℝ) (v : M → ℝ) ((𝓡∂ 2).boundary M) := by
    intro q hq
    have hu := (boundaryRestriction_eq_zero_iff (𝓡∂ 2) u.1).mp u.property.2 q hq
    have hv := (boundaryRestriction_eq_zero_iff (𝓡∂ 2) v.1).mp v.property.2 q hq
    exact hu.trans hv.symm
  have he : inc u = inc v := ConformalArticleHarmonicDecomposition.eq_of_boundary_of_coefficients
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos hb hc
  apply Subtype.ext
  change (inc u : M → ℝ) = (inc v : M → ℝ)
  exact congrArg Subtype.val he

/-- Constructed geometric modes have independent physical conormals, and their
literal principal coefficient map is bijective with the stated dimension.
No Poisson solver, mode family, UCP or normed conormal package is supplied. -/
theorem exists_modes_with_independent_conormals
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    : ∃ D : ConformalGlobalCorrectedModes.Data order R p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)),
      Function.Bijective (kernelCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2))) ∧
      Module.finrank ℝ (paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)) =
        ∑ l, (2 * order l + 1) ∧
      LinearIndependent ℝ (fun i : ModeIndex J order ↦ normalModes g D (coefficientUnit J order i)) := by
  obtain ⟨D⟩ := ConformalArticleCorrectedModes.exists_correctedModes
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  have hinj := kernelCoefficient_injective order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  refine ⟨D, ⟨hinj, ?_⟩, ?_, ?_⟩
  · intro c
    exact ⟨D.modes c, D.kernelCoefficientMap_modes geom.radius_pos c⟩
  · exact D.finrank_zeroBoundaryKernel geom.radius_pos (fun u hu ↦ hinj (hu.trans (map_zero _).symm))
  · exact ConformalPhysicalConormalIndependence.normalModeFamily_linearIndependent
      hcomponent g D geom.radius_pos

/-- Every principal vector, including the unique empty vector, specifies one
and only one genuine zero-boundary harmonic function. -/
theorem existsUnique_kernel_with_coefficients
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (c : Coefficients J order) :
    ∃! u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g),
      kernelCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)) u = c := by
  obtain ⟨D, hbij, _hdim, _hind⟩ := exists_modes_with_independent_conormals
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  refine ⟨D.modes c, D.kernelCoefficientMap_modes geom.radius_pos c, ?_⟩
  intro v hv
  exact hbij.1 (hv.trans (D.kernelCoefficientMap_modes geom.radius_pos c).symm)

/-- Every element of the literal kernel is the finite sum of its corrected
basis modes with its canonical coefficients. This is the spanning statement
also when the set of ends is empty. -/
theorem kernel_eq_sum_modes
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
    (u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)) :
    u = ∑ i : ModeIndex J order,
      (kernelCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)) u i.1 i.2) •
          D.modes (coefficientUnit J order i) := by
  classical
  let c := kernelCoefficientMap order R geom.radius_pos p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)) u
  have hu : u = D.modes c := kernelCoefficient_injective
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
    (D.kernelCoefficientMap_modes geom.radius_pos c).symm
  have hsum := congrArg D.modes (coefficient_expansion order c)
  simp only [map_sum, map_smul] at hsum
  exact hu.trans hsum

end SteklovLean.ConformalArticleHarmonicStructure

/-- info: 'SteklovLean.ConformalArticleHarmonicStructure.exists_modes_with_independent_conormals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicStructure.exists_modes_with_independent_conormals

/-- info: 'SteklovLean.ConformalArticleHarmonicStructure.exists_regularPart_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicStructure.exists_regularPart_extension

/-- info: 'SteklovLean.ConformalArticleHarmonicStructure.kernel_eq_sum_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicStructure.kernel_eq_sum_modes

/-- info: 'SteklovLean.ConformalArticleHarmonicStructure.existsUnique_kernel_with_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicStructure.existsUnique_kernel_with_coefficients
