module

public import SteklovLean.ConformalArticleHarmonicDecomposition
public import SteklovLean.HigherOrderPunctureRegularPart

@[expose] public section

/-! # The paper's half-radius admissibility equals full-chart admissibility

Compact truncation controls the outer part of every end. Consequently a
continuous function with bounded principal remainder on any smaller punctured
disk has bounded remainder on the whole end chart. No boundary behavior at
the artificial outer circle is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalAdmissibilityRadius
open FinitePunctureStandingGeometry FinitePunctureCompactness
open ConformalVariableOrderPunctureAdmissibility ConformalVariableOrderAsymptoticData
open ConformalGlobalAdmissibleSpace ConformalSmoothHarmonicSpace
open HigherOrderPuncturePrincipalParts

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}

/-- Continuity on the original surface controls an end reading away from its
puncture, including its artificial outer edge. -/
theorem outerReading_bounded (geom : StandingEndGeometry p R)
    {u : M → ℝ} (hu : Continuous u) (l : J) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) (R l) \ {0}, r ≤ ‖z‖ → |u ((p l).symm z)| ≤ C := by
  let A : Set ℂ := closedBall 0 (geom.truncationRadius l) \ ball 0 r
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAt : A ⊆ (p l).target := by
    intro z hz
    rw [geom.target_eq]
    have hzle : ‖z‖ ≤ geom.truncationRadius l := by simpa using hz.1
    have hzge : r ≤ ‖z‖ := by simpa using hz.2
    refine ⟨?_, ?_⟩
    · simpa using hzle.trans_lt (geom.truncationRadius_lt l)
    · simp only [mem_singleton_iff]
      intro hz0
      simp [hz0] at hzge
      linarith
  have hK : IsCompact (truncatedCore p geom.truncationRadius ∪ (p l).symm '' A) :=
    geom.truncatedCore_compact.union (hA.image_of_continuousOn ((p l).continuousOn_symm.mono hAt))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨C, ?_⟩
  intro z hz hrz
  have hzt : z ∈ (p l).target := by simpa [geom.target_eq] using hz
  have hsource := (p l).map_target hzt
  have hmem : (p l).symm z ∈ truncatedCore p geom.truncationRadius ∪ (p l).symm '' A := by
    by_cases hle : geom.truncationRadius l ≤ ‖z‖
    · left
      intro k hk
      by_cases hkl : k = l
      · subst k
        simpa only [(p l).right_inv hzt] using hle
      · exact False.elim (Set.disjoint_left.mp (geom.source_disjoint hkl) hk hsource)
    · right
      refine ⟨z, ⟨?_, ?_⟩, rfl⟩
      · simpa using (le_of_lt (lt_of_not_ge hle))
      · simpa using hrz
  simpa only [Real.norm_eq_abs] using hC _ hmem

/-- Changing the admissibility radius preserves the same principal vector. -/
theorem hasCoefficients_iff (geom : StandingEndGeometry p R)
    (order : J → ℕ) (r : J → ℝ) (hr : ∀ l, 0 < r l) (hrR : ∀ l, r l ≤ R l)
    {u : M → ℝ} (hu : Continuous u) (c : Coefficients J order) :
    HasCoefficients order r (chartReadings p u) c ↔
      HasCoefficients order R (chartReadings p u) c := by
  constructor
  · intro hc l
    obtain ⟨B, hB⟩ := hc l
    obtain ⟨C, hC⟩ := outerReading_bounded geom hu l (hr l)
    let A : Set ℂ := closedBall 0 (R l) \ ball 0 (r l)
    have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
    have hcont : ContinuousOn (principalPart (order l) (c l)) A := by
      intro z hz
      apply (contDiffAt_principalPart_top (order l) (c l) ?_).continuousAt.continuousWithinAt
      intro hz0
      have hzge : r l ≤ ‖z‖ := by simpa using hz.2
      simp [hz0] at hzge
      linarith [hr l]
    obtain ⟨D, hD⟩ := hA.exists_bound_of_continuousOn hcont
    refine ⟨max B (C + D), ?_⟩
    intro z hz
    by_cases hzr : ‖z‖ < r l
    · exact (hB z ⟨by simpa using hzr, hz.2⟩).trans (le_max_left _ _)
    · have hrz := le_of_not_gt hzr
      have hzA : z ∈ A := ⟨by simpa using (mem_ball_zero_iff.mp hz.1).le, by simpa using hrz⟩
      have hDz : |principalPart (order l) (c l) z| ≤ D := by
        simpa only [Real.norm_eq_abs] using hD z hzA
      exact (abs_sub _ _).trans ((add_le_add (hC z hz hrz) hDz).trans (le_max_right _ _))
  · intro hc l
    obtain ⟨B, hB⟩ := hc l
    exact ⟨B, fun z hz ↦ hB z ⟨ball_subset_ball (hrR l) hz.1, hz.2⟩⟩

/-- The actual harmonic submodule is unchanged when admissibility is tested
on the smaller disks. In particular r_l = R_l/2 is exactly the paper's carrier. -/
theorem paperHarmonicSpace_eq (geom : StandingEndGeometry p R)
    (order : J → ℕ) (r : J → ℝ) (hr : ∀ l, 0 < r l) (hrR : ∀ l, r l ≤ R l)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    paperHarmonicSpace (𝓡∂ 2) order r p g = paperHarmonicSpace (𝓡∂ 2) order R p g := by
  ext u
  rw [mem_paperHarmonicSpace_iff, mem_paperHarmonicSpace_iff]
  constructor
  · rintro ⟨hs, hh, c, hc⟩
    exact ⟨hs, hh, c, (hasCoefficients_iff geom order r hr hrR hs.continuous c).mp hc⟩
  · rintro ⟨hs, hh, c, hc⟩
    exact ⟨hs, hh, c, (hasCoefficients_iff geom order r hr hrR hs.continuous c).mpr hc⟩

/-- The canonical coefficient vector is independent of the chosen test radius. -/
theorem globalCoefficientMap_eq (geom : StandingEndGeometry p R)
    (order : J → ℕ) (r : J → ℝ) (hr : ∀ l, 0 < r l) (hrR : ∀ l, r l ≤ R l)
    {u : M → ℝ} (hu : Continuous u)
    (hur : u ∈ globalAdmissibleSubmodule order r p)
    (huR : u ∈ globalAdmissibleSubmodule order R p) :
    globalCoefficientMap order r hr p ⟨u, hur⟩ =
      globalCoefficientMap order R geom.radius_pos p ⟨u, huR⟩ := by
  apply coefficients_unique order R geom.radius_pos
  · exact (hasCoefficients_iff geom order r hr hrR hu _).mp
      (globalCoefficientMap_hasCoefficients order r hr p ⟨u, hur⟩)
  · exact globalCoefficientMap_hasCoefficients order R geom.radius_pos p ⟨u, huR⟩

/-- The literal zero-boundary kernel also does not depend on the test radius. -/
theorem paperZeroBoundaryKernel_eq (geom : StandingEndGeometry p R)
    (order : J → ℕ) (r : J → ℝ) (hr : ∀ l, 0 < r l) (hrR : ∀ l, r l ≤ R l)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    paperZeroBoundaryKernel (𝓡∂ 2) order r p g =
      paperZeroBoundaryKernel (𝓡∂ 2) order R p g := by
  change paperHarmonicSpace (𝓡∂ 2) order r p g ⊓ LinearMap.ker (boundaryRestriction (𝓡∂ 2)) =
    paperHarmonicSpace (𝓡∂ 2) order R p g ⊓ LinearMap.ker (boundaryRestriction (𝓡∂ 2))
  rw [paperHarmonicSpace_eq geom order r hr hrR g]

end SteklovLean.ConformalAdmissibilityRadius

/-- info: 'SteklovLean.ConformalAdmissibilityRadius.paperHarmonicSpace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAdmissibilityRadius.paperHarmonicSpace_eq

/-- info: 'SteklovLean.ConformalAdmissibilityRadius.globalCoefficientMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAdmissibilityRadius.globalCoefficientMap_eq
