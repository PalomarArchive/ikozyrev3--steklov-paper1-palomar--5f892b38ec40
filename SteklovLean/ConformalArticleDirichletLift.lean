module

public import SteklovLean.ConformalDirichletModelTransport
public import SteklovLean.FinitePunctureSmoothScalarTransport
public import SteklovLean.ConformalArticleCorrectedModes
public import SteklovLean.FinitePunctureOldChartHarmonicity
public import SteklovLean.FinitePunctureBoundaryConformalHarmonicity

@[expose] public section

/-! # The bounded Dirichlet lift on the original conformal surface

Construct the compact Dirichlet solution for the actual filled metric and
restrict it to the original surface. Literal smoothness, harmonicity,
boundary values, boundedness, and zero principal coefficients are all proved.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Bundle Manifold Metric Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalArticleDirichletLift

open ConformalSmoothBoundaryExtension ConformalSmoothHarmonicSpace
open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData ConformalVariableOrderPunctureAdmissibility
open ConformalFilledContinuousPunctureBound ConformalPaperF1
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalHarmonicity FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding
open RiemannianCoordinateLaplacian

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Global boundedness gives zero principal coefficients in every end
chart, independently of harmonicity. -/
theorem hasCoefficients_zero_of_bounded
    (order : J → ℕ) (R : J → ℝ) (p : J → OpenPartialHomeomorph M ℂ)
    (u : M → ℝ) (hu : ∃ C : ℝ, ∀ q, |u q| ≤ C) :
    HasCoefficients order R (chartReadings p u) 0 := by
  obtain ⟨C, hC⟩ := hu
  intro l
  refine ⟨C, ?_⟩
  intro z _hz
  simpa [chartReadings_apply, HigherOrderPuncturePrincipalParts.principalPart] using hC ((p l).symm z)

/-- The bounded smooth Dirichlet lift into the literal paper harmonic space,
constructed from smooth punctured-end geometry and smooth boundary readings.
No compactification, cutoff, solution, or regularity conclusion is an input. -/
theorem exists_bounded_lift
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
    (f : M → ℝ)
    (hf : IsSmoothBoundaryData (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) f) :
    ∃ u : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
      EqOn (u : M → ℝ) f ((𝓡∂ 2).boundary M) ∧
      HasCoefficients order R (chartReadings p (u : M → ℝ)) 0 ∧
      ∃ C : ℝ, ∀ q, |(u : M → ℝ) q| ≤ C := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  obtain ⟨F, hF, hFboundary⟩ := ConformalDirichletModelTransport.exists_smooth_extension
    (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    ConformalDirichletModelTransport.trans_refl_eq.symm hf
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
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let Fhat : Filling (M := M) (J := J) → ℝ := Sum.elim F (fun _ ↦ 0)
  have hFgerm : ∀ x ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)),
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Fhat x := by
    rw [FinitePunctureBoundary.boundary_filling_eq_image p R geom.radius_pos
      geom.target_eq geom.source_disjoint hp hpInv]
    rintro _ ⟨q, _hq, rfl⟩
    exact FinitePunctureSmoothScalarTransport.contMDiffAt_extend_at_ofOriginal
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv F hF q
  obtain ⟨w, hw, hwHarm, hwBoundary, C, hC⟩ :=
    ConformalDirichletModelTransport.exists_bounded_solution_of_boundary_germs
      (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      ConformalDirichletModelTransport.trans_refl_eq.symm ghat
      (geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent) Fhat hFgerm
  let u : M → ℝ := fun q ↦ w (ofOriginal q)
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u :=
    hw.comp (contMDiff_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv)
  have hcoeff : HasCoefficients order R (chartReadings p u) 0 :=
    hasCoefficients_zero_of_continuous_filled order R p w hw.continuous
  have huBoundary : EqOn u f ((𝓡∂ 2).boundary M) := by
    intro q hq
    have hb := (FinitePunctureBoundary.ofOriginal_isBoundaryPoint_iff p R
      geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv q).2 hq
    exact (hwBoundary hb).trans (hFboundary hq)
  have huInterior : ∀ q ∈ (𝓡∂ 2).interior M,
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q = 0 := by
    intro q hq
    have heq := FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data w u
      (hw.of_le (by simp)) (hu.of_le (by simp)) (fun _ ↦ rfl) q hq
    have hcompact : intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ r ρ data) u q = 0 :=
      heq.symm.trans (hwHarm (ofOriginal q))
    exact (intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open_all
      p R geom hp hpInv g μ hconformal hμ r ρ data isOpen_univ u
      (hu.of_le (by simp)).contMDiffOn (mem_univ q)).mp hcompact
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have huHarm := ConformalBoundarySmoothReduction.intrinsicLaplacianOf_eq_zero_of_interior
    (𝓡∂ 2) (metricAtOne g) b.addHaar b (hu.of_le (by simp)) huInterior
  refine ⟨⟨u, (mem_paperHarmonicSpace_iff (𝓡∂ 2) order R p (metricAtOne g) u).mpr
    ⟨hu, huHarm, 0, hcoeff⟩⟩, huBoundary, hcoeff, C, ?_⟩
  intro q
  exact hC (ofOriginal q)

end SteklovLean.ConformalArticleDirichletLift

/-- info: 'SteklovLean.ConformalArticleDirichletLift.exists_bounded_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleDirichletLift.exists_bounded_lift
