module

public import SteklovLean.ConformalBoundedDirichletOperator

@[expose] public section

/-! # Every bounded harmonic field is the restriction of a compact harmonic field -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundedFilledLift
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalBoundedDirichletOperator ConformalDirichletModelTransport
open FinitePunctureSmoothScalarTransport RiemannianCoordinateLaplacian
open ConformalSmoothBoundaryExtension
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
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
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))

/-- For every constructed cutoff metric, every actual bounded harmonic
field has a smooth harmonic extension to that same compact filling. The proof
uses the constructed compact solver and proved uniqueness on the original
surface; neither a filled extension nor its compatibility is assumed. -/
theorem exists_filled_lift
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (u : boundedHarmonicSpace (metricAtOne g)) :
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
  ∃ w : Filling (M := M) (J := J) → ℝ,
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w ∧
    (∀ x, intrinsicLaplacianOf (𝓡∂ 2)
      (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) w x = 0) ∧
    ∀ q, w (ofOriginal q) = u.1 q := by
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
  let Fhat : Filling (M := M) (J := J) → ℝ := Sum.elim u.1 (fun _ ↦ 0)
  have hFgerm : ∀ x ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)),
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Fhat x := by
    rw [FinitePunctureBoundary.boundary_filling_eq_image p R geom.radius_pos
      geom.target_eq geom.source_disjoint hp hpInv]
    rintro _ ⟨q, _hq, rfl⟩
    exact contMDiffAt_extend_at_ofOriginal p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv u.1 u.property.1.1 q
  obtain ⟨w, hw, hwHarm, hwBoundary, B, hB⟩ :=
    exists_bounded_solution_of_boundary_germs
      (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm ghat
      (geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent) Fhat hFgerm
  let v : M → ℝ := w ∘ ofOriginal
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v :=
    hw.comp (contMDiff_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv)
  have hvInterior : ∀ q ∈ (𝓡∂ 2).interior M,
      intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) v q = 0 := by
    intro q hq
    have heq := FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data w v
      (hw.of_le (by simp)) (hv.of_le (by simp)) (fun _ ↦ rfl) q hq
    have hcompact : intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ r ρ data) v q = 0 :=
      heq.symm.trans (hwHarm (ofOriginal q))
    exact (intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open_all
      p R geom hp hpInv g μ hconformal hμ r ρ data isOpen_univ v
      (hv.of_le (by simp)).contMDiffOn (mem_univ q)).mp hcompact
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hvHarm := ConformalBoundarySmoothReduction.intrinsicLaplacianOf_eq_zero_of_interior
    (𝓡∂ 2) (metricAtOne g) b.addHaar b (hv.of_le (by simp)) hvInterior
  let vH : boundedHarmonicSpace (metricAtOne g) :=
    ⟨v, ⟨hv, hvHarm⟩, B, fun q ↦ hB (ofOriginal q)⟩
  have heq : vH = u := by
    apply (trace_bijective p R geom hp hpInv hcomponent g μ hconformal hμ hμpos).1
    apply Subtype.ext
    funext q
    exact hwBoundary ((FinitePunctureBoundary.ofOriginal_isBoundaryPoint_iff p R
      geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv q.1).2 q.2)
  exact ⟨w, hw, hwHarm, fun q ↦ congrArg (fun a : boundedHarmonicSpace (metricAtOne g) ↦ a.1 q) heq⟩

end SteklovLean.ConformalBoundedFilledLift

/-- info: 'SteklovLean.ConformalBoundedFilledLift.exists_filled_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedFilledLift.exists_filled_lift
