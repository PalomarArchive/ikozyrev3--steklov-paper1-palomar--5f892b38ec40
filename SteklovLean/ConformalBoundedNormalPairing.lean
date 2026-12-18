module

public import SteklovLean.FinitePuncturePhysicalBoundaryMeasure
public import SteklovLean.ConformalBoundedFilledLift
public import SteklovLean.ConformalCompactNormalPairing

@[expose] public section

/-! # Reciprocity and positivity of actual bounded harmonic functions -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundedNormalPairing
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalNormalDerivativeFormula ConformalSmoothNormalTrace FullChartAffineWeakJet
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

open ConformalBoundaryChartMeasure ConformalDirichletModelTransport
open FullChartBoundaryParameter FinitePunctureChartedSpace

open FinitePunctureBoundary

open ConformalBoundedDirichletOperator ConformalSmoothNormalTrace

include hp hpInv hconformal hμ

/-- The true boundary pairing of bounded smooth harmonic functions is
integrable and symmetric, and its quadratic form is nonnegative. All cutoff,
filling, compact-solution and measure-transport data are constructed internally. -/
theorem pairing_properties
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (u v : boundedHarmonicSpace (metricAtOne g)) :
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let normal := normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) g
  Integrable (fun q ↦ normal u.1 q * v.1 q) ν ∧
    (∫ q, normal u.1 q * v.1 q ∂ν) = (∫ q, normal v.1 q * u.1 q ∂ν) ∧
    0 ≤ ∫ q, normal u.1 q * u.1 q ∂ν := by
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let e := ContinuousLinearEquiv.refl ℝ Model2
  let normal := normalDerivativeRaw (𝓡∂ 2) e g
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
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let νhat := ConformalBoundaryMeasure.measure (metricAtOne ghat) hhatb
  let nhat := normalDerivativeRaw (𝓡∂ 2) e ghat
  let incl : M → Filling (M := M) (J := J) := ofOriginal
  have hi : MeasurableEmbedding incl :=
    (isOpenEmbedding_ofOriginal p R geom.radius_pos geom.target_eq).measurableEmbedding
  have hmap : Measure.map incl ν = νhat :=
    FinitePuncturePhysicalBoundaryMeasure.boundaryMeasure_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data
  obtain ⟨U, hU, hLU, hUold⟩ := ConformalBoundedFilledLift.exists_filled_lift
    p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos u
  obtain ⟨V, hV, hLV, hVold⟩ := ConformalBoundedFilledLift.exists_filled_lift
    p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos v
  have hUcomp : U ∘ incl = u.1 := funext hUold
  have hVcomp : V ∘ incl = v.1 := funext hVold
  have hnU (q : M) (hq : q ∈ (𝓡∂ 2).boundary M) : nhat U (incl q) = normal u.1 q := by
    have h := FinitePuncturePhysicalConormal.normalDerivative_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data U hU q hq
    change nhat U (incl q) = normal (U ∘ incl) q at h
    rwa [hUcomp] at h
  have hnV (q : M) (hq : q ∈ (𝓡∂ 2).boundary M) : nhat V (incl q) = normal v.1 q := by
    have h := FinitePuncturePhysicalConormal.normalDerivative_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data V hV q hq
    change nhat V (incl q) = normal (V ∘ incl) q at h
    rwa [hVcomp] at h
  have hmem : ∀ᵐ q ∂ν, q ∈ (𝓡∂ 2).boundary M :=
    ConformalBoundaryMeasure.ae_mem_boundary (metricAtOne g) hb
  have heUV : (fun q ↦ nhat U (incl q) * V (incl q)) =ᵐ[ν]
      (fun q ↦ normal u.1 q * v.1 q) := by
    filter_upwards [hmem] with q hq
    rw [hnU q hq, hVold]
  have heVU : (fun q ↦ nhat V (incl q) * U (incl q)) =ᵐ[ν]
      (fun q ↦ normal v.1 q * u.1 q) := by
    filter_upwards [hmem] with q hq
    rw [hnV q hq, hUold]
  have heUU : (fun q ↦ nhat U (incl q) * U (incl q)) =ᵐ[ν]
      (fun q ↦ normal u.1 q * u.1 q) := by
    filter_upwards [hmem] with q hq
    rw [hnU q hq, hUold]
  have hUV : (∫ q, nhat U q * V q ∂νhat) = ∫ q, normal u.1 q * v.1 q ∂ν := by
    rw [← hmap, hi.integral_map]
    exact integral_congr_ae heUV
  have hVU : (∫ q, nhat V q * U q ∂νhat) = ∫ q, normal v.1 q * u.1 q ∂ν := by
    rw [← hmap, hi.integral_map]
    exact integral_congr_ae heVU
  have hUU : (∫ q, nhat U q * U q ∂νhat) = ∫ q, normal u.1 q * u.1 q ∂ν := by
    rw [← hmap, hi.integral_map]
    exact integral_congr_ae heUU
  have hInt : Integrable (fun q ↦ nhat U q * V q) νhat :=
    ConformalCompactNormalPairing.integrable_pair (𝓡∂ 2) e trans_refl_eq.symm ghat hU hV hLU
  have hSym : (∫ q, nhat U q * V q ∂νhat) = ∫ q, nhat V q * U q ∂νhat :=
    ConformalCompactNormalPairing.reciprocity (𝓡∂ 2) e trans_refl_eq.symm ghat hU hV hLU hLV
  have hPos : 0 ≤ ∫ q, nhat U q * U q ∂νhat :=
    ConformalCompactNormalPairing.nonneg (𝓡∂ 2) e trans_refl_eq.symm ghat hU hLU
  change Integrable (fun q ↦ normal u.1 q * v.1 q) ν ∧
    (∫ q, normal u.1 q * v.1 q ∂ν) = (∫ q, normal v.1 q * u.1 q ∂ν) ∧
    0 ≤ ∫ q, normal u.1 q * u.1 q ∂ν
  refine ⟨?_, hUV.symm.trans (hSym.trans hVU), hUU ▸ hPos⟩
  rw [← hmap] at hInt
  exact (hInt.comp_aemeasurable hi.measurable.aemeasurable).congr heUV

end SteklovLean.ConformalBoundedNormalPairing

/-- info: 'SteklovLean.ConformalBoundedNormalPairing.pairing_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundedNormalPairing.pairing_properties
