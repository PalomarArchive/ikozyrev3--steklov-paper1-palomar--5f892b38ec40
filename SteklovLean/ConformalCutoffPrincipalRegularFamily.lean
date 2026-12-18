module

public import SteklovLean.ConformalCutoffPrincipalEnergyFamily
public import SteklovLean.ConformalCutoffPrincipalLocalClassical
public import SteklovLean.ConformalCutoffPrincipalModelTransport
public import SteklovLean.ConformalFilledContinuousPunctureBound
public import SteklovLean.ConformalPoissonBoundarySmooth

@[expose] public section

/-!
# The literal linear family of interior-regular conformal corrections

The energy construction gives a literal linear family of continuous
zero-boundary representatives.  The model-transport bridge attaches each
representative to the standard-model weak equation.  Interior elliptic
regularity and full support then identify the canonical representative with
the smooth one pointwise.  The load vanishes near the physical boundary,
so the zero-trace boundary bootstrap proves smoothness there as well.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ConformalCutoffPrincipalRegularFamily

open ConformalCutoffPrincipalEnergyFamily
open ConformalCutoffPrincipalFamily
open ConformalCutoffPrincipalLoad
open ConformalCutoffPrincipalModelTransport
open ConformalCutoffPrincipalPoisson
open ConformalFilledContinuousPunctureBound
open ConformalGlobalAdmissibleSpace
open ConformalPaperF1
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing
open FullChartAffineWeakJet
open RiemannianCoordinateLaplacian

private theorem trans_refl_eq :
    (𝓡∂ 2).transContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) =
        (𝓡∂ 2) := by
  apply ModelWithCorners.ext
  · funext x
    rfl
  · funext x
    rfl
  · rw [ModelWithCorners.source_eq, ModelWithCorners.source_eq]
  · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq,
      ModelWithCorners.transContinuousLinearEquiv_range]
    simp

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Regularity, exact coefficients, and interior harmonicity of one corrected
family member, including smoothness at the physical boundary. -/
structure ValueRegularity
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (c : Coefficients J order)
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))]
    (v : Filling (M := M) (J := J) → ℝ) : Prop where
  continuous : Continuous v
  zero_boundary : ∀ x ∈ (𝓡∂ 2).boundary
    (Filling (M := M) (J := J)), v x = 0
  smooth_filled_interior : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v
    ((𝓡∂ 2).interior (Filling (M := M) (J := J)))
  hasCoefficients : HasCoefficients order R
    (chartReadings p (fun q ↦
      v (ofOriginal q) + cutoffPrincipal order p data c q)) c
  smooth_original_interior : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
    (fun q ↦ v (ofOriginal q) + cutoffPrincipal order p data c q)
    ((𝓡∂ 2).interior M)
  smooth_original_boundary : ∀ q ∈ (𝓡∂ 2).boundary M,
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ v (ofOriginal x) + cutoffPrincipal order p data c x) q
  harmonic_original_interior : ∀ q : M, (𝓡∂ 2).IsInteriorPoint q →
    intrinsicLaplacianOf (𝓡∂ 2) g
      (fun x ↦ v (ofOriginal x) + cutoffPrincipal order p data c x) q = 0

/-- A literal linear correction family with its complete interior package. -/
structure Data
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    [TopologicalSpace (Filling (M := M) (J := J))]
    [ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J))]
    [IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J))] where
  raw : Coefficients J order →ₗ[ℝ]
    (Filling (M := M) (J := J) → ℝ)
  regular : ∀ c, ValueRegularity order p R data g c (raw c)

/-- The cutoff-Poisson construction produces one literal linear family with
exact coefficients, pointwise zero boundary values, compactified-interior
smoothness, physical-boundary smoothness, and original-interior harmonicity. -/
theorem exists_linear_interior_regular_corrected_family
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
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
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hr : ∀ l, 0 < r l) :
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
    Nonempty (Data order p R data (metricAtOne g)) := by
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
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ghat1 := metricAtOne ghat
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let ghatI : ContMDiffRiemannianMetric I 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) := by
    dsimp only [I]
    rw [trans_refl_eq]
    exact ghat1
  have hghat : HEq ghatI ghat1 := by
    dsimp only [ghatI, I]
    apply eqRec_heq_self
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
  have henergy :=
    exists_native_energy_weak_zeroDirichlet_correction_family
      order p R r ρ geom hp hpInv hcomponent g μ hconformal hμ data
  dsimp only at henergy
  obtain ⟨_W, _hW, _hfamily, F, hF⟩ := henergy
  refine ⟨{ raw := F, regular := ?_ }⟩
  intro c
  obtain ⟨hFc, _hFzero, f, G, hsol, hfF⟩ := hF c
  obtain ⟨G₀, hsol₀, hfF₀⟩ :=
    transport_to_standard_with_ae_from_metric I trans_refl_eq ghatI ghat1 hghat e
      (filledCutoffLoad g order p μ data c) f (F c) G hsol.1 hfF
  change IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
    (filledCutoffLoad g order p μ data c) f G₀ at hsol₀
  obtain ⟨fSmooth, hfSmoothContinuous, hfSmoothInterior, hffSmooth,
      hfSmoothZero, _hlocal, hcorrected⟩ :=
    _root_.SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_interior_representative_with_harmonic_corrected_germs
      order p R r ρ geom hp hpInv g μ hconformal hμ data c f G₀ hsol₀
  let dA : Measure (Filling (M := M) (J := J)) :=
    Pointwise.riemannianMeasure (𝓡∂ 2)
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := Filling (M := M) (J := J)) (𝓡∂ 2)
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hEq : F c = fSmooth := by
    have hpoint : EqOn (F c) fSmooth
        (Set.univ : Set (Filling (M := M) (J := J))) :=
      dA.eqOn_open_of_ae_eq
        (ae_restrict_of_ae (hfF₀.symm.trans hffSmooth))
        isOpen_univ hFc.continuousOn hfSmoothContinuous.continuousOn
    funext x
    exact hpoint (mem_univ x)
  have hcoeff := hasCoefficients_continuous_filled_add_cutoffPrincipal
    order p geom.target_eq geom.source_disjoint data hr (F c) hFc c
  rw [← hEq] at hfSmoothInterior hfSmoothZero hcorrected
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := Filling (M := M) (J := J)) (𝓡∂ 2)
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hload : MemLp (filledCutoffLoad g order p μ data c) 2 dA := by
    apply (contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
      hμ data c).continuous.memLp_of_hasCompactSupport
    exact HasCompactSupport.intro isCompact_univ (by simp)
  have hboundary : ∀ q ∈ (𝓡∂ 2).boundary M,
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ F c (ofOriginal x) + cutoffPrincipal order p data c x) q := by
    intro q hq
    have hqFilled : ofOriginal q ∈
        (𝓡∂ 2).boundary (Filling (M := M) (J := J)) :=
      (FinitePunctureBoundary.ofOriginal_isBoundaryPoint_iff p R geom.radius_pos
        geom.target_eq geom.source_disjoint hp hpInv q).2 hq
    have hzero := filledCutoffLoad_eventuallyEq_zero_at_boundary
      order p geom (fun l ↦ (hp l).of_le (by simp)) g μ data c hq
    have hsmooth := ConformalPoissonBoundarySmooth.contMDiffAt_of_zero_load_germ
      (𝓡∂ 2) e trans_refl_eq ghat (filledCutoffLoad g order p μ data c)
      (ofOriginal q) hqFilled hzero f G₀ hsol₀ hload (F c) hFc hfF₀
    have hcorrAt : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (fun x : M ↦ F c (ofOriginal x)) q :=
      hsmooth.comp q
        ((FinitePunctureSmoothEmbedding.contMDiff_ofOriginal
          p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv).of_le
            (by simp)).contMDiffAt
    exact hcorrAt.add (contMDiff_cutoffPrincipal order p geom
      (fun l ↦ (hp l).of_le (by simp)) data c).contMDiffAt
  exact {
    continuous := hFc
    zero_boundary := hfSmoothZero
    smooth_filled_interior := hfSmoothInterior
    hasCoefficients := hcoeff
    smooth_original_interior := hcorrected.1
    smooth_original_boundary := hboundary
    harmonic_original_interior := hcorrected.2 }

end SteklovLean.ConformalCutoffPrincipalRegularFamily

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalRegularFamily.exists_linear_interior_regular_corrected_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalRegularFamily.exists_linear_interior_regular_corrected_family

end AxiomCheck
