module

public import SteklovLean.ConformalCutoffPrincipalPoisson
public import SteklovLean.RiemannianPairLocalClassicalAssembly

@[expose] public section

/-!
# Local smooth cancellation for the conformal cutoff principal family

The compact weak Poisson correction is converted, near every old interior
point, into a genuine smooth divergence solution after addition of a local
filled representative of the cutoff principal germ.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set Topology
open scoped Bundle ContDiff Manifold Topology BigOperators

namespace SteklovLean.ConformalCutoffPrincipalLocalClassical

open BoundaryInteriorAtlas
open ConformalCutoffPrincipalFamily ConformalCutoffPrincipalLoad
  ConformalCutoffPrincipalPoisson
open ConformalGlobalAdmissibleSpace ConformalPaperF1
open ConformalSmoothHarmonicSpace ConformalVariableOrderAsymptoticData
open FinitePunctureBoundary FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry FinitePunctureTopology
open FinitePunctureValueGluing HigherOrderPuncturePrincipalParts
open FullChartAffineWeakJet
open VariableEllipticSourceCancellation VariableEllipticWeakDivergence

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
    (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ 2) 1
    (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]

/-- A smooth interior correction and a global `C²` principal germ admit one
global `C²` corrected representative with zero intrinsic Laplacian at the
selected point, provided their literal pair-coordinate germ satisfies the
classical cancellation equation. -/
theorem exists_global_c2_corrected_germ_laplacian_zero
    (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (q c : X) (hq : (𝓡∂ 2).IsInteriorPoint q)
    (hqSource : q ∈ (extChartAt (𝓡∂ 2) c).source)
    (rSmooth principal : X → ℝ)
    (hrSmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ rSmooth
      ((𝓡∂ 2).interior X))
    (hprincipal : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 principal)
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} {ζ : ℝ × ℝ → ℝ}
    (hyChart : (BasisPairJacobian.toPair b).symm
        (BasisPairJacobian.toPair b (extChartAt (𝓡∂ 2) c q)) ∈
      ClosableManifold.chartU (𝓡∂ 2) c)
    (hθone : θ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm
      (BasisPairJacobian.toPair b (extChartAt (𝓡∂ 2) c q)))] 1)
    (hζone : ζ =ᶠ[𝓝 (BasisPairJacobian.toPair b
      (extChartAt (𝓡∂ 2) c q))] 1)
    (hdiv :
      let principalPair := RiemannianPairSmoothScalarExtension.scalar
        (𝓡∂ 2) b c θ principal
      let a := RiemannianPairSmoothFluxExtension.coefficient
        (𝓡∂ 2) b c ζ
      let y := BasisPairJacobian.toPair b (extChartAt (𝓡∂ 2) c q)
      ∑ i, fderiv ℝ (flux a (classicalFirst (Basis.finTwoProd ℝ)
        (fun z ↦ rSmooth ((extChartAt (𝓡∂ 2) c).symm
          ((BasisPairJacobian.toPair b).symm z)) + principalPair z)) i)
            y (Basis.finTwoProd ℝ i) = 0) :
    ∃ F : X → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
      F =ᶠ[𝓝 q] (rSmooth + principal) ∧
      RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) F q = 0 := by
  obtain ⟨corr, hcorr, hcorrEq⟩ :=
    FinitePunctureConformalHarmonicity.exists_global_contMDiff_two_eventuallyEq
      (ModelWithCorners.isOpen_interior (I := (𝓡∂ 2))
        (n := (∞ : WithTop ℕ∞)) (by simp))
      (hrSmooth.of_le (by simp)) hq
  let F : X → ℝ := corr + principal
  have hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F := hcorr.add hprincipal
  let L := BasisPairJacobian.toPair b
  let y := L (extChartAt (𝓡∂ 2) c q)
  let principalPair := RiemannianPairSmoothScalarExtension.scalar
    (𝓡∂ 2) b c θ principal
  let s : ℝ × ℝ → ℝ := fun z ↦
    rSmooth ((extChartAt (𝓡∂ 2) c).symm (L.symm z)) + principalPair z
  have hcorrPair :=
    RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair_at
      (𝓡∂ 2) b hqSource hcorrEq
  have hprincipalPair :=
    RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
      (𝓡∂ 2) b c (u := principal) hθone
  have hFPair := RiemannianPairSmoothScalarExtension.scalar_eventuallyEq
    (𝓡∂ 2) b c (u := F) hθone
  have hs : s =ᶠ[𝓝 y]
      RiemannianPairSmoothScalarExtension.scalar (𝓡∂ 2) b c θ F := by
    filter_upwards [hcorrPair, hprincipalPair, hFPair] with z hc hp htotal
    dsimp only [s, F, y, L, principalPair, Function.comp_apply]
      at hc hp htotal ⊢
    rw [← hc, hp, htotal]
    rfl
  have hlap :=
    RiemannianPairLocalClassicalAssembly.laplacianField_eq_zero_of_pair_germ_cancellation
      (𝓡∂ 2) b c hF hyChart hθone hζone hs hdiv
  have hyq : (extChartAt (𝓡∂ 2) c).symm (L.symm y) = q := by
    dsimp only [L, y]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt (𝓡∂ 2) c).left_inv hqSource
  rw [hyq] at hlap
  refine ⟨F, hF, ?_, hlap⟩
  filter_upwards [hcorrEq] with x hx
  simp only [F, Pi.add_apply, hx]

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- A retained compact weak solution for the concrete cutoff load has a
smooth representative satisfying the classical homogeneous divergence
equation after addition of the cutoff principal germ, locally around every
old interior point. -/
theorem IsWeakZeroDirichletSolutionFor.exists_local_classical_cancellation_at_ofOriginal
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order) (q : M)
    (hq : (𝓡∂ 2).IsInteriorPoint q) :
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
    ∀ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ x : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G →
      ∃ (D : CountableChartCover
          (M := Filling (M := M) (J := J)) (𝓡∂ 2))
        (principal : Filling (M := M) (J := J) → ℝ)
        (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ζ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 principal ∧
        (fun y : M ↦ principal (ofOriginal y)) =ᶠ[𝓝 q]
          cutoffPrincipal order p data coeff ∧
        IsOpen U ∧
        BasisPairJacobian.toPair (halfSpaceBasis e)
          (extChartAt (𝓡∂ 2) (D.centres n) (ofOriginal q)) ∈ U ∧
        ofOriginal q ∈ (extChartAt (𝓡∂ 2) (D.centres n)).source ∧
        U ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) ''
          ClosableManifold.chartU (𝓡∂ 2) (D.centres n) ∧
        (BasisPairJacobian.toPair (halfSpaceBasis e)).symm
            (BasisPairJacobian.toPair (halfSpaceBasis e)
              (extChartAt (𝓡∂ 2) (D.centres n) (ofOriginal q))) ∈
          ClosableManifold.chartU (𝓡∂ 2) (D.centres n) ∧
        θ =ᶠ[𝓝 ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm
          (BasisPairJacobian.toPair (halfSpaceBasis e)
            (extChartAt (𝓡∂ 2) (D.centres n) (ofOriginal q))))] 1 ∧
        ζ =ᶠ[𝓝 (BasisPairJacobian.toPair (halfSpaceBasis e)
          (extChartAt (𝓡∂ 2) (D.centres n) (ofOriginal q)))] 1 ∧
        ContDiffOn ℝ ∞ v U ∧
        (fun y ↦ f ((extChartAt (𝓡∂ 2) (D.centres n)).symm
          ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y)))
            =ᵐ[volume.restrict U] v ∧
        (let principalPair := RiemannianPairSmoothScalarExtension.scalar
            (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) θ principal
          let a := RiemannianPairSmoothFluxExtension.coefficient
            (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) ζ
          ∀ x ∈ U, ∑ i, fderiv ℝ
            (flux a (classicalFirst (Basis.finTwoProd ℝ)
              (fun y ↦ v y + principalPair y)) i) x
                (Basis.finTwoProd ℝ i) = 0) ∧
        (∀ rSmooth : Filling (M := M) (J := J) → ℝ,
          ContinuousOn rSmooth
            ((𝓡∂ 2).interior (Filling (M := M) (J := J))) →
          f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2)
            (halfSpaceBasis e).addHaar (halfSpaceBasis e)] rSmooth →
          let principalPair := RiemannianPairSmoothScalarExtension.scalar
            (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) θ principal
          let a := RiemannianPairSmoothFluxExtension.coefficient
            (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) ζ
          ContDiffOn ℝ ∞
              (fun y ↦ rSmooth
                ((extChartAt (𝓡∂ 2) (D.centres n)).symm
                  ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y))) U ∧
            ∀ x ∈ U, ∑ i, fderiv ℝ
              (flux a (classicalFirst (Basis.finTwoProd ℝ)
                (fun y ↦ rSmooth
                  ((extChartAt (𝓡∂ 2) (D.centres n)).symm
                    ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y)) +
                      principalPair y)) i) x (Basis.finTwoProd ℝ i) = 0) ∧
        ∀ rSmooth : Filling (M := M) (J := J) → ℝ,
          ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ rSmooth
            ((𝓡∂ 2).interior (Filling (M := M) (J := J))) →
          f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2)
            (halfSpaceBasis e).addHaar (halfSpaceBasis e)] rSmooth →
          ∃ F : Filling (M := M) (J := J) → ℝ,
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
            F =ᶠ[𝓝 (ofOriginal q)] (rSmooth + principal) ∧
            RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) F
              (ofOriginal q) = 0 := by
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
  dsimp only
  intro f G hsol
  let b := halfSpaceBasis e
  let dA : Measure (Filling (M := M) (J := J)) :=
    Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := Filling (M := M) (J := J)) (𝓡∂ 2) b.addHaar b
  have hloadSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (filledCutoffLoad g order p μ data coeff) :=
    contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
      hμ data coeff
  have hloadLp : MemLp (filledCutoffLoad g order p μ data coeff) 2 dA := by
    apply hloadSmooth.continuous.memLp_of_hasCompactSupport
    exact HasCompactSupport.intro isCompact_univ (by simp)
  obtain ⟨D, u, hfn, _hgrad, Hweak⟩ :=
    hsol.exists_compatible_equation_carrier (𝓡∂ 2) e hloadLp
  obtain ⟨principal, hprincipal, hprincipalGerm, hloadIntrinsic⟩ :=
    exists_filled_cutoffPrincipal_laplacian_eventuallyEq
      order p R r ρ geom hp hpInv g μ hconformal hμ data coeff q hq
  have hloadPrincipal : filledCutoffLoad g order p μ data coeff
      =ᶠ[𝓝 (ofOriginal q)]
        RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) principal :=
    hloadIntrinsic.mono fun x hx ↦ hx.trans
      (RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
        (𝓡∂ 2) ghat1 hprincipal x).symm
  have hqFilled : (𝓡∂ 2).IsInteriorPoint
      (ofOriginal q : Filling (M := M) (J := J)) :=
    (ofOriginal_isInteriorPoint_iff p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv q).2 hq
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simpa using (Module.finrank_eq_card_basis b)
  obtain ⟨n, θ, ζ, U, v, hU, hyU, hqSource, hUchart, hyChart,
      hθone, hζone, hv, hfv, hdiv⟩ :=
    RiemannianPairLocalClassicalAssembly.exists_divergence_eq_zero
      (𝓡∂ 2) b.addHaar b D (fun _ ↦ (1 : ℝ)) 0 hE
      (filledCutoffLoad g order p μ data coeff) hloadSmooth
      continuous_const (fun _ ↦ zero_lt_one) u Hweak
      principal hprincipal (ofOriginal q) hqFilled hloadPrincipal
  have hfv' :
      (fun y ↦ f ((extChartAt (𝓡∂ 2) (D.centres n)).symm
        ((BasisPairJacobian.toPair b).symm y)))
          =ᵐ[volume.restrict U] v := by
    rw [hfn] at hfv
    exact hfv
  have htransport : ∀ rSmooth : Filling (M := M) (J := J) → ℝ,
      ContinuousOn rSmooth
        ((𝓡∂ 2).interior (Filling (M := M) (J := J))) →
      f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b] rSmooth →
      let principalPair := RiemannianPairSmoothScalarExtension.scalar
        (𝓡∂ 2) b (D.centres n) θ principal
      let a := RiemannianPairSmoothFluxExtension.coefficient
        (𝓡∂ 2) b (D.centres n) ζ
      ContDiffOn ℝ ∞
          (fun y ↦ rSmooth ((extChartAt (𝓡∂ 2) (D.centres n)).symm
            ((BasisPairJacobian.toPair b).symm y))) U ∧
        ∀ x ∈ U, ∑ i, fderiv ℝ
          (flux a (classicalFirst (Basis.finTwoProd ℝ)
            (fun y ↦ rSmooth ((extChartAt (𝓡∂ 2) (D.centres n)).symm
              ((BasisPairJacobian.toPair b).symm y)) + principalPair y)) i) x
                (Basis.finTwoProd ℝ i) = 0 := by
    intro rSmooth hrSmooth hfrSmooth
    exact RiemannianPairLocalClassicalAssembly.smooth_divergence_eq_zero_of_continuous_physical
        (𝓡∂ 2) b.addHaar b (D.centres n) hU hUchart
        hrSmooth hfrSmooth hv hfv' hdiv
  have hcorrected : ∀ rSmooth : Filling (M := M) (J := J) → ℝ,
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ rSmooth
        ((𝓡∂ 2).interior (Filling (M := M) (J := J))) →
      f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b] rSmooth →
      ∃ F : Filling (M := M) (J := J) → ℝ,
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
        F =ᶠ[𝓝 (ofOriginal q)] (rSmooth + principal) ∧
        RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) F
          (ofOriginal q) = 0 := by
    intro rSmooth hrSmooth hfrSmooth
    have hdivSmooth := (htransport rSmooth hrSmooth.continuousOn hfrSmooth).2
    exact exists_global_c2_corrected_germ_laplacian_zero
      b (ofOriginal q) (D.centres n) hqFilled hqSource
      rSmooth principal hrSmooth hprincipal hyChart hθone hζone
      (hdivSmooth _ hyU)
  exact ⟨D, principal, n, θ, ζ, U, v, hprincipal, hprincipalGerm,
    hU, hyU, hqSource, hUchart, hyChart, hθone, hζone,
    hv, hfv', hdiv, htransport, hcorrected⟩

/-- At every added puncture the filled load has a zero germ.  The retained
Poisson correction therefore has a local smooth representative satisfying
the homogeneous classical equation there; the zero principal germ records
that only the regular correction is being represented across the puncture. -/
theorem IsWeakZeroDirichletSolutionFor.exists_local_smooth_at_puncture
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order) (l : J) :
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
    ∀ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ x : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G →
      ∃ (D : CountableChartCover
          (M := Filling (M := M) (J := J)) (𝓡∂ 2))
        (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ζ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ),
        IsOpen U ∧
        BasisPairJacobian.toPair (halfSpaceBasis e)
          (extChartAt (𝓡∂ 2) (D.centres n) (puncture l)) ∈ U ∧
        puncture l ∈ (extChartAt (𝓡∂ 2) (D.centres n)).source ∧
        U ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) ''
          ClosableManifold.chartU (𝓡∂ 2) (D.centres n) ∧
        ContDiffOn ℝ ∞ v U ∧
        (fun y ↦ f ((extChartAt (𝓡∂ 2) (D.centres n)).symm
          ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y)))
            =ᵐ[volume.restrict U] v ∧
        let principal : Filling (M := M) (J := J) → ℝ := 0
        let principalPair := RiemannianPairSmoothScalarExtension.scalar
          (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) θ principal
        let a := RiemannianPairSmoothFluxExtension.coefficient
          (𝓡∂ 2) (halfSpaceBasis e) (D.centres n) ζ
        ∀ x ∈ U, ∑ i, fderiv ℝ
          (flux a (classicalFirst (Basis.finTwoProd ℝ)
            (fun y ↦ v y + principalPair y)) i) x
              (Basis.finTwoProd ℝ i) = 0 := by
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
  dsimp only
  intro f G hsol
  let b := halfSpaceBasis e
  let dA : Measure (Filling (M := M) (J := J)) :=
    Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := Filling (M := M) (J := J)) (𝓡∂ 2) b.addHaar b
  have hloadSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (filledCutoffLoad g order p μ data coeff) :=
    contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
      hμ data coeff
  have hloadLp : MemLp (filledCutoffLoad g order p μ data coeff) 2 dA := by
    apply hloadSmooth.continuous.memLp_of_hasCompactSupport
    exact HasCompactSupport.intro isCompact_univ (by simp)
  obtain ⟨D, u, hfn, _hgrad, Hweak⟩ :=
    hsol.exists_compatible_equation_carrier (𝓡∂ 2) e hloadLp
  let principal : Filling (M := M) (J := J) → ℝ := 0
  have hprincipal : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 principal :=
    contMDiff_const
  have hloadPrincipal : filledCutoffLoad g order p μ data coeff
      =ᶠ[nhds (puncture l)]
        RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) principal := by
    have hzero := filledCutoffLoad_eventuallyEq_zero_at_puncture
      order p geom (fun k ↦ (hp k).of_le (by simp))
        (fun k ↦ (hpInv k).of_le (by simp))
        g μ hconformal data coeff l
    exact hzero.trans (Filter.Eventually.of_forall fun y ↦ by
      simp [principal])
  have hqFilled : (𝓡∂ 2).IsInteriorPoint
      (puncture l : Filling (M := M) (J := J)) :=
    puncture_isInteriorPoint p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv l
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simpa using (Module.finrank_eq_card_basis b)
  obtain ⟨n, θ, ζ, U, v, hU, hyU, hqSource, hUchart,
      _hyChart, _hθone, _hζone, hv, hfv, hdiv⟩ :=
    RiemannianPairLocalClassicalAssembly.exists_divergence_eq_zero
      (𝓡∂ 2) b.addHaar b D (fun _ ↦ (1 : ℝ)) 0 hE
      (filledCutoffLoad g order p μ data coeff) hloadSmooth
      continuous_const (fun _ ↦ zero_lt_one) u Hweak
      principal hprincipal (puncture l) hqFilled hloadPrincipal
  have hfv' :
      (fun y ↦ f ((extChartAt (𝓡∂ 2) (D.centres n)).symm
        ((BasisPairJacobian.toPair b).symm y)))
          =ᵐ[volume.restrict U] v := by
    rw [hfn] at hfv
    exact hfv
  exact ⟨D, n, θ, ζ, U, v, hU, hyU, hqSource, hUchart, hv, hfv', hdiv⟩

/-- The weak Poisson correction has a genuine smooth pair-coordinate
representative near every interior point of the conformal filling.  This is
the common regularity interface for old points and added punctures; unlike
the separate cancellation statements it retains only the data needed to
identify the original weak scalar with its smooth representative. -/
theorem IsWeakZeroDirichletSolutionFor.exists_local_smooth_representative_at
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order)
    (x : Filling (M := M) (J := J)) :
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
    letI : RiemannianBundle
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
    (𝓡∂ 2).IsInteriorPoint x →
    ∀ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ y : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G →
      ∃ (D : CountableChartCover
          (M := Filling (M := M) (J := J)) (𝓡∂ 2))
        (n : ℕ) (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ),
        IsOpen U ∧
        BasisPairJacobian.toPair (halfSpaceBasis e)
          (extChartAt (𝓡∂ 2) (D.centres n) x) ∈ U ∧
        x ∈ (extChartAt (𝓡∂ 2) (D.centres n)).source ∧
        U ⊆ BasisPairJacobian.toPair (halfSpaceBasis e) ''
          ClosableManifold.chartU (𝓡∂ 2) (D.centres n) ∧
        ContDiffOn ℝ ∞ v U ∧
        (fun y ↦ f ((extChartAt (𝓡∂ 2) (D.centres n)).symm
          ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y)))
            =ᵐ[volume.restrict U] v := by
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
  letI : RiemannianBundle
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro hx f G hsol
  rcases x with q | l
  · have hq : (𝓡∂ 2).IsInteriorPoint q :=
      (ofOriginal_isInteriorPoint_iff p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv q).1 hx
    obtain ⟨D, _principal, n, _θ, _ζ, U, v, _hp, _hprincipalGerm,
        hU, hyU, hxSource, hUchart, _hyChart, _hθone, _hζone,
        hv, hfv, _hdiv, _htransport, _hcorrected⟩ :=
      IsWeakZeroDirichletSolutionFor.exists_local_classical_cancellation_at_ofOriginal
        order p R r ρ geom hp hpInv g μ hconformal hμ data coeff q hq f G hsol
    exact ⟨D, n, U, v, hU, hyU, hxSource, hUchart, hv, hfv⟩
  · obtain ⟨D, n, _θ, _ζ, U, v, hU, hyU, hxSource, hUchart,
        hv, hfv, _hdiv⟩ :=
      IsWeakZeroDirichletSolutionFor.exists_local_smooth_at_puncture
        order p R r ρ geom hp hpInv g μ hconformal hμ data coeff l f G hsol
    exact ⟨D, n, U, v, hU, hyU, hxSource, hUchart, hv, hfv⟩

/-- Every retained weak cutoff-Poisson correction has one intrinsic `C∞`
representative on the whole interior of the conformal filling.  The
representative is first selected continuously from the compatible weak
carrier.  The local all-orders elliptic representatives at old points and
punctures are then identified pointwise with that single representative. -/
theorem IsWeakZeroDirichletSolutionFor.exists_contMDiff_interior_representative
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order) :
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
    letI : RiemannianBundle
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ y : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G →
      ∃ F : Filling (M := M) (J := J) → ℝ,
        Continuous F ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
          ((𝓡∂ 2).interior (Filling (M := M) (J := J))) ∧
        f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2)
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F ∧
        ∀ q ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)), F q = 0 := by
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
  letI : RiemannianBundle
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro f G hsol
  obtain ⟨fSmooth, hcontinuous, hfs⟩ :=
    IsWeakZeroDirichletSolutionFor.exists_continuous_interior
      (𝓡∂ 2) e hsol
  have hfSmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fSmooth
      ((𝓡∂ 2).interior (Filling (M := M) (J := J))) := by
    intro x hx
    obtain ⟨D, n, U, v, hU, hyU, hxSource, hUchart, hv, hfv⟩ :=
      IsWeakZeroDirichletSolutionFor.exists_local_smooth_representative_at
        order p R r ρ geom hp hpInv g μ hconformal hμ data coeff x hx f G hsol
    have heq :=
      RiemannianPairLocalClassicalAssembly.eqOn_smooth_of_continuous_physical
        (𝓡∂ 2) (halfSpaceBasis e).addHaar (halfSpaceBasis e)
          (D.centres n) hU hUchart hcontinuous hfs hv hfv
    have hsmooth : ContDiffOn ℝ ∞
        (fun y ↦ fSmooth ((extChartAt (𝓡∂ 2) (D.centres n)).symm
          ((BasisPairJacobian.toPair (halfSpaceBasis e)).symm y))) U :=
      hv.congr heq
    exact (RiemannianPairLocalClassicalAssembly.contMDiffAt_of_pair_contDiffOn
      (𝓡∂ 2) (halfSpaceBasis e) fSmooth (D.centres n) x hxSource
        hU hyU hsmooth).contMDiffWithinAt
  obtain ⟨F, hF, hfF, hFzero⟩ :=
    hsol.exists_global_continuous_zero_boundary_refl
  let dA := Pointwise.riemannianMeasure (M := Filling (M := M) (J := J))
    (𝓡∂ 2) (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := Filling (M := M) (J := J)) (𝓡∂ 2)
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hEq : EqOn F fSmooth
      ((𝓡∂ 2).interior (Filling (M := M) (J := J))) := by
    exact dA.eqOn_open_of_ae_eq
      (ae_restrict_of_ae (hfF.symm.trans hfs))
      ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
      hF.continuousOn hcontinuous
  have hFSmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
      ((𝓡∂ 2).interior (Filling (M := M) (J := J))) := by
    intro x hx
    have hreg := (hfSmooth x hx).contMDiffAt
      (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hx)
    have heq : F =ᶠ[𝓝 x] fSmooth := by
      filter_upwards [((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hx]
        with y hy
      exact hEq hy
    exact (hreg.congr_of_eventuallyEq heq).contMDiffWithinAt
  exact ⟨F, hF, hFSmooth, hfF, hFzero⟩

/-- One global representative of the retained weak correction is continuous
on the compactification, vanishes pointwise on its boundary, and is `C∞` on
the whole physical interior.  It gives the literal corrected function on the
original surface, which is harmonic there for the original metric; the
theorem also retains a global `C²` representative of its germ at every
interior point. -/
theorem IsWeakZeroDirichletSolutionFor.exists_interior_representative_with_harmonic_corrected_germs
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order) :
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
    letI : RiemannianBundle
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
        (EuclideanSpace ℝ (Fin 2))
        (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
      ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ y : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) y →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G →
      ∃ fSmooth : Filling (M := M) (J := J) → ℝ,
        Continuous fSmooth ∧
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fSmooth
          ((𝓡∂ 2).interior (Filling (M := M) (J := J))) ∧
        f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2)
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] fSmooth ∧
        (∀ y ∈ (𝓡∂ 2).boundary (Filling (M := M) (J := J)),
          fSmooth y = 0) ∧
        (∀ q : M, (𝓡∂ 2).IsInteriorPoint q →
          ∃ F : Filling (M := M) (J := J) → ℝ,
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
            (fun x : M ↦ F (ofOriginal x)) =ᶠ[𝓝 q]
              (fun x ↦ fSmooth (ofOriginal x) +
                cutoffPrincipal order p data coeff x) ∧
            RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) F
              (ofOriginal q) = 0) ∧
        let u : M → ℝ := fun x ↦ fSmooth (ofOriginal x) +
          cutoffPrincipal order p data coeff x
        ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ((𝓡∂ 2).interior M) ∧
          ∀ q : M, (𝓡∂ 2).IsInteriorPoint q →
            RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
              (metricAtOne g) u q = 0 := by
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
  letI : RiemannianBundle
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun y : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) y) :=
    ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro f G hsol
  obtain ⟨fSmooth, hfContinuous, hfSmooth, hfs, hfBoundary⟩ :=
    IsWeakZeroDirichletSolutionFor.exists_contMDiff_interior_representative
      order p R r ρ geom hp hpInv g μ hconformal hμ data coeff f G hsol
  have hlocal : ∀ q : M, (𝓡∂ 2).IsInteriorPoint q →
      ∃ F : Filling (M := M) (J := J) → ℝ,
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 F ∧
        (fun x : M ↦ F (ofOriginal x)) =ᶠ[𝓝 q]
          (fun x ↦ fSmooth (ofOriginal x) +
            cutoffPrincipal order p data coeff x) ∧
        RiemannianSmoothChartFlux.laplacianField (𝓡∂ 2) F
          (ofOriginal q) = 0 := by
    intro q hq
    obtain ⟨_D, principal, _n, _θ, _ζ, _U, _v, _hprincipal,
        hprincipalGerm, _hU, _hyU, _hqSource, _hUchart, _hyChart,
        _hθone, _hζone, _hv, _hfv, _hdiv, _htransport, hcorrected⟩ :=
      IsWeakZeroDirichletSolutionFor.exists_local_classical_cancellation_at_ofOriginal
        order p R r ρ geom hp hpInv g μ hconformal hμ data coeff q hq f G hsol
    obtain ⟨F, hF, hFgerm, hlap⟩ := hcorrected fSmooth hfSmooth hfs
    refine ⟨F, hF, ?_, hlap⟩
    have hpull := hFgerm.comp_tendsto
      (continuous_ofOriginal p R geom.radius_pos).continuousAt
    filter_upwards [hpull, hprincipalGerm] with x hxF hxPrincipal
    simpa only [Function.comp_apply, Pi.add_apply, hxPrincipal] using hxF
  refine ⟨fSmooth, hfContinuous, hfSmooth, hfs, hfBoundary, hlocal, ?_⟩
  let u : M → ℝ := fun x ↦ fSmooth (ofOriginal x) +
    cutoffPrincipal order p data coeff x
  have hprincipalSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (cutoffPrincipal order p data coeff) :=
    contMDiff_cutoffPrincipal order p geom
      (fun l ↦ (hp l).of_le (by simp)) data coeff
  have huSmooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u
      ((𝓡∂ 2).interior M) := by
    intro q hq
    have hqFilled : (𝓡∂ 2).IsInteriorPoint
        (ofOriginal q : Filling (M := M) (J := J)) :=
      (ofOriginal_isInteriorPoint_iff p R geom.radius_pos geom.target_eq
        geom.source_disjoint hp hpInv q).2 hq
    have hcorrAt : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (fun x : M ↦ fSmooth (ofOriginal x)) q :=
      (hfSmooth.contMDiffAt
        ((ModelWithCorners.isOpen_interior (I := (𝓡∂ 2))
          (n := (∞ : WithTop ℕ∞)) (by simp)).mem_nhds hqFilled)).comp q
        ((FinitePunctureSmoothEmbedding.contMDiff_ofOriginal
          p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv).of_le
            (by simp)).contMDiffAt
    exact (hcorrAt.add hprincipalSmooth.contMDiffAt).contMDiffWithinAt
  refine ⟨huSmooth, ?_⟩
  intro q hq
  obtain ⟨F, hF, hFgerm, hlap⟩ := hlocal q hq
  have hlapFilled :
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        ghat1 F (ofOriginal q) = 0 := by
    rw [← RiemannianCoordinateLaplacian.laplacianField_eq_intrinsicLaplacianOf
      (𝓡∂ 2) ghat1 hF (ofOriginal q)]
    exact hlap
  have htransport :=
    FinitePunctureOldChartHarmonicity.intrinsicLaplacianOf_ofOriginal_of_eventuallyEq
      p R geom hp hpInv g μ hconformal hμ r ρ data F u hF q
        (by simpa only [u] using hFgerm) hq
  have hcompact :
      RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data) u q = 0 := by
    rw [← htransport]
    exact hlapFilled
  exact (intrinsicLaplacian_compactifiedRestriction_eq_zero_iff_on_open
    p R geom hp hpInv g μ hconformal hμ r ρ data
      (ModelWithCorners.isOpen_interior (I := (𝓡∂ 2))
        (n := (∞ : WithTop ℕ∞)) (by simp)) u
      (huSmooth.of_le (by simp)) hq hq).1 hcompact

end SteklovLean.ConformalCutoffPrincipalLocalClassical

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.exists_global_c2_corrected_germ_laplacian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.exists_global_c2_corrected_germ_laplacian_zero

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_classical_cancellation_at_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_classical_cancellation_at_ofOriginal

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_smooth_at_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_smooth_at_puncture

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_smooth_representative_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_local_smooth_representative_at

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_contMDiff_interior_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_contMDiff_interior_representative

/-- info: 'SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_interior_representative_with_harmonic_corrected_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLocalClassical.IsWeakZeroDirichletSolutionFor.exists_interior_representative_with_harmonic_corrected_germs
