module

public import SteklovLean.ConformalCompactRobinH1
public import SteklovLean.ConformalPhysicalDtNClosure
public import SteklovLean.RobinSmoothClosureComparison

@[expose] public section

/-! # Exact original DtN domain in the genuine filling's boundary coordinates

The presentation retains actual geometric charts, partition weights,
localization and reconstruction. Its Fourier H¹ condition is independent
of the operator. The comparison uses the previously proved unique smooth
self-adjoint closure and applies to every constructed cutoff metric.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalH1Transport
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
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))

open ConformalBoundaryChartMeasure ConformalDirichletModelTransport
open FullChartBoundaryParameter FinitePunctureChartedSpace

open FinitePunctureBoundary

open ConformalBoundedDirichletOperator ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
variable
  (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
  (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)

/-- Every prescribed geometric filling-boundary presentation gives the exact
domain of the existing original operator. Its patches, weights and local
reading are retained throughout the physical isometry comparison. -/
theorem domain_for_presentation :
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  ∀ A : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm νhat,
    ∃ U : Lp ℝ 2 νhat ≃ₗᵢ[ℝ] Lp ℝ 2 ν,
      (∀ v : Lp ℝ 2 νhat, (U v : M → ℝ) =ᵐ[ν]
        (v : Filling (M := M) (J := J) → ℝ) ∘ ofOriginal) ∧
      (∀ x : Lp ℝ 2 ν,
        x ∈ (ConformalPhysicalWeakDtN.operator
          p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔
        A.IsH1 (U.symm x)) ∧
      (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain =
        LinearMap.range (A.transportPhysical U (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap ∧
      ∀ (x : Lp ℝ 2 ν) (q : M → ℝ), (x : M → ℝ) =ᵐ[ν] q → ∀ i : Fin A.size,
        (A.localize (U.symm x) i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ A.weight i θ * Sum.elim q (fun _ : J ↦ 0) (A.point i θ) := by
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  dsimp only
  intro A
  let e := ContinuousLinearEquiv.refl ℝ Model2
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let normal := normalDerivativeRaw (𝓡∂ 2) e g
  let nhat := normalDerivativeRaw (𝓡∂ 2) e ghat
  let incl : M → Filling (M := M) (J := J) := ofOriginal
  let ι := toL2 (metricAtOne g) hb
  let S₀ := ConformalPhysicalDtN.dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  let L := boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  let D := ConformalPhysicalWeakDtN.operator
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb
  have hi : MeasurableEmbedding incl :=
    (isOpenEmbedding_ofOriginal p R geom.radius_pos geom.target_eq).measurableEmbedding
  have hmp : MeasurePreserving incl ν νhat := ⟨hi.measurable,
    FinitePuncturePhysicalBoundaryMeasure.boundaryMeasure_ofOriginal
      p R geom hp hpInv g μ hconformal hμ r ρ data⟩
  obtain ⟨U, hU⟩ := FinitePunctureBoundaryL2Equiv.exists_equiv
    p R geom hp hpInv g μ hconformal hμ r ρ data ℝ
  obtain ⟨Khat, hc, hs, hinj, hd, hsharp, hcore, hA, hclass⟩ :=
    ConformalCompactRobinH1.exists_response_for_presentation (𝓡∂ 2) e trans_refl_eq.symm
      ghat hhatb A (geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent)
  have haction : ∀ f : smoothBoundaryData (M := M),
      IsometricRobinTransport.response U Khat (ι (S₀ f) + ι f) = ι f := by
    intro f
    obtain ⟨w, hw, hlap, hwold⟩ := ConformalBoundedFilledLift.exists_filled_lift
      p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos (L f)
    obtain ⟨x, y, hx, hy, hresponse⟩ := hclass w hw hlap
    have hwcomp : w ∘ incl = (L f).1 := funext hwold
    have hn (q : M) (hq : q ∈ (𝓡∂ 2).boundary M) :
        nhat w (incl q) = normal (L f).1 q := by
      have h := FinitePuncturePhysicalConormal.normalDerivative_ofOriginal
        p R geom hp hpInv g μ hconformal hμ r ρ data w hw q hq
      change nhat w (incl q) = normal (w ∘ incl) q at h
      rwa [hwcomp] at h
    have hmem : ∀ᵐ q ∂ν, q ∈ (𝓡∂ 2).boundary M :=
      ConformalBoundaryMeasure.ae_mem_boundary (metricAtOne g) hb
    have hxeq : U x = ι f := by
      apply Lp.ext
      filter_upwards [hU x, hmp.quasiMeasurePreserving.ae_eq_comp hx,
        toL2_ae (metricAtOne g) hb f, hmem] with q hUx hxq hfq hq
      have ht : (L f).1 q = f.1 ⟨q, hq⟩ :=
        congrArg (fun a : smoothBoundaryData (M := M) ↦ a.1 ⟨q, hq⟩)
          (trace_boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f)
      exact hUx.trans (hxq.trans ((hwold q).trans
        (ht.trans ((zeroExtension_at_boundary f.1 ⟨q, hq⟩).symm.trans hfq.symm))))
    have hyeq : U y = ι (S₀ f) := by
      apply Lp.ext
      filter_upwards [hU y, hmp.quasiMeasurePreserving.ae_eq_comp hy,
        toL2_ae (metricAtOne g) hb (S₀ f), hmem] with q hUy hyq hfq hq
      have ht : (S₀ f).1 ⟨q, hq⟩ = normal (L f).1 q :=
        ConformalPhysicalDtN.dtn_apply p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f ⟨q, hq⟩
      exact hUy.trans (hyq.trans ((hn q hq).trans
        (ht.symm.trans ((zeroExtension_at_boundary (S₀ f).1 ⟨q, hq⟩).symm.trans hfq.symm))))
    rw [← hxeq, ← hyeq]
    exact IsometricRobinTransport.response_normal_add_trace U Khat x y hresponse

  have heq : CompactResolverOperator.shiftedInverse
      (IsometricRobinTransport.response U Khat) = D.S :=
    RobinSmoothClosureComparison.eq_closure ι (ι.comp S₀)
      (toL2_injective (metricAtOne g) hb) (IsometricRobinTransport.response U Khat)
      (IsometricRobinTransport.injective U Khat hinj) haction
      (IsometricRobinTransport.compact U Khat hc)
      (IsometricRobinTransport.selfAdjoint U Khat hs)
      (IsometricRobinTransport.denseRange U Khat hd) D.S
      (PMapSpectral.SteklovOperator.isSelfAdjoint (D := D))
      (ConformalPhysicalDtNClosure.closure_eq
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)
  have hdomain (x : Lp ℝ 2 ν) : x ∈ D.S.domain ↔ A.IsH1 (U.symm x) := by
    rw [← heq]
    have ht := IsometricRobinTransport.mem_domain_iff U Khat (U.symm x)
    rw [U.apply_symm_apply] at ht
    exact ht.trans (hA (U.symm x))
  refine ⟨U, hU, hdomain, ?_, ?_⟩
  · ext x
    exact (hdomain x).trans (A.mem_range_transport_iff U x).symm
  · intro x q hx i
    apply A.reading (U.symm x) (Sum.elim q (fun _ : J ↦ 0))
    have hh := hU (U.symm x)
    rw [U.apply_symm_apply] at hh
    have hread : ∀ᵐ a ∂ν, (U.symm x : Filling (M := M) (J := J) → ℝ) (incl a) =
        Sum.elim q (fun _ : J ↦ 0) (incl a) := by
      filter_upwards [hh, hx] with a ha hax
      exact ha.symm.trans hax
    have hmapped : ∀ᵐ z ∂Measure.map incl ν,
        (U.symm x : Filling (M := M) (J := J) → ℝ) z = Sum.elim q (fun _ : J ↦ 0) z :=
      hi.ae_map_iff.mpr hread
    have hfinal : ∀ᵐ z ∂νhat,
        (U.symm x : Filling (M := M) (J := J) → ℝ) z = Sum.elim q (fun _ : J ↦ 0) z := by
      rwa [hmp.map_eq] at hmapped
    exact hfinal

/-- Exact domain in constructed compact boundary coordinates, pulled back by
the actual physical L² isometry. No Sobolev-domain equality is an input. -/
theorem exists_localized_domain :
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  ∃ U : Lp ℝ 2 νhat ≃ₗᵢ[ℝ] Lp ℝ 2 ν,
    ∃ A : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm νhat,
      (∀ v : Lp ℝ 2 νhat, (U v : M → ℝ) =ᵐ[ν]
        (v : Filling (M := M) (J := J) → ℝ) ∘ ofOriginal) ∧
      (∀ x : Lp ℝ 2 ν,
        x ∈ (ConformalPhysicalWeakDtN.operator
          p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔
        A.IsH1 (U.symm x)) ∧
      (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain =
        LinearMap.range (A.transportPhysical U (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap ∧
      ∀ (x : Lp ℝ 2 ν) (q : M → ℝ), (x : M → ℝ) =ᵐ[ν] q → ∀ i : Fin A.size,
        (A.localize (U.symm x) i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ A.weight i θ * Sum.elim q (fun _ : J ↦ 0) (A.point i θ) := by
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  obtain ⟨A⟩ := ConformalBoundarySobolevPresentation.exists_presentation (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  obtain ⟨U, hU⟩ := domain_for_presentation
    p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos A
  exact ⟨U, A, hU⟩

/-- The cutoff family and the independent H¹ presentation are both
constructed from geometry; no cutoff or analytic package is required. -/
theorem exists_localized_domain_of_geometry :
  ∃ (r ρ : J → ℝ) (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)),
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
  let hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  let hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  let ν := ConformalBoundaryMeasure.measure (metricAtOne g) hb
  let νhat := ConformalBoundaryMeasure.measure
    (metricAtOne (geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data)) hhatb
  ∃ U : Lp ℝ 2 νhat ≃ₗᵢ[ℝ] Lp ℝ 2 ν,
    ∃ A : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm νhat,
      (∀ v : Lp ℝ 2 νhat, (U v : M → ℝ) =ᵐ[ν]
        (v : Filling (M := M) (J := J) → ℝ) ∘ ofOriginal) ∧
      (∀ x : Lp ℝ 2 ν,
        x ∈ (ConformalPhysicalWeakDtN.operator
          p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain ↔
        A.IsH1 (U.symm x)) ∧
      (ConformalPhysicalWeakDtN.operator
        p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb).S.domain =
        LinearMap.range (A.transportPhysical U (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap ∧
      ∀ (x : Lp ℝ 2 ν) (q : M → ℝ), (x : M → ℝ) =ᵐ[ν] q → ∀ i : Fin A.size,
        (A.localize (U.symm x) i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
          fun θ ↦ A.weight i θ * Sum.elim q (fun _ : J ↦ 0) (A.point i θ) := by
  let r : J → ℝ := fun l ↦ R l / 4
  let ρ : J → ℝ := fun l ↦ R l / 2
  have hr : ∀ l, 0 ≤ r l := fun l ↦ (div_pos (geom.radius_pos l) (by norm_num)).le
  have hrρ : ∀ l, r l < ρ l := by
    intro l
    dsimp [r, ρ]
    linarith [geom.radius_pos l]
  have hρR : ∀ l, ρ l < R l := by
    intro l
    dsimp [ρ]
    linarith [geom.radius_pos l]
  obtain ⟨data⟩ := exists_endPatchData_family μ R r ρ hr hrρ hρR hμ hμpos
  exact ⟨r, ρ, data, exists_localized_domain
    p R geom hp hpInv g μ hconformal hμ r ρ data hcomponent hμpos⟩

end SteklovLean.ConformalPhysicalH1Transport

/-- info: 'SteklovLean.ConformalPhysicalH1Transport.exists_localized_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalH1Transport.exists_localized_domain

/-- info: 'SteklovLean.ConformalPhysicalH1Transport.exists_localized_domain_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalH1Transport.exists_localized_domain_of_geometry

/-- info: 'SteklovLean.ConformalPhysicalH1Transport.domain_for_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalH1Transport.domain_for_presentation
