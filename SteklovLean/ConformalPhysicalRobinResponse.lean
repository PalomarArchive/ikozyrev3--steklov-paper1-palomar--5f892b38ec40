module

public import SteklovLean.ConformalCompactRobinResponse
public import SteklovLean.IsometricRobinTransport
public import SteklovLean.FinitePunctureBoundaryL2Equiv
public import SteklovLean.ConformalBoundedFilledLift
public import SteklovLean.ConformalPhysicalDtN
public import SteklovLean.ConformalSmoothL2Range

@[expose] public section

/-! # A compact Robin resolver for the original physical smooth DtN

All filling, metric, measure, Dirichlet and normal transport inputs are proved
constructions. The same resolver works for every original smooth datum.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalPhysicalRobinResponse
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

open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
variable
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (hb : IsCompact ((𝓡∂ 2).boundary M))
local notation "S₀" => ConformalPhysicalDtN.dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "L" => boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "ν" => ConformalBoundaryMeasure.measure (metricAtOne g) hb
local notation "ι" => toL2 (metricAtOne g) hb

/-- A compact, self-adjoint, injective dense-range response on the original
physical L², with the exact Robin identity for every literal smooth datum. -/
theorem exists_response :
    ∃ K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν,
      IsCompactOperator K ∧ IsSelfAdjoint K ∧ Function.Injective K ∧ DenseRange K ∧
      (∀ x, 0 ≤ inner ℝ (x - K x) (K x)) ∧
      (CompactResolverOperator.shiftedInverse K).HasCore (LinearMap.range (ι)) ∧
      ∀ f : smoothBoundaryData (M := M), K (ι (S₀ f) + ι f) = ι f := by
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
  have hmp : MeasurePreserving incl ν νhat := ⟨hi.measurable, hmap⟩
  obtain ⟨U, hU⟩ := FinitePunctureBoundaryL2Equiv.exists_equiv
    p R geom hp hpInv g μ hconformal hμ r ρ data ℝ
  obtain ⟨Khat, hc, hs, hinj, hd, hsharp, hcore, hclass⟩ :=
    ConformalCompactRobinResponse.exists_response (𝓡∂ 2) e trans_refl_eq.symm
      ghat hhatb (geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent)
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

  refine ⟨IsometricRobinTransport.response U Khat,
    IsometricRobinTransport.compact U Khat hc,
    IsometricRobinTransport.selfAdjoint U Khat hs,
    IsometricRobinTransport.injective U Khat hinj,
    IsometricRobinTransport.denseRange U Khat hd,
    IsometricRobinTransport.sharp_nonnegative U Khat hsharp, ?_, haction⟩
  have hsclosed := (CompactResolverOperator.shiftedInverse_isSelfAdjoint Khat hc hs hinj hd).isClosed
  have htclosed := (CompactResolverOperator.shiftedInverse_isSelfAdjoint
    (IsometricRobinTransport.response U Khat)
    (IsometricRobinTransport.compact U Khat hc)
    (IsometricRobinTransport.selfAdjoint U Khat hs)
    (IsometricRobinTransport.injective U Khat hinj)
    (IsometricRobinTransport.denseRange U Khat hd)).isClosed
  have htransport := IsometricOperatorCore.transport U
    (CompactResolverOperator.shiftedInverse Khat)
    (CompactResolverOperator.shiftedInverse (IsometricRobinTransport.response U Khat))
    hsclosed htclosed (IsometricRobinTransport.mem_domain_iff U Khat)
    (IsometricRobinTransport.shiftedInverse_map U Khat hinj)
    (PhysicalSmoothL2.submodule (𝓡∂ 2) νhat) hcore
  apply IsometricOperatorCore.mono _ htclosed htransport
  · rintro _ ⟨x, hx, rfl⟩
    rw [← ConformalSmoothL2Range.eq_range (metricAtOne g) hb]
    obtain ⟨F, hF, hxF⟩ := hx
    refine ⟨F ∘ incl, hF.comp (contMDiff_ofOriginal
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv), ?_⟩
    exact (hU x).trans (hmp.quasiMeasurePreserving.ae_eq_comp hxF)
  · rintro _ ⟨f, rfl⟩
    rw [← haction f]
    exact CompactResolverOperator.mem_shiftedInverse_domain _ _

end SteklovLean.ConformalPhysicalRobinResponse

/-- info: 'SteklovLean.ConformalPhysicalRobinResponse.exists_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalRobinResponse.exists_response
