module

public import SteklovLean.RiemannianPoissonHarmonicRellichPatch
public import SteklovLean.RiemannianRobinGreenConormal

@[expose] public section

/-!
# The global harmonic conormal on a compact Rellich plateau

A compactly localized harmonic Green packet only agrees with the physical
weak differential almost everywhere.  The a.e. Green-conormal theorem is
therefore applied on the open unit plateau of the final localization, and
identifies its normal trace with the same global `L²` conormal.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRellichConormal

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPoissonHarmonicRellichPatch
open RiemannianPoissonHarmonicDifferenceGreen
open RiemannianPoissonCommonBoundaryGreen
open RiemannianGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

/-- On the actual unit plateau of a compact harmonic Rellich packet, its
outward normal-row trace is the density-weighted global Green conormal. -/
theorem LocalizedData.firstTrace_eq_global_conormal
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {p : M} (L : LocalizedData e C hE S f G p)
      (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      let O := interior {q | L.localization.a q = 1}
      ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O →
        -(∑ j, RiemannianChartFlux.fluxCoeff (I e) (b e)
            (C.centres L.base.P.chartIndex) 0 j
              (FullChartBoundaryParameter.physicalPoint e
                L.base.P.modelPoint (C.centres L.base.P.chartIndex) t) *
              L.localization.packet.firstTrace j t) =
          RiemannianBoundaryLength.density e metric L.base.P.modelPoint
              (C.centres L.base.P.chartIndex) t *
            (n : M → ℝ) (FullChartBoundaryParameter.physicalPoint e
              L.base.P.modelPoint (C.centres L.base.P.chartIndex) t) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G p L w n hglobal O
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨_T, _hT, _hread, _hweak, _hG, _henergy, _hpair, hgreen⟩ := hglobal
  have hphys (v : RobinEnergySeminorm.Test (I e) dA ds) :
      Integrable (fun p ↦ G p (ContGrad.grad (I e)
        (RobinEnergySeminorm.fn (I e) dA ds v) p)) dA ∧
      Integrable (fun p ↦ (0 : ℝ) * RobinEnergySeminorm.fn (I e) dA ds v p) ds ∧
      Integrable (fun p ↦ (n : M → ℝ) p *
        RobinEnergySeminorm.fn (I e) dA ds v p) ds ∧
      (∫ p, G p (ContGrad.grad (I e)
        (RobinEnergySeminorm.fn (I e) dA ds v) p) ∂dA) +
        (∫ p, (0 : ℝ) * RobinEnergySeminorm.fn (I e) dA ds v p ∂ds) =
          ∫ p, (n : M → ℝ) p * RobinEnergySeminorm.fn (I e) dA ds v p ∂ds := by
    obtain ⟨hbulk, hboundary, hpair⟩ := hgreen
      (RobinEnergySeminorm.regular (I e) dA ds v)
      (RobinEnergySeminorm.compact (I e) dA ds v)
    exact ⟨hbulk, by simp, hboundary, by simpa using hpair⟩
  have hOW : O ⊆ L.base.harmonic.chartRegion := by
    intro q hq
    have ha : L.localization.a q = 1 :=
      (interior_subset : interior {x | L.localization.a x = 1} ⊆
        {x | L.localization.a x = 1}) hq
    have hqa : q ∈ tsupport L.localization.a :=
      subset_tsupport _ (Function.mem_support.mpr (by rw [ha]; norm_num))
    exact L.base.harmonic.unitRegion_chart
      (L.V_subset_harmonic (L.localization.support_region hqa))
  have heta : ∀ q ∈ O, L.base.harmonic.R.eta q = 1 := by
    intro q hq
    exact L.base.harmonic.R.eta_one q
      (L.V_subset_harmonic (by
        have ha : L.localization.a q = 1 :=
          (interior_subset : interior {x | L.localization.a x = 1} ⊆
            {x | L.localization.a x = 1}) hq
        exact L.localization.support_region
          (subset_tsupport _ (Function.mem_support.mpr (by rw [ha]; norm_num)))))
  have hreading : ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ O →
      L.localization.first i q = LocalizedData.physicalFirst e L i q := by
    intro i
    filter_upwards [L.first_ae_physical e i] with q hq
    intro hqO
    have ha : L.localization.a q = 1 :=
      (interior_subset : interior {x | L.localization.a x = 1} ⊆
        {x | L.localization.a x = 1}) hqO
    have he : L.localization.a =ᶠ[𝓝 q] fun _ ↦ 1 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hqO] with x hx
      exact hx
    have hda : fderiv ℝ L.localization.a q = 0 := by
      rw [he.fderiv_eq]
      exact fderiv_const_apply 1
    simpa only [HalfSpaceGreenMultiplier.mulFirst, ha, one_mul, hda,
      zero_apply, zero_mul, add_zero] using hq
  have hjoint := RiemannianRobinGreenConormal.divergence_and_conormal_of_ae_reading
    e metric C hb (C.centres L.base.P.chartIndex) L.base.P.modelPoint
      L.base.P.modelPoint_mem_frontier (fun _ ↦ 0) (n : M → ℝ) G
      (by simp) (Lp.memLp n) hphys L.localization.packet
      L.base.harmonic.chartRegion_open isOpen_interior hOW
      L.base.harmonic.chart_target L.base.harmonic.R.eta
      L.base.harmonic.R.eta_smooth L.base.harmonic.R.eta_compact
      L.base.harmonic.eta_support_chart heta hreading
  unfold I b
  simpa only [O, sub_zero, FullChartAffineWeakJet.halfSpaceBasis,
    RiemannianFullChartAffineWeakJet.halfSpaceBasis] using hjoint.2

/-- A finite cover by genuine Rellich plateaux, together with the proof that
every estimated normal-row trace is the restriction of one fixed global
`L²` conormal. -/
structure FiniteConormalEstimatedData
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (n : Lp ℝ 2 (boundaryMeasure e C metric hb)) where
  data : FinitePlateauEstimatedData e C hE S f G
  conormal : ∀ i,
    let L := data.localized i
    let O := interior {q | L.localization.a q = 1}
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O →
      -(∑ j, RiemannianChartFlux.fluxCoeff (I e) (b e)
          (C.centres L.base.P.chartIndex) 0 j
            (FullChartBoundaryParameter.physicalPoint e
              L.base.P.modelPoint (C.centres L.base.P.chartIndex) t) *
            L.localization.packet.firstTrace j t) =
        RiemannianBoundaryLength.density e metric L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) t *
          (n : M → ℝ) (FullChartBoundaryParameter.physicalPoint e
            L.base.P.modelPoint (C.centres L.base.P.chartIndex) t)

end SteklovLean.RiemannianPoissonHarmonicRellichConormal

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichConormal.LocalizedData.firstTrace_eq_global_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichConormal.LocalizedData.firstTrace_eq_global_conormal
