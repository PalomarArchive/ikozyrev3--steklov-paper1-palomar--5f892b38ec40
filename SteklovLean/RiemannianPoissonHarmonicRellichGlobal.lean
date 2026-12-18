module

public import SteklovLean.RiemannianPoissonHarmonicRellichConormal
public import SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover

@[expose] public section

/-!
# One global harmonic lift with its finite physical Rellich family

The global Green conormal and the local reverse Rellich packets must belong to
the same scalar and weak differential representatives.  This file performs
that assembly once, retaining the exact harmonic lift, boundary value,
source-free global Green identity, and finite physical Rellich cover.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRellichGlobal

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryFinitePeetreAssembly
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

/-- One datum-independent geometric cover supplies the same harmonic
representative to every local Rellich packet for every later `H³⁄²` datum. -/
theorem exists_uniform_harmonic_lift_finite_rellich_with_physical_trace
    [CompactSpace M]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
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
    ∃ U : RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover
        e metric C hb,
      ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
        (Q : Partition (I e) C P) (R : Plateau Q)
        (hE : Module.finrank ℝ E = 2) (scale : ℝ)
        (A : Localization e C metric hb P Q scale)
        (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
        ∃ w : RobinEnergyCompletion.Space (I e) dA ds,
        ∃ f : M → ℝ,
        ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
        ∃ n : Lp ℝ 2 ds,
        ∃ FC :
          RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
            e metric C hb hE (finiteBoundaryCompactRegion e C P).carrier f G n,
          RobinEnergyCompletion.boundary (I e) dA ds w =
            A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
          RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
            e dA ds w f G n ∧
          RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
            e metric C hb hE FC.data.u
              (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) ∧
          ∃ hr : FC.data.r = U.r, ∀ i : Fin FC.data.r,
            let j := Fin.cast hr i
            (FC.data.localized i).base.P = U.P j ∧
            (FC.data.localized i).base.err = U.err j ∧
            (FC.data.localized i).localization.a =
              (U.rellichCutoffs j).a ∧
            (FC.data.localized i).localization.C = U.sourceConstant j ∧
            FC.data.C₁ i = U.normalConstant j := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨U⟩ :=
    RiemannianPoissonHarmonicFixedRadiusCover.exists_uniformFixedRellichCover
      e metric C hb hcomponent hM
  refine ⟨U, ?_⟩
  intro r P Q R hE scale A v
  obtain ⟨_w₀, w, f, G, n, u, _hw, hboundary, _hcorrection,
    _hcorrectionData, _hload, hglobal, hidentified, hfixed, htrace⟩ :=
    U.joint_support P Q R hE scale A v
  let H := U.exists_finitePlateauEstimatedData e
    (finiteBoundaryCompactRegion e C P).isCompact_carrier u hidentified hfixed
  let F := H.choose
  have hF := H.choose_spec
  have hFu : F.u = u := hF.1
  let hr : F.r = U.r := hF.2.choose
  have hgeometry := hF.2.choose_spec
  let FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE (finiteBoundaryCompactRegion e C P).carrier f G n := {
    data := F
    conormal := fun i ↦
      RiemannianPoissonHarmonicRellichConormal.LocalizedData.firstTrace_eq_global_conormal
        e metric C hb (F.localized i) w n hglobal
  }
  refine ⟨w, f, G, n, FC, hboundary, hglobal, ?_, hr, ?_⟩
  · rw [hFu]
    exact htrace
  · exact hgeometry

/-- Every geometric `H³⁄²` harmonic lift carries, for the very same
physical representatives `f` and `G`, one finite family of absorption-small
Rellich packets whose estimates have already been rewritten in physical
variables. -/
theorem exists_harmonic_lift_finite_rellich_with_physical_trace
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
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
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n ∧
        ∃ FC :
          RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
            e metric C hb hE (finiteBoundaryCompactRegion e C P).carrier f G n,
          RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
            e metric C hb hE FC.data.u
              (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A v
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨w₀, w, f, G, n, u, hw, hboundary, hcorrection, hglobal,
      hdecomp, hcarrier, htrace⟩ :=
    RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green_with_physical_trace
      e metric C hb hcomponent hM P Q R hE scale A v
  obtain ⟨F, hFu⟩ :=
    RiemannianPoissonHarmonicRellichPatch.exists_finite_plateau_estimated_data_of_carrier
      e metric C hE (finiteBoundaryCompactRegion e C P).carrier
        (finiteBoundaryCompactRegion e C P).isCompact_carrier f G u
          hcarrier hb
  let FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE (finiteBoundaryCompactRegion e C P).carrier f G n := {
    data := F
    conormal := fun i ↦
      RiemannianPoissonHarmonicRellichConormal.LocalizedData.firstTrace_eq_global_conormal
        e metric C hb (F.localized i) w n hglobal
  }
  refine ⟨w₀, w, f, G, n, hw, hboundary, hcorrection, hglobal, FC, ?_⟩
  rw [hFu]
  exact htrace

/-- The Poisson value trace in every member of the final Rellich family is
the original physical boundary field on that patch's physical core. -/
theorem poissonGreen_valueTrace_reads_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi) (i : Fin FC.data.r) :
    let L := FC.data.localized i
    (L.base.paired.poissonGreen.valueTrace ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) =ᵐ[
      (boundaryMeasure e C metric hb).restrict
        (FullChartGlobalBoundaryMeasure.coreBoundary e C L.base.P)]
      (phi : M → ℝ) := by
  dsimp only
  let L := FC.data.localized i
  let x := RiemannianCompatibleWeakToW12.toWeak
    (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) FC.data.u
  obtain ⟨T, _hcompact, hreads, hreturn⟩ := htrace
  have hread := hreads L.base.P x
  rw [hreturn] at hread
  have hline := FC.data.poissonGreen_valueTrace_ae_patchTrace e i
  have hlocal :
      (L.base.paired.poissonGreen.valueTrace ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex)) =ᵐ[
        (boundaryMeasure e C metric hb).restrict
          (FullChartGlobalBoundaryMeasure.coreBoundary e C L.base.P)]
        (WeakW12GlobalTrace.patchTrace e (b e).addHaar C
            continuous_const (fun _ ↦ zero_lt_one) L.base.P x : ℝ → ℝ) ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) := by
    apply (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
      e C metric hb L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C L.base.P)
        (FullChartGlobalBoundaryMeasure.coreBoundary_subset_source e C L.base.P)
        (fun _ hp ↦ hp.2) _).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have hK := FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C L.base.P)
        (FullChartGlobalBoundaryMeasure.coreBoundary_subset_source e C L.base.P)
    filter_upwards [ae_restrict_of_ae hline,
      ae_restrict_mem hK.measurableSet] with t ht htK
    obtain ⟨p, hp, rfl⟩ := htK
    dsimp only [Function.comp_apply]
    rw [FullChartBoundaryTransition.physicalPoint_boundaryCoordinate
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier
        (FullChartGlobalBoundaryMeasure.coreBoundary_subset_source
          e C L.base.P hp) hp.2]
    exact ht
  exact hlocal.trans hread.symm

/-- The same Poisson trace reads the physical datum on the auxiliary
assembly core.  The proof reuses the analytic patch trace literally: only
the geometric core is replaced, and the original cutoff is one near that
whole core. -/
theorem poissonGreen_valueTrace_reads_physical_on_assembly
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi) (i : Fin FC.data.r) :
    let L := FC.data.localized i
    (L.base.paired.poissonGreen.valueTrace ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) =ᵐ[
      (boundaryMeasure e C metric hb).restrict
        (FullChartGlobalBoundaryMeasure.coreBoundary
          e C (FC.data.assemblyPatch i))]
      (phi : M → ℝ) := by
  dsimp only
  let F := FC.data
  let L := F.localized i
  let A := F.assemblyPatch i
  let B := L.assemblyTracePatch e A
    (F.assembly_anchor i) (F.assembly_chartIndex i)
      (F.assembly_core_subset_plateau i)
  let x := RiemannianCompatibleWeakToW12.toWeak
    (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) F.u
  obtain ⟨T, _hcompact, hreads, hreturn⟩ := htrace
  have hread := hreads B x
  rw [hreturn] at hread
  have hline := F.poissonGreen_valueTrace_ae_patchTrace e i
  have hsource : FullChartGlobalBoundaryMeasure.coreBoundary e C A ⊆
      (chartAt (EuclideanHalfSpace 2)
        (C.centres L.base.P.chartIndex)).source := by
    intro q hq
    have hs := FullChartGlobalBoundaryMeasure.coreBoundary_subset_source
      e C A hq
    rw [F.assembly_chartIndex i] at hs
    simpa only [extChartAt_source] using hs
  have hlocal :
      (L.base.paired.poissonGreen.valueTrace ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex)) =ᵐ[
        (boundaryMeasure e C metric hb).restrict
          (FullChartGlobalBoundaryMeasure.coreBoundary e C A)]
        (WeakW12GlobalTrace.patchTrace e (b e).addHaar C
            continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) := by
    apply (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
      e C metric hb L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C A)
        hsource (fun _ hp ↦ hp.2) _).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have hK := FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C A)
        hsource
    filter_upwards [ae_restrict_of_ae hline,
      ae_restrict_mem hK.measurableSet] with t ht htK
    obtain ⟨p, hp, rfl⟩ := htK
    dsimp only [Function.comp_apply]
    rw [FullChartBoundaryTransition.physicalPoint_boundaryCoordinate
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier (hsource hp) hp.2]
    simpa only [B, A, L, F, x,
      RiemannianPoissonHarmonicRellichPatch.LocalizedData.assemblyTracePatch,
      FullChartFiniteBoundaryCover.Patch.modelPoint,
      WeakW12GlobalTrace.patchTrace] using ht
  have hread' :
      ((WeakW12GlobalTrace.patchTrace e (b e).addHaar C
          continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) =ᵐ[
        (boundaryMeasure e C metric hb).restrict
          (FullChartGlobalBoundaryMeasure.coreBoundary e C A)]
        (phi : M → ℝ) := by
    change (phi : M → ℝ) =ᵐ[
      (boundaryMeasure e C metric hb).restrict
        (FullChartGlobalBoundaryMeasure.coreBoundary e C A)]
      ((WeakW12GlobalTrace.patchTrace e (b e).addHaar C
          continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) at hread
    exact hread.symm
  exact hlocal.trans hread'

/-- The Poisson trace reads the physical datum on a core containing the
entire boundary support of the final compact Rellich multiplier. -/
theorem poissonGreen_valueTrace_reads_physical_on_packet_support
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi) (i : Fin FC.data.r) :
    let L := FC.data.localized i
    let B := L.supportTracePatch e
    (L.base.paired.poissonGreen.valueTrace ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) =ᵐ[
      (boundaryMeasure e C metric hb).restrict
        (FullChartGlobalBoundaryMeasure.coreBoundary e C B)]
      (phi : M → ℝ) := by
  dsimp only
  let F := FC.data
  let L := F.localized i
  let B := L.supportTracePatch e
  let x := RiemannianCompatibleWeakToW12.toWeak
    (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) F.u
  obtain ⟨T, _hcompact, hreads, hreturn⟩ := htrace
  have hread := hreads B x
  rw [hreturn] at hread
  have hline := F.poissonGreen_valueTrace_ae_patchTrace e i
  have hsource : FullChartGlobalBoundaryMeasure.coreBoundary e C B ⊆
      (chartAt (EuclideanHalfSpace 2)
        (C.centres L.base.P.chartIndex)).source := by
    intro q hq
    have hs := FullChartGlobalBoundaryMeasure.coreBoundary_subset_source
      e C B hq
    simpa only [B,
      RiemannianPoissonHarmonicRellichPatch.LocalizedData.supportTracePatch,
      extChartAt_source] using hs
  have hlocal :
      (L.base.paired.poissonGreen.valueTrace ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex)) =ᵐ[
        (boundaryMeasure e C metric hb).restrict
          (FullChartGlobalBoundaryMeasure.coreBoundary e C B)]
        (WeakW12GlobalTrace.patchTrace e (b e).addHaar C
            continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
          FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
            (C.centres L.base.P.chartIndex) := by
    apply (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
      e C metric hb L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C B)
        hsource (fun _ hp ↦ hp.2) _).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have hK := FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        (FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C B) hsource
    filter_upwards [ae_restrict_of_ae hline,
      ae_restrict_mem hK.measurableSet] with t ht htK
    obtain ⟨p, hp, rfl⟩ := htK
    dsimp only [Function.comp_apply]
    rw [FullChartBoundaryTransition.physicalPoint_boundaryCoordinate
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier (hsource hp) hp.2]
    simpa only [B, L, F, x,
      RiemannianPoissonHarmonicRellichPatch.LocalizedData.supportTracePatch,
      FullChartFiniteBoundaryCover.Patch.modelPoint,
      WeakW12GlobalTrace.patchTrace] using ht
  have hread' :
      ((WeakW12GlobalTrace.patchTrace e (b e).addHaar C
          continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) =ᵐ[
        (boundaryMeasure e C metric hb).restrict
          (FullChartGlobalBoundaryMeasure.coreBoundary e C B)]
        (phi : M → ℝ) := by
    change (phi : M → ℝ) =ᵐ[
      (boundaryMeasure e C metric hb).restrict
        (FullChartGlobalBoundaryMeasure.coreBoundary e C B)]
      ((WeakW12GlobalTrace.patchTrace e (b e).addHaar C
          continuous_const (fun _ ↦ zero_lt_one) B x : ℝ → ℝ) ∘
        FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex)) at hread
    exact hread.symm
  exact hlocal.trans hread'

/-- Multiplication by the final compact Rellich cutoff turns the local
physical reading on its support core into a global line-a.e. identity. -/
theorem cutoff_poissonGreen_valueTrace_eq_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi) (i : Fin FC.data.r) :
    let L := FC.data.localized i
    (fun t ↦ L.localization.a (boundaryPoint t) *
      L.base.paired.poissonGreen.valueTrace t) =ᵐ[volume]
    fun t ↦ L.localization.a (boundaryPoint t) *
      (phi : M → ℝ) (FullChartBoundaryParameter.physicalPoint e
        L.base.P.modelPoint (C.centres L.base.P.chartIndex) t) := by
  dsimp only
  let F := FC.data
  let L := F.localized i
  let B := L.supportTracePatch e
  let K := FullChartGlobalBoundaryMeasure.coreBoundary e C B
  let D := FullChartBoundaryTransition.boundaryCoordinate
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex) '' K
  have hK : IsCompact K :=
    FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C B
  have hsource : K ⊆
      (chartAt (EuclideanHalfSpace 2)
        (C.centres L.base.P.chartIndex)).source := by
    intro q hq
    have hs := FullChartGlobalBoundaryMeasure.coreBoundary_subset_source
      e C B hq
    simpa only [B,
      RiemannianPoissonHarmonicRellichPatch.LocalizedData.supportTracePatch,
      extChartAt_source] using hs
  have hD : D ⊆ FullChartBoundaryParameter.parameterDomain
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) := by
    rintro _ ⟨q, hq, rfl⟩
    exact FullChartBoundaryTransition.boundaryCoordinate_mem_domain
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier (hsource hq) hq.2
  have hphysical := poissonGreen_valueTrace_reads_physical_on_packet_support
    e metric C hb FC phi htrace i
  have hparam := (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
    e C metric hb L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      L.base.P.modelPoint_mem_frontier hK hsource (fun _ hq ↦ hq.2)
      (fun q ↦
        (L.base.paired.poissonGreen.valueTrace ∘
          FullChartBoundaryTransition.boundaryCoordinate
            e L.base.P.modelPoint (C.centres L.base.P.chartIndex)) q =
              (phi : M → ℝ) q)).mp hphysical
  have hparam' :
      (L.base.paired.poissonGreen.valueTrace : ℝ → ℝ) =ᵐ[
        RiemannianBoundaryLengthMeasure.lengthMeasure
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric D]
        (phi : M → ℝ) ∘ FullChartBoundaryParameter.physicalPoint
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) := by
    have hDc : IsCompact D :=
      FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) hK hsource
    have hmemD : ∀ᵐ t ∂RiemannianBoundaryLengthMeasure.lengthMeasure
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric D,
        t ∈ D := by
      unfold RiemannianBoundaryLengthMeasure.lengthMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hDc.measurableSet)
    filter_upwards [hparam, hmemD] with t ht htD
    dsimp only [Function.comp_apply] at ht ⊢
    rw [FullChartBoundaryTransition.boundaryCoordinate_physicalPoint
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) (hD htD)] at ht
    exact ht
  have hDc : IsCompact D :=
    FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) hK hsource
  have hvolumeD :
      (L.base.paired.poissonGreen.valueTrace : ℝ → ℝ) =ᵐ[volume.restrict D]
        (phi : M → ℝ) ∘ FullChartBoundaryParameter.physicalPoint
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) :=
    (RiemannianBoundaryLengthMeasure.ae_lengthMeasure_iff
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric
        L.base.P.modelPoint_mem_frontier hDc.measurableSet hD _).mp hparam'
  have hvolume := (ae_restrict_iff' hDc.measurableSet).mp hvolumeD
  have hsupport : tsupport
      (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) ⊆ D := by
    intro t ht
    have ht' : boundaryPoint t ∈ tsupport L.localization.a :=
      (tsupport_comp_subset_preimage L.localization.a
        HalfSpaceWeakTraceOperator.continuous_boundaryPoint) ht
    have hp : FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) t ∈ L.physicalBoundarySupport e :=
      ⟨t, ht', rfl⟩
    have hplateau : ∀ x ∈ tsupport L.localization.a,
        L.base.P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart
            e C L.base.P).symm x) = 1 := by
      intro x hx
      exact L.patch_one x (L.localization.support_region hx)
    have hbparam := BoundaryPatchParameterSupport.support_boundary_mem_buffer
      e C L.base.P L.localization.a hplateau ht'
    have hpd : t ∈ FullChartBoundaryParameter.parameterDomain
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) :=
      FullChartBoundaryBuffer.boundaryParameters_subset_domain
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
          L.base.P.buffer_subset_target hbparam
    refine ⟨FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) t, ?_, ?_⟩
    · refine ⟨?_, FullChartBoundaryParameter.physicalPoint_isBoundaryPoint
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
          L.base.P.modelPoint_mem_frontier hpd⟩
      exact Or.inr hp
    · exact FullChartBoundaryTransition.boundaryCoordinate_physicalPoint
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) hpd
  filter_upwards [hvolume] with t ht
  by_cases htD : t ∈ D
  · exact congrArg (fun x : ℝ ↦ L.localization.a (boundaryPoint t) * x)
      (ht htD)
  · have ha : L.localization.a (boundaryPoint t) = 0 := by
      change (fun s : ℝ ↦ L.localization.a (boundaryPoint s)) t = 0
      exact image_eq_zero_of_notMem_tsupport
        (f := fun s : ℝ ↦ L.localization.a (boundaryPoint s))
        (fun hs ↦ htD (hsupport hs))
    rw [ha, zero_mul, zero_mul]

/-- Multiplication by the actual partition weight upgrades the preceding
core reading to a global line-a.e. equality.  Outside the assembly core's
parameter image the weight vanishes, so no choice of physical
representative is made there. -/
theorem weighted_poissonGreen_valueTrace_eq_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : RiemannianGlobalBoundaryMeasure.BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    (Q : Partition (I e) C FC.data.assemblyPatch)
    (i : Fin FC.data.r) :
    (fun t ↦ FullChartBoundaryLocalizationSystem.weight
        e C FC.data.assemblyPatch Q i t *
          (FC.data.localized i).base.paired.poissonGreen.valueTrace t) =ᵐ[volume]
      fun t ↦ FullChartBoundaryLocalizationSystem.weight
        e C FC.data.assemblyPatch Q i t *
          (phi : M → ℝ)
            (FullChartBoundaryParameter.physicalPoint e
              (FC.data.localized i).base.P.modelPoint
                (C.centres (FC.data.localized i).base.P.chartIndex) t) := by
  let F := FC.data
  let L := F.localized i
  let A := F.assemblyPatch i
  let K := FullChartGlobalBoundaryMeasure.coreBoundary e C A
  let D := FullChartBoundaryTransition.boundaryCoordinate
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex) '' K
  have hK : IsCompact K :=
    FullChartGlobalBoundaryMeasure.isCompact_coreBoundary e C A
  have hsource : K ⊆
      (chartAt (EuclideanHalfSpace 2)
        (C.centres L.base.P.chartIndex)).source := by
    intro q hq
    have hs := FullChartGlobalBoundaryMeasure.coreBoundary_subset_source
      e C A hq
    rw [F.assembly_chartIndex i] at hs
    simpa only [extChartAt_source] using hs
  have hD : D ⊆ FullChartBoundaryParameter.parameterDomain
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) := by
    rintro _ ⟨q, hq, rfl⟩
    exact FullChartBoundaryTransition.boundaryCoordinate_mem_domain
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
        L.base.P.modelPoint_mem_frontier (hsource hq) hq.2
  have hphysical := poissonGreen_valueTrace_reads_physical_on_assembly
    e metric C hb FC phi htrace i
  have hparam := (RiemannianBoundaryPieceL2.ae_physicalPoint_iff
    e C metric hb L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      L.base.P.modelPoint_mem_frontier hK hsource (fun _ hq ↦ hq.2)
      (fun q ↦
        (L.base.paired.poissonGreen.valueTrace ∘
          FullChartBoundaryTransition.boundaryCoordinate
            e L.base.P.modelPoint (C.centres L.base.P.chartIndex)) q =
              (phi : M → ℝ) q)).mp hphysical
  have hparam' :
      (L.base.paired.poissonGreen.valueTrace : ℝ → ℝ) =ᵐ[
        RiemannianBoundaryLengthMeasure.lengthMeasure
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric D]
        (phi : M → ℝ) ∘ FullChartBoundaryParameter.physicalPoint
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) := by
    have hDc : IsCompact D :=
      FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) hK hsource
    have hmemD : ∀ᵐ t ∂RiemannianBoundaryLengthMeasure.lengthMeasure
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric D,
        t ∈ D := by
      unfold RiemannianBoundaryLengthMeasure.lengthMeasure
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hDc.measurableSet)
    filter_upwards [hparam, hmemD]
      with t ht htD
    dsimp only [Function.comp_apply] at ht ⊢
    rw [FullChartBoundaryTransition.boundaryCoordinate_physicalPoint
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) (hD htD)] at ht
    exact ht
  have hDc : IsCompact D :=
    FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) hK hsource
  have hvolumeD :
      (L.base.paired.poissonGreen.valueTrace : ℝ → ℝ) =ᵐ[volume.restrict D]
        (phi : M → ℝ) ∘ FullChartBoundaryParameter.physicalPoint
          e L.base.P.modelPoint (C.centres L.base.P.chartIndex) :=
    (RiemannianBoundaryLengthMeasure.ae_lengthMeasure_iff
      e L.base.P.modelPoint (C.centres L.base.P.chartIndex) metric
        L.base.P.modelPoint_mem_frontier hDc.measurableSet hD _).mp hparam'
  have hvolume := (ae_restrict_iff' hDc.measurableSet).mp hvolumeD
  have hsupport : tsupport (FullChartBoundaryLocalizationSystem.weight
      e C F.assemblyPatch Q i) ⊆ D := by
    have hs := FullChartBoundaryLocalizationSystem.support_weight
      e C F.assemblyPatch Q i
    rw [F.assembly_modelPoint i, F.assembly_chartIndex i] at hs
    exact hs
  filter_upwards [hvolume] with t ht
  by_cases htD : t ∈ D
  · exact congrArg
      (fun x : ℝ ↦ FullChartBoundaryLocalizationSystem.weight
        e C F.assemblyPatch Q i t * x) (ht htD)
  · have hw : FullChartBoundaryLocalizationSystem.weight
        e C F.assemblyPatch Q i t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs ↦ htD (hsupport hs))
    rw [hw, zero_mul, zero_mul]

/-- The finite Rellich family itself supplies a subordinate smooth
partition and a genuine physical boundary localization whose partition
cores lie in the unit plateaux of the retained Rellich cutoffs. -/
theorem exists_rellich_assembly_localization
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (F : RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData
      e C hE S f G) :
    ∃ (Q : Partition (I e) C F.assemblyPatch) (scale : ℝ)
      (A : Localization e C metric hb F.assemblyPatch Q scale),
      ∀ i q, q ∈ (F.assemblyPatch i).core →
        (F.localized i).localization.a
          ((FullChartBoundaryNormalizedCoefficient.centeredChart
              e C (F.assemblyPatch i))
            (extChartAt (I e)
              (C.centres (F.assemblyPatch i).chartIndex) q)) = 1 := by
  classical
  obtain ⟨Q⟩ := FullChartBoundaryPartition.exists_partition
    (I e) C F.assemblyPatch F.assembly_cover
  obtain ⟨base, hbase, _hzero, hwindow⟩ :=
    BoundaryPatchCommonWindow.exists_common_window
      e C F.assemblyPatch 0
  have hscale : 0 < 3 * base := by positivity
  have hmid (i : Fin F.r) (t : ℝ)
      (ht : t ∈ FullChartBoundaryTransition.boundaryCoordinate
        e (F.assemblyPatch i).modelPoint
          (C.centres (F.assemblyPatch i).chartIndex) ''
            FullChartGlobalBoundaryMeasure.coreBoundary
              e C (F.assemblyPatch i)) :
      |t| < (3 * base) * Real.pi / 2 := by
    have h := hwindow i ht
    have hab : |t| ≤ base * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    nlinarith [mul_pos hbase Real.pi_pos]
  obtain ⟨A⟩ := RiemannianPhysicalSobolevSpace.exists_localization
    e C metric hb F.assemblyPatch Q (3 * base) hscale hmid
  exact ⟨Q, 3 * base, A,
    F.assembly_core_one_centeredChart e⟩

set_option maxHeartbeats 10000000 in
/-- Compatibility wrapper retaining the earlier public interface. -/
theorem exists_harmonic_lift_finite_rellich
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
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
    ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
      (Q : Partition (I e) C P) (R : Plateau Q)
      (hE : Module.finrank ℝ E = 2) (scale : ℝ)
      (A : Localization e C metric hb P Q scale)
      (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
      ∃ w₀ w : RobinEnergyCompletion.Space (I e) dA ds,
      ∃ f : M → ℝ,
      ∃ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      ∃ n : Lp ℝ 2 ds,
        w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
        RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n ∧
        Nonempty
          (RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
            e metric C hb hE (finiteBoundaryCompactRegion e C P).carrier f G n) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    r P Q R hE scale A v
  obtain ⟨w₀, w, f, G, n, hw, hboundary, hcorrection, hglobal, FC, _htrace⟩ :=
    exists_harmonic_lift_finite_rellich_with_physical_trace
      e metric C hb hcomponent hM P Q R hE scale A v
  exact ⟨w₀, w, f, G, n, hw, hboundary, hcorrection, hglobal, ⟨FC⟩⟩

end SteklovLean.RiemannianPoissonHarmonicRellichGlobal

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_uniform_harmonic_lift_finite_rellich_with_physical_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_uniform_harmonic_lift_finite_rellich_with_physical_trace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_harmonic_lift_finite_rellich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_harmonic_lift_finite_rellich

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_harmonic_lift_finite_rellich_with_physical_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_harmonic_lift_finite_rellich_with_physical_trace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical_on_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical_on_assembly

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical_on_packet_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.poissonGreen_valueTrace_reads_physical_on_packet_support

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.cutoff_poissonGreen_valueTrace_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.cutoff_poissonGreen_valueTrace_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.weighted_poissonGreen_valueTrace_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.weighted_poissonGreen_valueTrace_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_rellich_assembly_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichGlobal.exists_rellich_assembly_localization
