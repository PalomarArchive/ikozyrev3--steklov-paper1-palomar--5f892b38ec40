module

public import SteklovLean.RiemannianPoissonHarmonicDifferenceGreen
public import SteklovLean.RiemannianBoundarySmallFluxCover
public import SteklovLean.RiemannianRellichSourceNorm
public import SteklovLean.BoundaryPatchParameterSupport

@[expose] public section

/-!
# A small Rellich patch carrying the physical harmonic Green packet

This file chooses the coefficient-small boundary patch before constructing
the paired Poisson/correction packet.  Consequently the chart index and
center used by the harmonic packet are definitionally those of the patch to
which the existing normalized Rellich estimates apply.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRellichPatch

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPoissonBoundaryGreenBridge
open RiemannianPoissonHarmonicDifferenceGreen
open RiemannianPoissonCommonBoundaryGreen
open RiemannianRellichSourceNorm
open RiemannianBoundaryGreenTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e
abbrev X (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) := UniformSpace.Completion
  (RiemannianCompatibleWeakW22.CompatibleWeakW22
    (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)))

/-- One absorption-small geometric patch together with the harmonic Green
packet built in exactly its chart and at exactly its model center. -/
structure Data
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (p : M) where
  P : Patch (I e) C
  err : ℝ
  anchor : P.anchor.val = p
  cutoff_range : ∀ x, P.cutoff x ∈ Set.Icc (0 : ℝ) 1
  error_nonneg : 0 ≤ err
  coefficient_close : ∀ y ∈ P.buffer, ∀ i j : Fin 2,
    ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P y i j -
      RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err
  absorption :
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2
  paired : PairedBoundaryGreen e C hE S f G P.chartIndex P.modelPoint
  paired_buffer : paired.K = P.buffer
  paired_cutoff : paired.psi = P.cutoff
  harmonic : RiemannianPoissonHarmonicDifferenceGreen.Data
    e C hE S f G P.chartIndex P.modelPoint paired

/-- The Poisson value trace retained by a Rellich patch is exactly the
canonical weak trace built from that same patch's buffer and cutoff. -/
theorem Data.poissonGreen_valueTrace_ae_patchTrace
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (D : Data e C hE S f G p) :
    D.paired.poissonGreen.valueTrace =ᵐ[volume]
      (WeakW12GlobalTrace.patchTrace
        e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
          continuous_const (fun _ ↦ zero_lt_one) D.P
            (RiemannianCompatibleWeakToW12.toWeak
              (I e)
              (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
              (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) C
              (fun _ : M ↦ 1) 0 hE continuous_const
              (fun _ ↦ zero_lt_one) D.paired.u) : ℝ → ℝ) := by
  have h := D.paired.poissonGreen_valueTrace_ae e
  simpa only [WeakW12GlobalTrace.patchTrace, D.paired_buffer,
    D.paired_cutoff] using h

/-- The same small patch with a second cutoff supported simultaneously in
the harmonicity region and in the unit plateau of the patch cutoff. -/
structure LocalizedData
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (p : M) where
  base : Data e C hE S f G p
  V : Set CoordinatePlane
  V_open : IsOpen V
  center_mem : centeredMap e base.P.modelPoint base.P.modelPoint ∈ V
  V_subset_harmonic : V ⊆ base.harmonic.R.U
  patch_one : ∀ x ∈ V,
    base.P.cutoff ((centeredMap e base.P.modelPoint).symm x) = 1
  localization : CompactLocalization
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (base.paired.poissonGreen) base.harmonic.Qc.Q)
    (fluxCoefficient e C base.P.chartIndex base.P.modelPoint
      base.harmonic.R.eta)
    V (centeredMap e base.P.modelPoint base.P.modelPoint)

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- A retained harmonic decomposition supplies such a Rellich-ready packet
at every physical boundary point.  The small patch is chosen first, so the
later analytic constants do not depend on any Green representative. -/
theorem exists_data
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
        e C hE S f G →
    ∀ p : M, p ∈ (I e).boundary M →
      Nonempty (Data e C hE S f G p) := by
  intro instMetric instContinuous instContDiff C hE S hS f G hdecomp p hp
  obtain ⟨P, err, hanchor, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded e C hp
  obtain ⟨D, hbuffer, hcutoff⟩ :=
    exists_paired_boundary_green_of_patch e C hE S f G hdecomp P
  obtain ⟨H⟩ := RiemannianPoissonHarmonicDifferenceGreen.exists_data
    e g C hE S hS f G P.chartIndex P.modelPoint
      P.modelPoint_mem_frontier P.modelPoint_mem_target D
  exact ⟨{
    P := P
    err := err
    anchor := hanchor
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    paired := D
    paired_buffer := hbuffer
    paired_cutoff := hcutoff
    harmonic := H
  }⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- The pointwise Rellich construction with one prescribed identified
Poisson carrier. -/
theorem exists_data_of_carrier
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (u : X e C hE), IsPoissonCarrier e C hE S f G u →
    ∀ p : M, p ∈ (I e).boundary M →
      ∃ D : Data e C hE S f G p, D.paired.u = u := by
  intro instMetric instContinuous instContDiff C hE S hS f G u hu p hp
  obtain ⟨P, err, hanchor, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded e C hp
  obtain ⟨D, hcarrier, hbuffer, hcutoff⟩ :=
    exists_paired_boundary_green_of_patch_of_carrier
      e C hE S f G u hu P
  obtain ⟨H⟩ := RiemannianPoissonHarmonicDifferenceGreen.exists_data
    e g C hE S hS f G P.chartIndex P.modelPoint
      P.modelPoint_mem_frontier P.modelPoint_mem_target D
  exact ⟨{
    P := P
    err := err
    anchor := hanchor
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    paired := D
    paired_buffer := hbuffer
    paired_cutoff := hcutoff
    harmonic := H
  }, hcarrier⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Build the harmonic packet in a prescribed absorption-small patch.  The
result retains literal equality with that patch, which is needed when a
finite cover has already been selected. -/
theorem exists_data_of_patch
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
        e C hE S f G →
    ∀ (P : Patch (I e) C) (err : ℝ),
      (∀ x, P.cutoff x ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ err →
      (∀ y ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P y i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err) →
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2 →
      ∃ D : Data e C hE S f G P.anchor.val, D.P = P := by
  intro instMetric instContinuous instContDiff C hE S hS f G hdecomp P err
    hcut herr hclose hsmall
  obtain ⟨D, hbuffer, hcutoff⟩ :=
    exists_paired_boundary_green_of_patch e C hE S f G hdecomp P
  obtain ⟨H⟩ := RiemannianPoissonHarmonicDifferenceGreen.exists_data
    e g C hE S hS f G P.chartIndex P.modelPoint
      P.modelPoint_mem_frontier P.modelPoint_mem_target D
  exact ⟨{
    P := P
    err := err
    anchor := rfl
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    paired := D
    paired_buffer := hbuffer
    paired_cutoff := hcutoff
    harmonic := H
  }, rfl⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- The prescribed-patch construction with an explicitly fixed Poisson
carrier. This lets every member of a later finite family retain the same
completed intrinsic element. -/
theorem exists_data_of_patch_of_carrier
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (u : X e C hE), IsPoissonCarrier e C hE S f G u →
    ∀ (P : Patch (I e) C) (err : ℝ),
      (∀ x, P.cutoff x ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ err →
      (∀ y ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P y i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err) →
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2 →
      ∃ D : Data e C hE S f G P.anchor.val,
        D.P = P ∧ D.paired.u = u := by
  intro instMetric instContinuous instContDiff C hE S hS f G u hu P err
    hcut herr hclose hsmall
  obtain ⟨D, hcarrier, hbuffer, hcutoff⟩ :=
    exists_paired_boundary_green_of_patch_of_carrier
      e C hE S f G u hu P
  obtain ⟨H⟩ := RiemannianPoissonHarmonicDifferenceGreen.exists_data
    e g C hE S hS f G P.chartIndex P.modelPoint
      P.modelPoint_mem_frontier P.modelPoint_mem_target D
  exact ⟨{
    P := P
    err := err
    anchor := rfl
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    paired := D
    paired_buffer := hbuffer
    paired_cutoff := hcutoff
    harmonic := H
  }, rfl, hcarrier⟩

/-- Refine a Rellich-ready patch by the compact inner localization on which
both the harmonic equation and the patch's genuine metric coefficient are
valid, retaining the exact parent object rather than only its parameters. -/
theorem Data.exists_localized_with_base
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (D : Data e C hE S f G p) :
    ∃ L : LocalizedData e C hE S f G p, L.base = D := by
  let T := centeredMap e D.P.modelPoint
  let W : Set CoordinatePlane :=
    interior {x | D.P.cutoff (T.symm x) = 1}
  have hWopen : IsOpen W := isOpen_interior
  have hanchorCore : D.P.anchor.val ∈ D.P.core :=
    D.P.region_subset_core D.P.anchor_mem_region
  have hcutModel : D.P.cutoff =ᶠ[𝓝 D.P.modelPoint] 1 := by
    simpa only [Patch.modelPoint] using
      D.P.cutoff_one_on_core D.P.anchor.val hanchorCore
  have hcutCentered :
      (fun x ↦ D.P.cutoff (T.symm x)) =ᶠ[𝓝 (T D.P.modelPoint)] fun _ ↦ 1 := by
    have hT : Tendsto T.symm (𝓝 (T D.P.modelPoint)) (𝓝 D.P.modelPoint) := by
      simpa only [Homeomorph.symm_apply_apply] using
        T.symm.continuous.tendsto (T D.P.modelPoint)
    filter_upwards [hcutModel.comp_tendsto hT] with x hx
    simpa only [Function.comp_apply, Pi.one_apply] using hx
  have hcenterW : T D.P.modelPoint ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    exact hcutCentered
  let V := D.harmonic.R.U ∩ W
  have hVopen : IsOpen V := D.harmonic.R.U_open.inter hWopen
  have hcenterV : T D.P.modelPoint ∈ V :=
    ⟨D.harmonic.R.center_mem, hcenterW⟩
  have hsourceFree := D.harmonic.sourceFree.mono (V := V) inter_subset_left
  obtain ⟨L⟩ := hsourceFree.exists_compactLocalization
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (D.paired.poissonGreen) D.harmonic.Qc.Q)
    (fluxCoefficient e C D.P.chartIndex D.P.modelPoint D.harmonic.R.eta)
    hVopen D.harmonic.coefficient_regular hcenterV
  exact ⟨{
    base := D
    V := V
    V_open := hVopen
    center_mem := hcenterV
    V_subset_harmonic := inter_subset_left
    patch_one := fun x hx ↦ by
      have h := interior_subset
        (s := {y : CoordinatePlane | D.P.cutoff (T.symm y) = 1}) hx.2
      change D.P.cutoff (T.symm x) = 1 at h
      simpa only [T] using h
    localization := L
  }, rfl⟩

/-- Propositional wrapper for `Data.exists_localized_with_base`. -/
theorem Data.exists_localized
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (D : Data e C hE S f G p) :
    Nonempty (LocalizedData e C hE S f G p) := by
  obtain ⟨L, _⟩ := D.exists_localized_with_base e
  exact ⟨L⟩

/-- The physical chart neighborhood on which the final compact Rellich
cutoff is literally one.  This is the neighborhood that must be used for
the finite boundary cover; the larger geometric patch need not lie in the
cutoff plateau. -/
def LocalizedData.physicalPlateau
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : Set M :=
  let c := C.centres L.base.P.chartIndex
  let T := centeredMap e L.base.P.modelPoint
  (extChartAt (I e) c).source ∩
    (extChartAt (I e) c) ⁻¹'
      (T ⁻¹' interior {q | L.localization.a q = 1})

/-- The physical plateau is an actual open neighborhood. -/
theorem LocalizedData.isOpen_physicalPlateau
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    IsOpen (L.physicalPlateau e) := by
  let c := C.centres L.base.P.chartIndex
  let T := centeredMap e L.base.P.modelPoint
  unfold LocalizedData.physicalPlateau
  exact (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c)
    (isOpen_interior.preimage T.continuous)

/-- The anchor of a retained packet belongs to its physical plateau. -/
theorem LocalizedData.anchor_mem_physicalPlateau
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    L.base.P.anchor.val ∈ L.physicalPlateau e := by
  let c := C.centres L.base.P.chartIndex
  let T := centeredMap e L.base.P.modelPoint
  have hsource : L.base.P.anchor.val ∈ (extChartAt (I e) c).source :=
    L.base.P.core_subset_source
      (L.base.P.region_subset_core L.base.P.anchor_mem_region)
  have hcenter : T L.base.P.modelPoint ∈
      interior {q | L.localization.a q = 1} := by
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ q in 𝓝 (T L.base.P.modelPoint), L.localization.a q = 1
    filter_upwards [L.localization.one_near] with q hq
    simpa only [T, Pi.one_apply] using hq
  refine ⟨hsource, ?_⟩
  change T (extChartAt (I e) c L.base.P.anchor.val) ∈
    interior {q | L.localization.a q = 1}
  simpa only [Patch.modelPoint, c, T] using hcenter

/-- Shrink a second geometric patch inside the unit plateau of the final
Rellich cutoff, without changing its chart or model center.  This auxiliary
patch is used only for the boundary partition in the physical H¹ assembly;
the Green packet and its coefficient estimates remain those of `L.base.P`. -/
theorem LocalizedData.exists_assembly_patch
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∃ A : Patch (I e) C,
      A.anchor.val = L.base.P.anchor.val ∧
      A.chartIndex = L.base.P.chartIndex ∧
      A.modelPoint = L.base.P.modelPoint ∧
      (∀ q ∈ A.core,
        L.localization.a
          (centeredMap e L.base.P.modelPoint
            (extChartAt (I e) (C.centres A.chartIndex) q)) = 1) ∧
      A.core ⊆ L.physicalPlateau e := by
  let P := L.base.P
  let T := centeredMap e P.modelPoint
  let O : Set CoordinatePlane := interior {q | L.localization.a q = 1}
  have hcenterO : T P.modelPoint ∈ O := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ q in 𝓝 (T P.modelPoint), L.localization.a q = 1
    filter_upwards [L.localization.one_near] with q hq
    simpa only [T, Pi.one_apply] using hq
  have hbuffer : P.buffer ∈ 𝓝[range (I e)] P.modelPoint := by
    have hu := P.cutoff_one_on_core P.anchor.val
      (P.region_subset_core P.anchor_mem_region)
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hry
    exact P.support_range
      ⟨subset_tsupport P.cutoff (by change P.cutoff y ≠ 0; rw [hy]; norm_num), hry⟩
  have hopen : IsOpen (T ⁻¹' O) := isOpen_interior.preimage T.continuous
  have hpre0 : T ⁻¹' O ∈ 𝓝 P.modelPoint := hopen.mem_nhds hcenterO
  have hpre : T ⁻¹' O ∈ 𝓝[range (I e)] P.modelPoint :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hpre0
  let W : Set E := P.buffer ∩ T ⁻¹' O
  have hW : W ∈ 𝓝[range (I e)] P.modelPoint := inter_mem hbuffer hpre
  have hpSource : P.anchor.val ∈
      (extChartAt (I e) (C.centres P.chartIndex)).source :=
    P.core_subset_source (P.region_subset_core P.anchor_mem_region)
  obtain ⟨A, hAa, hAi, hAW, _hArange⟩ :=
    exists_patch_at_buffer_subset_bounded
      (I e) C P.anchor.property P.chartIndex hpSource hW
  have hAz : A.modelPoint = P.modelPoint := by
    simp only [Patch.modelPoint, hAi, hAa]
  have hcore (q : M) (hq : q ∈ A.core) :
      L.localization.a
        (centeredMap e P.modelPoint
          (extChartAt (I e) (C.centres A.chartIndex) q)) = 1 := by
    have hy := hAW (A.model_image_core_subset_buffer ⟨q, hq, rfl⟩)
    have hyO : T (extChartAt (I e) (C.centres A.chartIndex) q) ∈ O := hy.2
    exact (interior_subset : O ⊆ {x | L.localization.a x = 1}) hyO
  refine ⟨A, hAa, hAi, hAz, hcore, ?_⟩
  intro q hqcore
  have hqsource : q ∈
      (extChartAt (I e) (C.centres P.chartIndex)).source := by
    rw [← hAi]
    exact A.core_subset_source hqcore
  have hy := hAW (A.model_image_core_subset_buffer ⟨q, hqcore, rfl⟩)
  change q ∈
    (extChartAt (I e) (C.centres P.chartIndex)).source ∩
      (extChartAt (I e) (C.centres P.chartIndex)) ⁻¹'
        (T ⁻¹' O)
  refine ⟨hqsource, ?_⟩
  change T (extChartAt (I e) (C.centres P.chartIndex) q) ∈ O
  have hyO := hy.2
  change T (extChartAt (I e) (C.centres A.chartIndex) q) ∈ O at hyO
  simpa only [hAi] using hyO

/-- On every physical point of the final Rellich plateau, the cutoff of the
original Green patch is identically one in a whole model neighborhood. -/
theorem LocalizedData.base_cutoff_one_near_on_physicalPlateau
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p q : M} (L : LocalizedData e C hE S f G p)
    (hq : q ∈ L.physicalPlateau e) :
    L.base.P.cutoff =ᶠ[𝓝
      (extChartAt (I e) (C.centres L.base.P.chartIndex) q)] 1 := by
  let T := centeredMap e L.base.P.modelPoint
  have hopen : IsOpen (T ⁻¹'
      interior {x | L.localization.a x = 1}) :=
    isOpen_interior.preimage T.continuous
  have hmem : extChartAt (I e) (C.centres L.base.P.chartIndex) q ∈
      T ⁻¹' interior {x | L.localization.a x = 1} := hq.2
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have ha : L.localization.a (T y) = 1 :=
    (interior_subset : interior {x | L.localization.a x = 1} ⊆
      {x | L.localization.a x = 1}) hy
  have hs : T y ∈ tsupport L.localization.a :=
    subset_closure (by change L.localization.a (T y) ≠ 0; rw [ha]; norm_num)
  have hV := L.localization.support_region hs
  simpa only [T, Homeomorph.symm_apply_apply, Pi.one_apply] using
    L.patch_one (T y) hV

/-- The compact part of the physical boundary on which the final Rellich
cutoff can contribute.  Unlike the assembly core, this set contains the
whole boundary support of the packet multiplier. -/
def LocalizedData.physicalBoundarySupport
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : Set M :=
  FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
      (C.centres L.base.P.chartIndex) ''
    (boundaryPoint ⁻¹' tsupport L.localization.a)

/-- The boundary restriction of the retained planar cutoff is smooth on the
whole parameter line. -/
theorem LocalizedData.contDiff_cutoffLine
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) := by
  have hb : ContDiff ℝ ∞ boundaryPoint := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · simpa [boundaryPoint] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)))
    · simpa [boundaryPoint, Function.id_def] using
        (contDiff_id : ContDiff ℝ ∞ (fun t : ℝ ↦ t))
  exact L.localization.smooth.comp hb

/-- The boundary restriction of the retained planar cutoff has compact
support on the parameter line. -/
theorem LocalizedData.compact_cutoffLine
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    HasCompactSupport (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) := by
  let P := L.base.P
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have hsub : tsupport (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) ⊆
      FullChartBoundaryBuffer.boundaryParameters e P.modelPoint P.buffer := by
    intro t ht
    apply BoundaryPatchParameterSupport.support_boundary_mem_buffer e C P
      L.localization.a hplateau
    exact (tsupport_comp_subset_preimage L.localization.a
      HalfSpaceWeakTraceOperator.continuous_boundaryPoint) ht
  exact (FullChartBoundaryBuffer.isCompact_boundaryParameters
    e P.modelPoint P.compact_buffer).of_isClosed_subset
      (isClosed_tsupport _) hsub

/-- Every parameter where the retained cutoff can contribute belongs to the
valid boundary domain of its physical chart. -/
theorem LocalizedData.cutoffLine_support_subset_parameterDomain
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    tsupport (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) ⊆
      FullChartBoundaryParameter.parameterDomain e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) := by
  intro t ht
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      L.base.P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C L.base.P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have ht' : boundaryPoint t ∈ tsupport L.localization.a :=
    (tsupport_comp_subset_preimage L.localization.a
      HalfSpaceWeakTraceOperator.continuous_boundaryPoint) ht
  have hb := BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C L.base.P L.localization.a hplateau ht'
  exact FullChartBoundaryBuffer.boundaryParameters_subset_domain
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      L.base.P.buffer_subset_target hb

/-- The physical image used for the full packet support consists of genuine
boundary points. -/
theorem LocalizedData.physicalBoundarySupport_subset_boundary
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    L.physicalBoundarySupport e ⊆ (I e).boundary M := by
  rintro _ ⟨t, ht, rfl⟩
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      L.base.P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C L.base.P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have hb := BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C L.base.P L.localization.a hplateau ht
  exact FullChartBoundaryParameter.physicalPoint_isBoundaryPoint
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      L.base.P.modelPoint_mem_frontier
      (FullChartBoundaryBuffer.boundaryParameters_subset_domain
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
          L.base.P.buffer_subset_target hb)

/-- The physical support is large enough that pulling it back by the same
boundary chart recovers the entire line support of the packet cutoff. -/
theorem LocalizedData.cutoffLine_support_subset_coordinateImage
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    tsupport (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) ⊆
      FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) '' L.physicalBoundarySupport e := by
  intro t ht
  have ht' : boundaryPoint t ∈ tsupport L.localization.a :=
    (tsupport_comp_subset_preimage L.localization.a
      HalfSpaceWeakTraceOperator.continuous_boundaryPoint) ht
  refine ⟨FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
    (C.centres L.base.P.chartIndex) t, ⟨t, ht', rfl⟩, ?_⟩
  exact FullChartBoundaryTransition.boundaryCoordinate_physicalPoint
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      (L.cutoffLine_support_subset_parameterDomain e ht)

/-- The whole physical boundary support of a retained packet is compact. -/
theorem LocalizedData.isCompact_physicalBoundarySupport
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    IsCompact (L.physicalBoundarySupport e) := by
  let P := L.base.P
  let K : Set ℝ := boundaryPoint ⁻¹' tsupport L.localization.a
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have hKsub : K ⊆ FullChartBoundaryBuffer.boundaryParameters e P.modelPoint P.buffer := by
    intro t ht
    apply BoundaryPatchParameterSupport.support_boundary_mem_buffer e C P
      L.localization.a hplateau
    exact ht
  have hK : IsCompact K :=
    (FullChartBoundaryBuffer.isCompact_boundaryParameters
      e P.modelPoint P.compact_buffer).of_isClosed_subset
        ((isClosed_tsupport _).preimage
          HalfSpaceWeakTraceOperator.continuous_boundaryPoint) hKsub
  have hdomain : K ⊆ FullChartBoundaryParameter.parameterDomain e P.modelPoint
      (C.centres P.chartIndex) :=
    hKsub.trans (FullChartBoundaryBuffer.boundaryParameters_subset_domain
      e P.modelPoint (C.centres P.chartIndex) P.buffer_subset_target)
  have hcontinuous : ContinuousOn
      (FullChartBoundaryParameter.physicalPoint e P.modelPoint
        (C.centres P.chartIndex)) K := by
    intro t ht
    exact (FullChartBoundaryParameter.contMDiffAt_physicalPoint
      e P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
        (hdomain ht)).continuousAt.continuousWithinAt
  exact hK.image_of_continuousOn hcontinuous

/-- Every point in the boundary support lies in the chart source. -/
theorem LocalizedData.physicalBoundarySupport_subset_source
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    L.physicalBoundarySupport e ⊆
      (extChartAt (I e) (C.centres L.base.P.chartIndex)).source := by
  rintro _ ⟨t, ht, rfl⟩
  let P := L.base.P
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have hb := BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C P L.localization.a hplateau ht
  simpa only [P, extChartAt_source] using
    (FullChartBoundaryParameter.physicalPoint_mem_source
      e P.modelPoint (C.centres P.chartIndex)
        (FullChartBoundaryBuffer.boundaryParameters_subset_domain
          e P.modelPoint (C.centres P.chartIndex) P.buffer_subset_target hb))

/-- The original Poisson cutoff is one in a model neighborhood of every
point where the final packet multiplier can contribute on the boundary. -/
theorem LocalizedData.base_cutoff_one_near_on_physicalBoundarySupport
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p q : M} (L : LocalizedData e C hE S f G p)
    (hq : q ∈ L.physicalBoundarySupport e) :
    L.base.P.cutoff =ᶠ[𝓝
      (extChartAt (I e) (C.centres L.base.P.chartIndex) q)] 1 := by
  obtain ⟨t, ht, rfl⟩ := hq
  let P := L.base.P
  let T := centeredMap e P.modelPoint
  have hV : boundaryPoint t ∈ L.V := L.localization.support_region ht
  have he : extChartAt (I e) (C.centres P.chartIndex)
      (FullChartBoundaryParameter.physicalPoint e P.modelPoint
        (C.centres P.chartIndex) t) =
      FullChartBoundaryParameter.linePoint e P.modelPoint t := by
    apply FullChartBoundaryParameter.physicalPoint_coordinates
    have hplateau : ∀ x ∈ tsupport L.localization.a,
        P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1 := by
      intro x hx
      exact L.patch_one x (L.localization.support_region hx)
    have hb := BoundaryPatchParameterSupport.support_boundary_mem_buffer
      e C P L.localization.a hplateau ht
    exact FullChartBoundaryBuffer.boundaryParameters_subset_domain
      e P.modelPoint (C.centres P.chartIndex) P.buffer_subset_target hb
  rw [he]
  have hmem : T.symm (boundaryPoint t) ∈ T ⁻¹' L.V := by
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hV
  have hTV0 : T ⁻¹' L.V ∈ 𝓝 (T.symm (boundaryPoint t)) :=
    (L.V_open.preimage T.continuous).mem_nhds hmem
  have hline : FullChartBoundaryParameter.linePoint e P.modelPoint t =
      T.symm (boundaryPoint t) := by
    rw [FullChartBoundaryParameter.linePoint_eq_inverse_affine]
    rfl
  have hTV : T ⁻¹' L.V ∈ 𝓝
      (FullChartBoundaryParameter.linePoint e P.modelPoint t) := by
    rw [hline]
    exact hTV0
  filter_upwards [hTV] with y hy
  have h := L.patch_one (T y) hy
  change L.base.P.cutoff y = 1
  simpa only [T, P, Homeomorph.symm_apply_apply, Pi.one_apply] using h

/-- Reuse the analytic Green patch while enlarging its geometric core by
the complete boundary support of the final packet multiplier. -/
def LocalizedData.supportTracePatch
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : Patch (I e) C :=
  { L.base.P with
    core := L.base.P.core ∪ L.physicalBoundarySupport e
    compact_core := L.base.P.compact_core.union
      (L.isCompact_physicalBoundarySupport e)
    region_subset_core := L.base.P.region_subset_core.trans subset_union_left
    core_subset_source := union_subset L.base.P.core_subset_source
      (L.physicalBoundarySupport_subset_source e)
    cutoff_one_on_core := fun q hq ↦ hq.elim
      (fun h ↦ L.base.P.cutoff_one_on_core q h)
      (fun h ↦ L.base_cutoff_one_near_on_physicalBoundarySupport e h) }

/-- In the enlarged trace patch, the full line support is contained in the
coordinate image of the genuine compact boundary core. -/
theorem LocalizedData.cutoffLine_support_subset_supportTraceCore
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    tsupport (fun t : ℝ ↦ L.localization.a (boundaryPoint t)) ⊆
      FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) ''
          FullChartGlobalBoundaryMeasure.coreBoundary e C (L.supportTracePatch e) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := L.cutoffLine_support_subset_coordinateImage e ht
  exact ⟨q, ⟨Or.inr hq, L.physicalBoundarySupport_subset_boundary e hq⟩, rfl⟩

/-- Every boundary parameter at which the planar packet cutoff can
contribute lies in the coordinate image of the enlarged compact core.  This
stronger carrier statement also controls the packet's tangential first
trace. -/
theorem LocalizedData.boundaryCarrier_subset_supportTraceCore
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    boundaryPoint ⁻¹' tsupport L.localization.a ⊆
      FullChartBoundaryTransition.boundaryCoordinate e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) ''
          FullChartGlobalBoundaryMeasure.coreBoundary e C (L.supportTracePatch e) := by
  intro t ht
  let q := FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
    (C.centres L.base.P.chartIndex) t
  have hq : q ∈ L.physicalBoundarySupport e := ⟨t, ht, rfl⟩
  refine ⟨q, ⟨Or.inr hq, L.physicalBoundarySupport_subset_boundary e hq⟩, ?_⟩
  have hplateau : ∀ x ∈ tsupport L.localization.a,
      L.base.P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C L.base.P).symm x) = 1 := by
    intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  have hb := BoundaryPatchParameterSupport.support_boundary_mem_buffer
    e C L.base.P L.localization.a hplateau ht
  exact FullChartBoundaryTransition.boundaryCoordinate_physicalPoint
    e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
      (FullChartBoundaryBuffer.boundaryParameters_subset_domain
        e L.base.P.modelPoint (C.centres L.base.P.chartIndex)
          L.base.P.buffer_subset_target hb)

/-- Reuse the analytic cutoff, buffer and model center of the original
Green patch while replacing only its geometric core by an assembly core.
The resulting patch therefore has definitionally the same local trace
operator, but its reading theorem is valid on the assembly core. -/
def LocalizedData.assemblyTracePatch
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    (A : Patch (I e) C)
    (hanchor : A.anchor.val = L.base.P.anchor.val)
    (hindex : A.chartIndex = L.base.P.chartIndex)
    (hcore : A.core ⊆ L.physicalPlateau e) : Patch (I e) C :=
  { L.base.P with
    region := A.region
    core := A.core
    open_region := A.open_region
    compact_core := A.compact_core
    anchor_mem_region := by
      have h := A.anchor_mem_region
      rwa [hanchor] at h
    region_subset_core := A.region_subset_core
    core_subset_source := by
      intro q hq
      rw [← hindex]
      exact A.core_subset_source hq
    cutoff_one_on_core := fun q hq ↦
      L.base_cutoff_one_near_on_physicalPlateau e (hcore hq) }

@[simp] theorem LocalizedData.assemblyTracePatch_chartIndex
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    (A : Patch (I e) C) (hanchor) (hindex) (hcore) :
    (L.assemblyTracePatch e A hanchor hindex hcore).chartIndex =
      L.base.P.chartIndex := rfl

@[simp] theorem LocalizedData.assemblyTracePatch_modelPoint
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    (A : Patch (I e) C) (hanchor) (hindex) (hcore) :
    (L.assemblyTracePatch e A hanchor hindex hcore).modelPoint =
      L.base.P.modelPoint := rfl

/-- Every physical point of the plateau is read where the compact cutoff is
exactly one. -/
theorem LocalizedData.localization_one_on_physicalPlateau
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∀ x ∈ L.physicalPlateau e,
      L.localization.a
        (centeredMap e L.base.P.modelPoint
          (extChartAt (I e) (C.centres L.base.P.chartIndex) x)) = 1 := by
  intro x hx
  have h := hx.2
  change centeredMap e L.base.P.modelPoint
    (extChartAt (I e) (C.centres L.base.P.chartIndex) x) ∈
      interior {q | L.localization.a q = 1} at h
  exact (interior_subset :
    interior {q | L.localization.a q = 1} ⊆
      {q | L.localization.a q = 1}) h

/-- In the genuine boundary parameter of the retained chart, membership in
the physical plateau is exactly membership of `boundaryPoint t` in the unit
plateau of the compact localization. -/
theorem LocalizedData.physicalPoint_mem_physicalPlateau_iff
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) {t : ℝ}
    (ht : t ∈ FullChartBoundaryParameter.parameterDomain e
      L.base.P.modelPoint (C.centres L.base.P.chartIndex)) :
    FullChartBoundaryParameter.physicalPoint e L.base.P.modelPoint
        (C.centres L.base.P.chartIndex) t ∈ L.physicalPlateau e ↔
      boundaryPoint t ∈ interior {q | L.localization.a q = 1} := by
  let c := C.centres L.base.P.chartIndex
  let z := L.base.P.modelPoint
  let T := centeredMap e z
  have hs : FullChartBoundaryParameter.physicalPoint e z c t ∈
      (extChartAt (I e) c).source :=
    by
      simpa only [extChartAt_source] using
        (FullChartBoundaryParameter.physicalPoint_mem_source e z c ht)
  have hc : extChartAt (I e) c
      (FullChartBoundaryParameter.physicalPoint e z c t) =
        FullChartBoundaryParameter.linePoint e z t :=
    FullChartBoundaryParameter.physicalPoint_coordinates e z c ht
  have hT : T (FullChartBoundaryParameter.linePoint e z t) = boundaryPoint t := by
    simp only [T, centeredMap,
      FullChartBoundaryParameter.linePoint_eq_inverse_affine,
      Homeomorph.apply_symm_apply]
  constructor
  · intro h
    have hp := h.2
    change T (extChartAt (I e) c
      (FullChartBoundaryParameter.physicalPoint e z c t)) ∈
        interior {q | L.localization.a q = 1} at hp
    rwa [hc, hT] at hp
  · intro h
    refine ⟨hs, ?_⟩
    change T (extChartAt (I e) c
      (FullChartBoundaryParameter.physicalPoint e z c t)) ∈
        interior {q | L.localization.a q = 1}
    rwa [hc, hT]

/-- The physical scalar reading of the original harmonic representative in
the centered chart of a retained Rellich packet. -/
abbrev LocalizedData.physicalValue
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : CoordinatePlane → ℝ :=
  RiemannianFullChartScalarReading.scalar e C L.base.P.chartIndex
    L.base.paired.psi L.base.P.modelPoint f

/-- The physical covector reading of the original harmonic representative in
the centered chart of a retained Rellich packet. -/
abbrev LocalizedData.physicalFirst
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    Fin 2 → CoordinatePlane → ℝ :=
  fun i q ↦ InvariantFieldChartLimits.gradientFieldChartReading
    (I e) (RiemannianFullChartAffineWeakJet.halfSpaceBasis e)
      (C.centres L.base.P.chartIndex) G i
      ((centeredMap e L.base.P.modelPoint).symm q)

/-- On the support chosen for the final compact localization, the retained
unlocalized scalar is already the original physical scalar reading. -/
theorem LocalizedData.originalValue_ae_physical_on_support
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport L.localization.a →
        L.localization.originalValue q = LocalizedData.physicalValue e L q := by
  filter_upwards [L.base.harmonic.value_ae] with q hq
  intro hqa
  have hqV := L.localization.support_region hqa
  have hη : L.base.harmonic.R.eta q = 1 :=
    L.base.harmonic.R.eta_one q (L.V_subset_harmonic hqV)
  simpa only [HalfSpaceGreenMultiplier.mulValue, hη, one_mul] using hq

/-- On the same compact support, both retained first slots are the original
physical covector reading. -/
theorem LocalizedData.originalFirst_ae_physical_on_support
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (i : Fin 2) :
    ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport L.localization.a →
        L.localization.originalFirst i q =
          LocalizedData.physicalFirst e L i q := by
  filter_upwards [L.base.harmonic.first_ae i] with q hq
  intro hqa
  have hqV := L.localization.support_region hqa
  have hη : L.base.harmonic.R.eta q = 1 :=
    L.base.harmonic.R.eta_one q (L.V_subset_harmonic hqV)
  have hqeta : q ∈ tsupport L.base.harmonic.R.eta :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hη]; norm_num))
  have ht := hq hqeta
  change L.localization.originalFirst i q =
    LocalizedData.physicalFirst e L i q at ht
  exact ht

/-- On the final compact support the ambient Poisson cutoff is one, so the
physical scalar reading is the literal chart pullback of the global scalar
representative. -/
theorem LocalizedData.physicalValue_eq_on_support
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p)
    {q : CoordinatePlane} (hq : q ∈ tsupport L.localization.a) :
    LocalizedData.physicalValue e L q =
      f ((extChartAt (I e) (C.centres L.base.P.chartIndex)).symm
        ((centeredMap e L.base.P.modelPoint).symm q)) := by
  have hqV := L.localization.support_region hq
  have hpsi : L.base.paired.psi
      ((centeredMap e L.base.P.modelPoint).symm q) = 1 :=
    L.base.harmonic.R.psi_one q (L.V_subset_harmonic hqV)
  change L.base.paired.psi
      ((centeredMap e L.base.P.modelPoint).symm q) *
        f ((extChartAt (I e) (C.centres L.base.P.chartIndex)).symm
          ((centeredMap e L.base.P.modelPoint).symm q)) = _
  rw [hpsi, one_mul]

/-- The physical coordinate components of the global weak differential are
locally `L²` on the exact compact support used by the Rellich remainder. -/
theorem LocalizedData.physicalFirst_memLp_on_support
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (i : Fin 2) :
    MemLp (LocalizedData.physicalFirst e L i) 2
      ((volume.restrict upperHalfPlane).restrict
        (tsupport L.localization.a)) := by
  have horiginal : MemLp (L.localization.originalFirst i) 2
      (volume.restrict upperHalfPlane) :=
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (L.base.paired.poissonGreen)
        L.base.harmonic.Qc.Q).first_memLp i
  apply (horiginal.restrict (tsupport L.localization.a)).ae_eq
  have hsupport : MeasurableSet (tsupport L.localization.a) :=
    (isClosed_tsupport L.localization.a).measurableSet
  filter_upwards [ae_restrict_of_ae
      (LocalizedData.originalFirst_ae_physical_on_support e L i),
    ae_restrict_mem hsupport] with q hq hqS
  exact hq hqS

/-- The compact packet's value field is the literal compact localization of
the original physical scalar representative.  In particular no unrelated
coordinate representative is introduced by the Rellich construction. -/
theorem LocalizedData.value_ae_physical
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    L.localization.value =ᵐ[volume.restrict upperHalfPlane]
      HalfSpaceGreenMultiplier.mulValue L.localization.a
        (LocalizedData.physicalValue e L) := by
  have hv := L.base.harmonic.value_ae
  filter_upwards [hv] with q hq
  by_cases hqa : q ∈ tsupport L.localization.a
  · have hqV := L.localization.support_region hqa
    have hη : L.base.harmonic.R.eta q = 1 :=
      L.base.harmonic.R.eta_one q (L.V_subset_harmonic hqV)
    have hphysical : L.localization.originalValue q =
        LocalizedData.physicalValue e L q := by
      simpa only [HalfSpaceGreenMultiplier.mulValue, hη, one_mul] using hq
    simp only [CompactLocalization.value, HalfSpaceGreenMultiplier.mulValue,
      hphysical]
  · have ha : L.localization.a q = 0 :=
      image_eq_zero_of_notMem_tsupport hqa
    simp only [CompactLocalization.value, HalfSpaceGreenMultiplier.mulValue,
      ha, zero_mul]

/-- Both first slots of the compact packet are the exact Leibniz
localization of the original physical weak differential.  This is the
interior representative identity needed before invoking trace locality. -/
theorem LocalizedData.first_ae_physical
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (i : Fin 2) :
    L.localization.first i =ᵐ[volume.restrict upperHalfPlane]
      HalfSpaceGreenMultiplier.mulFirst L.localization.a
        (LocalizedData.physicalValue e L)
        (LocalizedData.physicalFirst e L) i := by
  have hv := L.base.harmonic.value_ae
  have hJ := L.base.harmonic.first_ae i
  filter_upwards [hv, hJ] with q hvq hJq
  by_cases hqa : q ∈ tsupport L.localization.a
  · have hqV := L.localization.support_region hqa
    have hη : L.base.harmonic.R.eta q = 1 :=
      L.base.harmonic.R.eta_one q (L.V_subset_harmonic hqV)
    have hvalue : L.localization.originalValue q =
        LocalizedData.physicalValue e L q := by
      simpa only [HalfSpaceGreenMultiplier.mulValue, hη, one_mul] using hvq
    have hqeta : q ∈ tsupport L.base.harmonic.R.eta :=
      subset_tsupport _ (Function.mem_support.mpr (by rw [hη]; norm_num))
    have hfirst : L.localization.originalFirst i q =
        LocalizedData.physicalFirst e L i q := by
      have ht := hJq hqeta
      change L.localization.originalFirst i q =
        LocalizedData.physicalFirst e L i q at ht
      exact ht
    simp only [CompactLocalization.first, HalfSpaceGreenMultiplier.mulFirst,
      hvalue, hfirst]
  · have ha : L.localization.a q = 0 :=
      image_eq_zero_of_notMem_tsupport hqa
    have hda : fderiv ℝ L.localization.a q (coordinateAxis i) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun x ↦ fderiv ℝ L.localization.a x (coordinateAxis i))
        (fun h ↦ hqa ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) h))
    simp only [CompactLocalization.first, HalfSpaceGreenMultiplier.mulFirst,
      ha, hda, zero_mul, zero_add]

/-- The entire zeroth/first-order compact mass left by the commutator source
is exactly the mass of the original physical scalar and covector readings on
the same support. -/
theorem LocalizedData.original_mass_eq_physical
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ((∫ x in tsupport L.localization.a,
        L.localization.originalValue x ^ 2
          ∂(volume.restrict upperHalfPlane)) +
      ∑ i, ∫ x in tsupport L.localization.a,
        L.localization.originalFirst i x ^ 2
          ∂(volume.restrict upperHalfPlane)) =
    ((∫ x in tsupport L.localization.a,
        LocalizedData.physicalValue e L x ^ 2
          ∂(volume.restrict upperHalfPlane)) +
      ∑ i, ∫ x in tsupport L.localization.a,
        LocalizedData.physicalFirst e L i x ^ 2
          ∂(volume.restrict upperHalfPlane)) := by
  have hmeas : MeasurableSet (tsupport L.localization.a) :=
    (isClosed_tsupport L.localization.a).measurableSet
  have hv :
      (∫ x in tsupport L.localization.a,
          L.localization.originalValue x ^ 2
            ∂(volume.restrict upperHalfPlane)) =
        ∫ x in tsupport L.localization.a,
          LocalizedData.physicalValue e L x ^ 2
            ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
        (LocalizedData.originalValue_ae_physical_on_support e L),
      ae_restrict_mem hmeas] with x hx hxS
    rw [hx hxS]
  have hJ (i : Fin 2) :
      (∫ x in tsupport L.localization.a,
          L.localization.originalFirst i x ^ 2
            ∂(volume.restrict upperHalfPlane)) =
        ∫ x in tsupport L.localization.a,
          LocalizedData.physicalFirst e L i x ^ 2
            ∂(volume.restrict upperHalfPlane) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
        (LocalizedData.originalFirst_ae_physical_on_support e L i),
      ae_restrict_mem hmeas] with x hx hxS
    rw [hx hxS]
  rw [hv]
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ hJ i)

/-- The compact harmonic packet's commutator source survives the frozen
boundary normalization, with the exact Haar/Jacobian factor and with no
second-derivative mass on the right. -/
theorem LocalizedData.normalized_source_bound
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    MemLp (RiemannianRellichSourceNorm.source e C L.base.P
      L.localization.first L.localization.second) 2
        (volume.restrict upperHalfPlane) ∧
    (∫ x, RiemannianRellichSourceNorm.source e C L.base.P
        L.localization.first L.localization.second x ^ 2
          ∂(volume.restrict upperHalfPlane)) ≤
      RiemannianRellichSourceNorm.factor e C L.base.P *
        (L.localization.C *
          ((∫ x in tsupport L.localization.a,
              L.localization.originalValue x ^ 2
                ∂(volume.restrict upperHalfPlane)) +
            ∑ i, ∫ x in tsupport L.localization.a,
              L.localization.originalFirst i x ^ 2
                ∂(volume.restrict upperHalfPlane))) := by
  apply RiemannianRellichSourceNorm.cutoff_source_bound e C L.base.P
    L.base.harmonic.R.eta L.localization.a L.localization.smooth
  · intro x hx
    exact L.base.harmonic.R.eta_one x
      (L.V_subset_harmonic (L.localization.support_region hx))
  · intro x hx
    exact L.patch_one x (L.localization.support_region hx)
  · exact L.localization.source_mem
  · exact L.localization.source_bound

/-- The quantitative reverse Rellich conclusion for one retained localized
physical harmonic packet. -/
def NormalTraceEstimate
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (C₁ : ℝ) : Prop :=
  (1 / 2 : ℝ) * (∫ t,
    normalizedFirstTrace e C L.base.P L.localization.packet 0 t ^ 2) ≤
    (3 / 2 : ℝ) * (∫ t,
      normalizedFirstTrace e C L.base.P L.localization.packet 1 t ^ 2) +
    C₁ * ((∫ x, normalizedUpperFirst e C L.base.P
          L.localization.first 0 x ^ 2
            ∂(volume.restrict upperHalfPlane)) +
      (∫ x, normalizedUpperFirst e C L.base.P
          L.localization.first 1 x ^ 2
            ∂(volume.restrict upperHalfPlane))) +
    RiemannianRellichSourceNorm.factor e C L.base.P *
      (L.localization.C *
        ((∫ x in tsupport L.localization.a,
            L.localization.originalValue x ^ 2
              ∂(volume.restrict upperHalfPlane)) +
          ∑ i, ∫ x in tsupport L.localization.a,
            L.localization.originalFirst i x ^ 2
              ∂(volume.restrict upperHalfPlane)))

/-- The same reverse Rellich conclusion with its remaining compact mass
written entirely in terms of the original physical scalar and covector
readings. -/
def PhysicalNormalTraceEstimate
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (C₁ : ℝ) : Prop :=
  (1 / 2 : ℝ) * (∫ t,
    normalizedFirstTrace e C L.base.P L.localization.packet 0 t ^ 2) ≤
    (3 / 2 : ℝ) * (∫ t,
      normalizedFirstTrace e C L.base.P L.localization.packet 1 t ^ 2) +
    C₁ * ((∫ x, normalizedUpperFirst e C L.base.P
          L.localization.first 0 x ^ 2
            ∂(volume.restrict upperHalfPlane)) +
      (∫ x, normalizedUpperFirst e C L.base.P
          L.localization.first 1 x ^ 2
            ∂(volume.restrict upperHalfPlane))) +
    RiemannianRellichSourceNorm.factor e C L.base.P *
      (L.localization.C *
        ((∫ x in tsupport L.localization.a,
            LocalizedData.physicalValue e L x ^ 2
              ∂(volume.restrict upperHalfPlane)) +
          ∑ i, ∫ x in tsupport L.localization.a,
            LocalizedData.physicalFirst e L i x ^ 2
              ∂(volume.restrict upperHalfPlane)))

/-- One finite absorption-small cover of the physical boundary, carrying a
localized physical harmonic packet and its reverse Rellich estimate in every
member.  `patch_eq` prevents the local construction from silently replacing
the already selected cover. -/
structure FiniteEstimatedData
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) where
  r : ℕ
  P : Fin r → Patch (I e) C
  err : Fin r → ℝ
  cover : ∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region
  cutoff_range : ∀ i x, (P i).cutoff x ∈ Set.Icc (0 : ℝ) 1
  error_nonneg : ∀ i, 0 ≤ err i
  coefficient_close : ∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
    ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C (P i) y k l -
      RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i
  absorption : ∀ i,
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2
  localized : ∀ i, LocalizedData e C hE S f G (P i).anchor.val
  patch_eq : ∀ i, (localized i).base.P = P i
  C₁ : Fin r → ℝ
  C₁_nonneg : ∀ i, 0 ≤ C₁ i
  estimate : ∀ i, PhysicalNormalTraceEstimate e (localized i) (C₁ i)

/-- A finite family whose *actual compact-localization plateaux* cover the
physical boundary.  Unlike `FiniteEstimatedData.cover`, this cover records
the neighborhoods on which the estimated packet agrees literally with the
unlocalized harmonic field. -/
structure FinitePlateauEstimatedData
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) where
  u : X e C hE
  identified : IsPoissonCarrier e C hE S f G u
  r : ℕ
  point : Fin r → M
  point_boundary : ∀ i, point i ∈ (I e).boundary M
  localized : ∀ i, LocalizedData e C hE S f G (point i)
  carrier_eq : ∀ i, (localized i).base.paired.u = u
  plateau_open : ∀ i, IsOpen ((localized i).physicalPlateau e)
  cover : ∀ p ∈ (I e).boundary M,
    ∃ i, p ∈ (localized i).physicalPlateau e
  plateau_one : ∀ i x, x ∈ (localized i).physicalPlateau e →
    (localized i).localization.a
      (centeredMap e (localized i).base.P.modelPoint
        (extChartAt (I e)
          (C.centres (localized i).base.P.chartIndex) x)) = 1
  assemblyPatch : Fin r → Patch (I e) C
  assembly_anchor : ∀ i,
    (assemblyPatch i).anchor.val = (localized i).base.P.anchor.val
  assembly_chartIndex : ∀ i,
    (assemblyPatch i).chartIndex = (localized i).base.P.chartIndex
  assembly_modelPoint : ∀ i,
    (assemblyPatch i).modelPoint = (localized i).base.P.modelPoint
  assembly_cover : ∀ p ∈ (I e).boundary M,
    ∃ i, p ∈ (assemblyPatch i).region
  assembly_core_one : ∀ i q, q ∈ (assemblyPatch i).core →
    (localized i).localization.a
      (centeredMap e (localized i).base.P.modelPoint
        (extChartAt (I e) (C.centres (assemblyPatch i).chartIndex) q)) = 1
  assembly_core_subset_plateau : ∀ i,
    (assemblyPatch i).core ⊆ (localized i).physicalPlateau e
  assembly_region_subset_plateau : ∀ i,
    (assemblyPatch i).region ⊆ (localized i).physicalPlateau e
  C₁ : Fin r → ℝ
  C₁_nonneg : ∀ i, 0 ≤ C₁ i
  estimate : ∀ i, PhysicalNormalTraceEstimate e (localized i) (C₁ i)

/-- The auxiliary assembly patches put the retained Rellich cutoffs in the
exact coordinate form expected by the physical boundary H¹ assembly. -/
theorem FinitePlateauEstimatedData.assembly_core_one_centeredChart
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (F : FinitePlateauEstimatedData e C hE S f G) :
    ∀ i q, q ∈ (F.assemblyPatch i).core →
      (F.localized i).localization.a
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
            e C (F.assemblyPatch i))
          (extChartAt (I e)
            (C.centres (F.assemblyPatch i).chartIndex) q)) = 1 := by
  intro i q hq
  have h := F.assembly_core_one i q hq
  simpa only [FullChartBoundaryNormalizedCoefficient.centeredChart,
    centeredMap, F.assembly_modelPoint i] using h

/-- Every Poisson value trace in the finite plateau family is the patch trace
of the one completed carrier retained by the family. -/
theorem FinitePlateauEstimatedData.poissonGreen_valueTrace_ae_patchTrace
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (F : FinitePlateauEstimatedData e C hE S f G) (i : Fin F.r) :
    ((F.localized i).base.paired.poissonGreen).valueTrace =ᵐ[volume]
      (WeakW12GlobalTrace.patchTrace
        e (b e).addHaar C continuous_const (fun _ ↦ zero_lt_one)
          (F.localized i).base.P
          (RiemannianCompatibleWeakToW12.toWeak
            (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) F.u) : ℝ → ℝ) := by
  have h := (F.localized i).base.poissonGreen_valueTrace_ae_patchTrace e
  have hx := congrArg
    (RiemannianCompatibleWeakToW12.toWeak
      (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)) (F.carrier_eq i)
  have ht := congrArg
    (WeakW12GlobalTrace.patchTrace
      e (b e).addHaar C continuous_const (fun _ ↦ zero_lt_one)
        (F.localized i).base.P) hx
  rw [← ht]
  exact h

/-- The compact physical harmonic packet satisfies the reverse Rellich
estimate on its chosen small patch.  The full normalized source has already
been eliminated in favor of the cutoff commutator bound, so only localized
zeroth- and first-order masses of the original harmonic packet remain. -/
theorem LocalizedData.exists_normal_trace_estimate
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ NormalTraceEstimate e L C₁ := by
  obtain ⟨C₁, hC₁, hrellich⟩ :=
    RiemannianBoundaryGreenTransport.exists_uniform_normalized_normal_estimate
      e C L.base.P L.base.cutoff_range L.base.error_nonneg
        L.base.coefficient_close L.base.absorption
  refine ⟨C₁, hC₁, ?_⟩
  unfold NormalTraceEstimate
  have hzero : ∀ᵐ x ∂(volume : Measure CoordinatePlane),
      x ∉ tsupport L.localization.a →
        L.localization.value x = 0 ∧
          (∀ i, L.localization.first i x = 0) ∧
            ∀ i j, L.localization.second i j x = 0 := by
    filter_upwards [] with x hx
    refine ⟨image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (L.localization.value_support h)), ?_, ?_⟩
    · intro i
      exact image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (L.localization.first_support i h))
    · intro i j
      exact image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (L.localization.second_support i j h))
  have hR := hrellich L.localization.packet L.localization.compact hzero
  have hsource := (L.normalized_source_bound e).2
  calc
    _ ≤ (3 / 2 : ℝ) * (∫ t,
          normalizedFirstTrace e C L.base.P L.localization.packet 1 t ^ 2) +
        C₁ * ((∫ x, normalizedUpperFirst e C L.base.P
              L.localization.first 0 x ^ 2
                ∂(volume.restrict upperHalfPlane)) +
          (∫ x, normalizedUpperFirst e C L.base.P
              L.localization.first 1 x ^ 2
                ∂(volume.restrict upperHalfPlane))) +
        (∫ x, RiemannianRellichSourceNorm.source e C L.base.P
          L.localization.first L.localization.second x ^ 2
            ∂(volume.restrict upperHalfPlane)) := hR
    _ ≤ _ := by
      gcongr

/-- The reverse estimate for a compact harmonic packet can be stated using
only the physical scalar and weak differential of the global harmonic
representative. -/
theorem LocalizedData.exists_physical_normal_trace_estimate
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ PhysicalNormalTraceEstimate e L C₁ := by
  obtain ⟨C₁, hC₁, hestimate⟩ := L.exists_normal_trace_estimate e
  refine ⟨C₁, hC₁, ?_⟩
  unfold NormalTraceEstimate at hestimate
  unfold PhysicalNormalTraceEstimate
  rw [← L.original_mass_eq_physical e]
  exact hestimate

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Starting only from the intrinsic metric, the compact source, the
Poisson/correction decomposition, and a physical boundary point, construct
a localized harmonic packet together with its proved reverse Rellich
estimate.  This is the premise-free local geometric entry point. -/
theorem exists_estimated_data
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
        e C hE S f G →
    ∀ p : M, p ∈ (I e).boundary M →
      ∃ L : LocalizedData e C hE S f G p,
        ∃ C₁ : ℝ, 0 ≤ C₁ ∧ NormalTraceEstimate e L C₁ := by
  intro instMetric instContinuous instContDiff C hE S hS f G hdecomp p hp
  obtain ⟨D⟩ := exists_data e g C hE S hS f G hdecomp p hp
  obtain ⟨L⟩ := D.exists_localized e
  obtain ⟨C₁, hC₁, hestimate⟩ := L.exists_normal_trace_estimate e
  exact ⟨L, C₁, hC₁, hestimate⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Compactness of the physical boundary upgrades the pointwise construction
to one finite family of compatible estimated harmonic packets. -/
theorem exists_finite_estimated_data
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
        e C hE S f G → IsCompact ((I e).boundary M) →
      Nonempty (FiniteEstimatedData e C hE S f G) := by
  intro instMetric instContinuous instContDiff C hE S hS f G hdecomp hboundary
  obtain ⟨r, P, err, hcover, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded
      e C hboundary
  choose D hDP using fun i ↦ exists_data_of_patch e g C hE S hS f G hdecomp
    (P i) (err i) (hcut i) (herr i) (hclose i) (hsmall i)
  choose L hLD using fun i ↦ (D i).exists_localized_with_base e
  choose C₁ hC₁ hestimate using fun i ↦
    (L i).exists_physical_normal_trace_estimate e
  exact ⟨{
    r := r
    P := P
    err := err
    cover := hcover
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    localized := L
    patch_eq := fun i ↦ (congrArg Data.P (hLD i)).trans (hDP i)
    C₁ := C₁
    C₁_nonneg := hC₁
    estimate := hestimate
  }⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Compactness of the physical boundary gives a finite subcover by the
actual unit plateaux of compact harmonic Rellich localizations.  Every
estimate is attached to the same packet whose plateau occurs in the cover. -/
theorem exists_finite_plateau_estimated_data_of_carrier
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      ∀ (u : X e C hE), IsPoissonCarrier e C hE S f G u →
      IsCompact ((I e).boundary M) →
      ∃ F : FinitePlateauEstimatedData e C hE S f G, F.u = u := by
  intro instMetric instContinuous instContDiff C hE S hS f G u hu hboundary
  classical
  let D (p : (I e).boundary M) : Data e C hE S f G p.val :=
    Classical.choose (exists_data_of_carrier
      e g C hE S hS f G u hu p.val p.property)
  have hDu (p : (I e).boundary M) : (D p).paired.u = u :=
    Classical.choose_spec (exists_data_of_carrier
      e g C hE S hS f G u hu p.val p.property)
  let L (p : (I e).boundary M) : LocalizedData e C hE S f G p.val :=
    Classical.choose ((D p).exists_localized_with_base e)
  have hLD (p : (I e).boundary M) : (L p).base = D p :=
    Classical.choose_spec ((D p).exists_localized_with_base e)
  choose A hAa hAi hAz hAcore hAplateau using
    fun p : (I e).boundary M ↦ (L p).exists_assembly_patch e
  choose C₁ hC₁ hestimate using fun p : (I e).boundary M ↦
    (L p).exists_physical_normal_trace_estimate e
  have hcover : (I e).boundary M ⊆
      ⋃ p : (I e).boundary M, (A p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    let q : (I e).boundary M := ⟨p, hp⟩
    have ha := (A q).anchor_mem_region
    exact Eq.mp (congrArg (fun x : M ↦ x ∈ (A q).region)
      ((hAa q).trans (L q).base.anchor)) ha
  obtain ⟨s, hs⟩ := hboundary.elim_finite_subcover
    (fun p : (I e).boundary M ↦ (A p).region)
    (fun p ↦ (A p).open_region) hcover
  let pick (i : Fin (Fintype.card s)) : (I e).boundary M :=
    ((Fintype.equivFin s).symm i).val
  refine ⟨{
    u := u
    identified := hu
    r := Fintype.card s
    point := fun i ↦ (pick i).val
    point_boundary := fun i ↦ (pick i).property
    localized := fun i ↦ L (pick i)
    carrier_eq := fun i ↦ by
      rw [hLD (pick i)]
      exact hDu (pick i)
    plateau_open := fun i ↦ (L (pick i)).isOpen_physicalPlateau e
    cover := ?_
    plateau_one := fun i ↦ (L (pick i)).localization_one_on_physicalPlateau e
    assemblyPatch := fun i ↦ A (pick i)
    assembly_anchor := fun i ↦ hAa (pick i)
    assembly_chartIndex := fun i ↦ hAi (pick i)
    assembly_modelPoint := fun i ↦ hAz (pick i)
    assembly_cover := ?_
    assembly_core_one := fun i ↦ hAcore (pick i)
    assembly_core_subset_plateau := fun i ↦ hAplateau (pick i)
    assembly_region_subset_plateau := fun i ↦
      (A (pick i)).region_subset_core.trans (hAplateau (pick i))
    C₁ := fun i ↦ C₁ (pick i)
    C₁_nonneg := fun i ↦ hC₁ (pick i)
    estimate := fun i ↦ hestimate (pick i)
  }, rfl⟩
  intro p hp
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
  have hpick : pick (Fintype.equivFin s ⟨q, hqs⟩) = q := by
    simp only [pick, Equiv.symm_apply_apply]
  rw [hpick]
  exact hAplateau q ((A q).region_subset_core hpq)
  intro p hp
  obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
  refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
  have hpick : pick (Fintype.equivFin s ⟨q, hqs⟩) = q := by
    simp only [pick, Equiv.symm_apply_apply]
  rwa [hpick]

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Compatibility wrapper which chooses the carrier from a retained boundary
Green decomposition. -/
theorem exists_finite_plateau_estimated_data
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
        e C hE S f G → IsCompact ((I e).boundary M) →
      Nonempty (FinitePlateauEstimatedData e C hE S f G) := by
  intro instMetric instContinuous instContDiff C hE S hS f G hdecomp hboundary
  obtain ⟨u, hu⟩ := exists_poissonCarrier e C hE S f G hdecomp
  obtain ⟨F, _hFu⟩ := exists_finite_plateau_estimated_data_of_carrier
    e g C hE S hS f G u hu hboundary
  exact ⟨F⟩

end SteklovLean.RiemannianPoissonHarmonicRellichPatch

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData.poissonGreen_valueTrace_ae_patchTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData.poissonGreen_valueTrace_ae_patchTrace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.poissonGreen_valueTrace_ae_patchTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.poissonGreen_valueTrace_ae_patchTrace

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.originalValue_ae_physical_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.originalValue_ae_physical_on_support

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.originalFirst_ae_physical_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.originalFirst_ae_physical_on_support

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalValue_eq_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalValue_eq_on_support

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalFirst_memLp_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalFirst_memLp_on_support

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.value_ae_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.value_ae_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.first_ae_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.first_ae_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.original_mass_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.original_mass_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_carrier

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_patch

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_patch_of_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_data_of_patch_of_carrier

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.exists_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.exists_localized

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.exists_localized_with_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.Data.exists_localized_with_base

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.isOpen_physicalPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.isOpen_physicalPlateau

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.anchor_mem_physicalPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.anchor_mem_physicalPlateau

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_assembly_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_assembly_patch

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.base_cutoff_one_near_on_physicalPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.base_cutoff_one_near_on_physicalPlateau

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.contDiff_cutoffLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.contDiff_cutoffLine

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.compact_cutoffLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.compact_cutoffLine

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_parameterDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_parameterDomain

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalBoundarySupport_subset_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalBoundarySupport_subset_boundary

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_coordinateImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_coordinateImage

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_supportTraceCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.cutoffLine_support_subset_supportTraceCore

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.boundaryCarrier_subset_supportTraceCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.boundaryCarrier_subset_supportTraceCore

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.supportTracePatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.supportTracePatch

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.assemblyTracePatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.assemblyTracePatch

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData.assembly_core_one_centeredChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData.assembly_core_one_centeredChart

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.localization_one_on_physicalPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.localization_one_on_physicalPlateau

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.normalized_source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.normalized_source_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_normal_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_normal_trace_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_physical_normal_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.LocalizedData.exists_physical_normal_trace_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_estimated_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_estimated_data

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_estimated_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_estimated_data

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_plateau_estimated_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_plateau_estimated_data

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_plateau_estimated_data_of_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichPatch.exists_finite_plateau_estimated_data_of_carrier
