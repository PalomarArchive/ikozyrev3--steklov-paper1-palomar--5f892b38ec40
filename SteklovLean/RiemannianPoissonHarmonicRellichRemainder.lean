module

public import SteklovLean.RiemannianPoissonHarmonicRellichEstimate
public import SteklovLean.BoundaryMatrixFirstMass
public import SteklovLean.CompactChartPairMassControl
public import SteklovLean.FullChartBoundaryPullbackApprox
public import SteklovLean.RiemannianRobinTangentialEstimate

@[expose] public section

/-! # Energy control of the compact harmonic Rellich remainder

The scalar and covector appearing in a localized harmonic Rellich packet are
the same physical representative retained by the global Green package.  This
file transfers its exact Robin energy through the centered boundary chart and
bounds the full compact value/gradient remainder by the norm of that harmonic
element.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichRemainder

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen
open RiemannianGlobalBoundaryMeasure
open RiemannianPoissonHarmonicRellichPatch
open RiemannianPoissonHarmonicRellichEstimate
open RiemannianPoissonHarmonicDifferenceGreen
open RiemannianBoundaryFrozenNormalizer
open FullChartAffineWeakJet InvariantFieldChartLimits

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev m := (b e).addHaar

/-- The normalized tangential term has the exact positive geometric scale
of the unnormalized tangential trace; triangular normalization introduces
no normal derivative into this slot. -/
theorem LocalizedData.tangentialMass_eq
    [RiemannianBundle
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle
      (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    tangentialMass e L =
      RiemannianNormalizedRobinConormal.datumFactor e C L.base.P *
        ∫ t, L.localization.packet.firstTrace 1 t ^ 2 := by
  exact RiemannianRobinTangentialEstimate.integral_normalizedFirstTrace_one_sq
    e C L.base.P L.localization.packet

/-- The unnormalized tangential trace in the preceding identity is the
actual weak derivative of the value trace of the same localized packet. -/
theorem LocalizedData.tangential_weakLine
    [RiemannianBundle
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle
      (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      L.localization.packet.valueTrace
      (L.localization.packet.firstTrace 1) 1 univ :=
  HalfSpaceGreenTangentialTrace.weakLine L.localization.packet

/-- The value trace differentiated by the tangential Rellich term is the
localized Poisson value trace.  The correction contributes nothing: on the
support of the final cutoff its retained value trace vanishes, while off the
support both localized readings are zero. -/
theorem LocalizedData.packet_valueTrace_ae_poisson
    [RiemannianBundle
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle
      (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    L.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ L.localization.a (boundaryPoint t) *
        (L.base.paired.poissonGreen).valueTrace t := by
  filter_upwards [L.base.harmonic.Qc.value_zero] with t ht
  rw [RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_valueTrace]
  change L.localization.a (boundaryPoint t) *
      ((L.base.paired.poissonGreen).valueTrace t -
        L.base.harmonic.Qc.Q.valueTrace t) = _
  by_cases hsupport : boundaryPoint t ∈ tsupport L.localization.a
  · have hV := L.localization.support_region hsupport
    have hU := L.base.harmonic.R.U_subset_correction
      (L.V_subset_harmonic hV)
    have hO := L.base.harmonic.Qc.U_subset hU
    rw [ht hO]
    ring
  · have ha : L.localization.a (boundaryPoint t) = 0 :=
      image_eq_zero_of_notMem_tsupport hsupport
    rw [ha]
    ring

/-- Consequently the tangential trace is the weak derivative of the
localized Poisson value trace itself.  This is the form needed to compare
the Rellich packet with the physical boundary Sobolev datum. -/
theorem LocalizedData.tangential_weakLine_poisson
    [RiemannianBundle
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle
      (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (fun t ↦ L.localization.a (boundaryPoint t) *
        (L.base.paired.poissonGreen).valueTrace t)
      (L.localization.packet.firstTrace 1) 1 univ := by
  apply (LocalizedData.tangential_weakLine e L).congr_ae_on
  · exact (LocalizedData.packet_valueTrace_ae_poisson e L).mono
      (fun _ ht _ ↦ ht)
  · exact .of_forall (fun _ _ ↦ rfl)

/-- The two normalized bulk first-order masses of one localized Rellich
packet are controlled by its compact physical scalar/gradient mass.  The
constant depends only on the retained cutoff and frozen boundary matrix,
and is chosen before any later energy estimate. -/
theorem LocalizedData.exists_normalizedBulkMass_le_physical
    [RiemannianBundle
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle
      (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    ∃ B : ℝ, 0 ≤ B ∧
      normalizedBulkMass e L ≤ B * physicalCompactMass e L := by
  let A₀ := frozenBoundaryFluxMatrix e C L.base.P
  let h₀ : 0 < A₀ 0 0 := frozenBoundaryFluxMatrix_zero_zero_pos e C L.base.P
  obtain ⟨Ca, hCa, hcut⟩ :=
    HalfSpaceCutoffFirstMass.exists_uniform_bound L.localization.a
      L.localization.smooth L.localization.compact
  have hv : MemLp L.localization.originalValue 2
      ((volume.restrict upperHalfPlane).restrict
        (tsupport L.localization.a)) :=
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (L.base.paired.poissonGreen)
        L.base.harmonic.Qc.Q).value_memLp.restrict _
  have hJ (i : Fin 2) : MemLp (L.localization.originalFirst i) 2
      ((volume.restrict upperHalfPlane).restrict
        (tsupport L.localization.a)) :=
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (L.base.paired.poissonGreen)
        L.base.harmonic.Qc.Q).first_memLp i |>.restrict _
  obtain ⟨hfirst, hfirstMass⟩ := hcut
    L.localization.originalValue L.localization.originalFirst hv hJ
  obtain ⟨_normalizedMem, hnormalized⟩ :=
    BoundaryMatrixFirstMass.normalized_mass_memLp_le A₀ h₀
      L.localization.first hfirst
  have hnormalizedUpper (i : Fin 2) :
      (∫ z, (BoundaryMatrixGreenTransport.normalizedUpperFirst A₀ h₀
          L.localization.first i (HalfSpaceSmoothGreenWitness.cle.symm z)) ^ 2
            ∂(volume.restrict HalfSpaceProductGreen.productUpperHalfPlane)) =
        ∫ x, (BoundaryMatrixGreenTransport.normalizedUpperFirst A₀ h₀
          L.localization.first i x) ^ 2
            ∂(volume.restrict upperHalfPlane) :=
    HalfSpaceRellichCoordinates.measurePreserving_cle_symm_restrict_upper.integral_comp
      HalfSpaceSmoothGreenWitness.cle.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ (BoundaryMatrixGreenTransport.normalizedUpperFirst A₀ h₀
        L.localization.first i x) ^ 2)
  refine ⟨BoundaryMatrixFirstMass.firstFactor A₀ h₀ * Ca,
    mul_nonneg (BoundaryMatrixFirstMass.firstFactor_nonneg A₀ h₀) hCa,
    ?_⟩
  have hphysical := L.original_mass_eq_physical e
  calc
    normalizedBulkMass e L ≤
        BoundaryMatrixFirstMass.firstFactor A₀ h₀ *
          (∑ i, ∫ x, (L.localization.first i x) ^ 2
            ∂(volume.restrict upperHalfPlane)) := by
      simpa only [normalizedBulkMass, A₀, h₀, Fin.sum_univ_two,
        hnormalizedUpper] using hnormalized
    _ ≤ BoundaryMatrixFirstMass.firstFactor A₀ h₀ *
        (Ca * physicalCompactMass e L) := by
      apply mul_le_mul_of_nonneg_left _
        (BoundaryMatrixFirstMass.firstFactor_nonneg A₀ h₀)
      rw [physicalCompactMass, ← hphysical]
      exact hfirstMass
    _ = (BoundaryMatrixFirstMass.firstFactor A₀ h₀ * Ca) *
        physicalCompactMass e L := by ring

/-- The compact value/gradient mass left by one harmonic Rellich cutoff is
controlled by the norm of the same global harmonic Robin element. -/
theorem LocalizedData.exists_physicalCompactMass_le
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {p : M} (L : LocalizedData e C hE S f G p)
      (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      ∃ B : ℝ, 0 ≤ B ∧ physicalCompactMass e L ≤ B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G p L w n hglobal
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  let c := C.centres L.base.P.chartIndex
  let T := centeredMap e L.base.P.modelPoint
  let K := tsupport L.localization.a ∩ upperHalfPlane
  have hK : IsCompact K := L.localization.compact.inter_right isClosed_upper
  have hKT : K ⊆ T.symm ⁻¹' (extChartAt (I e) c).target := by
    intro x hx
    have hcut : L.base.P.cutoff (T.symm x) = 1 :=
      L.patch_one x (L.localization.support_region hx.1)
    have hrange : T.symm x ∈ range (I e) :=
      FullChartBoundaryPullbackApprox.uncenter_mem_range
        e L.base.P.modelPoint L.base.P.modelPoint_mem_frontier hx.2
    exact L.base.P.buffer_subset_target (L.base.P.support_range
      ⟨subset_tsupport L.base.P.cutoff
        (Function.mem_support.mpr (by rw [hcut]; norm_num)), hrange⟩)
  let U := (extChartAt (I e) c).symm '' (T.symm '' K)
  have hTU : T.symm '' K ⊆ (extChartAt (I e) c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKT hx
  have hU : IsCompact U :=
    (hK.image T.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hTU)
  obtain ⟨D, hD, hmass⟩ := CompactChartPairMassControl.exists_bound
    (I e) (m e) (b e) volume (coordinateFrame e)
      (-coordinateFrame e L.base.P.modelPoint) c hK hKT
  obtain ⟨Tread, _hTread, hread, _hweak, hG, _henergy, _hpair, _hgreen⟩ :=
    hglobal
  let KU : {K : Set M // IsCompact K} := ⟨U, hU⟩
  have hf : MemLp f 2 (dA.restrict U) :=
    (Lp.memLp (Tread KU w)).ae_eq (hread KU).symm
  have hr : (volume.restrict upperHalfPlane).restrict
      (tsupport L.localization.a) = volume.restrict K := by
    rw [Measure.restrict_restrict
      (isClosed_tsupport L.localization.a).measurableSet]
  have hJ (i : Fin 2) : MemLp
      (fun x ↦ gradientFieldChartReading (I e) (b e) c G i (T.symm x))
      2 (volume.restrict K) := by
    rw [← hr]
    change MemLp (LocalizedData.physicalFirst e L i) 2
      ((volume.restrict upperHalfPlane).restrict
        (tsupport L.localization.a))
    exact LocalizedData.physicalFirst_memLp_on_support e L i
  have hvalue :
      (∫ x in K, LocalizedData.physicalValue e L x ^ 2 ∂volume) =
        ∫ x in K,
          f ((extChartAt (I e) c).symm (T.symm x)) ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [LocalizedData.physicalValue_eq_on_support e L hx.1]
  have hm := hmass f G hf hG hJ
  change
    ((∫ x in K, f ((extChartAt (I e) c).symm (T.symm x)) ^ 2 ∂volume) +
      ∑ i, ∫ x in K, LocalizedData.physicalFirst e L i x ^ 2 ∂volume) ≤
      D * ((∫ q in U, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) at hm
  have hcoord : physicalCompactMass e L ≤
      D * ((∫ q in U, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) := by
    unfold physicalCompactMass
    rw [hr, hvalue]
    exact hm
  have hscalar := RobinEnergyLocalReading.integral_sq_le
    (I e) dA ds Tread w f hread KU
  have hboundaryEnergy : 0 ≤ ∫ q,
      ((RobinEnergyCompletion.boundary (I e) dA ds w : M → ℝ) q) ^ 2 ∂ds :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hgradient : (∫ q, ‖G q‖ ^ 2 ∂dA) ≤ ‖w‖ ^ 2 := by
    linarith only [_henergy, hboundaryEnergy]
  refine ⟨D * (‖Tread KU‖ ^ 2 + 1),
    mul_nonneg hD (by positivity), ?_⟩
  calc
    physicalCompactMass e L ≤
        D * ((∫ q in U, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) := hcoord
    _ ≤ D * (‖Tread KU‖ ^ 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hscalar hgradient) hD
    _ = D * (‖Tread KU‖ ^ 2 + 1) * ‖w‖ ^ 2 := by ring

/-- Combining cutoff control, frozen-coordinate normalization and the
global Robin energy identity bounds the complete normalized bulk term by
the norm of the same harmonic element. -/
theorem LocalizedData.exists_normalizedBulkMass_le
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (m e) (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (m e) (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {p : M} (L : LocalizedData e C hE S f G p)
      (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      ∃ B : ℝ, 0 ≤ B ∧ normalizedBulkMass e L ≤ B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G p L w n hglobal
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨B₁, hB₁, hbulk⟩ :=
    RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_normalizedBulkMass_le_physical
      e L
  obtain ⟨B₂, hB₂, hcompact⟩ :=
    RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_physicalCompactMass_le
      e metric C hb L w n hglobal
  refine ⟨B₁ * B₂, mul_nonneg hB₁ hB₂, ?_⟩
  calc
    normalizedBulkMass e L ≤ B₁ * physicalCompactMass e L := hbulk
    _ ≤ B₁ * (B₂ * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcompact hB₁
    _ = (B₁ * B₂) * ‖w‖ ^ 2 := by ring

end SteklovLean.RiemannianPoissonHarmonicRellichRemainder

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangentialMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangentialMass_eq

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.packet_valueTrace_ae_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.packet_valueTrace_ae_poisson

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine_poisson

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_physicalCompactMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_physicalCompactMass_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_normalizedBulkMass_le_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_normalizedBulkMass_le_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_normalizedBulkMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichRemainder.LocalizedData.exists_normalizedBulkMass_le
