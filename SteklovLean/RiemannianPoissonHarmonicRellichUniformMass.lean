module

public import SteklovLean.RiemannianPoissonHarmonicRellichRemainder
public import SteklovLean.RiemannianRobinGlobalReading

@[expose] public section

/-!
# Uniform compact mass on one fixed Rellich patch

A fixed geometric patch has one coordinate-mass constant for every later
compact localization supported in its buffer.  Combining that fact with the
global Robin reading moves the compact-mass constant before the harmonic
datum.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRellichUniformMass

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen
open RiemannianGlobalBoundaryMeasure
open RiemannianPoissonHarmonicRellichPatch
open RiemannianPoissonHarmonicRellichEstimate
open RiemannianBoundaryGreenTransport
open RiemannianPoissonHarmonicDifferenceGreen
open RiemannianBoundaryFrozenNormalizer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev m := (b e).addHaar

/-- Fixing the geometric patch and the cutoff fixes the normalized
first-order bulk constant before any harmonic packet carrying them. -/
theorem exists_fixed_patch_cutoff_normalizedBulkMass_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P → L.localization.a = a →
        normalizedBulkMass e L ≤ B * physicalCompactMass e L := by
  let A₀ := frozenBoundaryFluxMatrix e C P
  let h₀ : 0 < A₀ 0 0 := frozenBoundaryFluxMatrix_zero_zero_pos e C P
  obtain ⟨Ca, hCa, hcut⟩ :=
    HalfSpaceCutoffFirstMass.exists_uniform_bound a ha hac
  refine ⟨BoundaryMatrixFirstMass.firstFactor A₀ h₀ * Ca,
    mul_nonneg (BoundaryMatrixFirstMass.firstFactor_nonneg A₀ h₀) hCa,
    ?_⟩
  intro hE S f G p L hLP hLa
  subst P
  subst a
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

/-- Fixing a geometric patch and the final cutoff also fixes the normalized
commutator-source constant before any harmonic packet.  The auxiliary outer
cutoff used to construct the harmonic difference disappears because it is
identically one on the localization region. -/
theorem exists_fixed_patch_cutoff_normalizedSourceMass_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P → L.localization.a = a →
        MemLp (RiemannianRellichSourceNorm.source e C L.base.P
          L.localization.first L.localization.second) 2
            (volume.restrict upperHalfPlane) ∧
        (∫ x, RiemannianRellichSourceNorm.source e C L.base.P
            L.localization.first L.localization.second x ^ 2
              ∂(volume.restrict upperHalfPlane)) ≤
          B * physicalCompactMass e L := by
  let A : Fin 2 → Fin 2 → CoordinatePlane → ℝ := fun i j x ↦
    RiemannianBoundaryRellichCoefficient.localizedFluxMatrix e C P x i j
  obtain ⟨Cs, hCs, hsource⟩ := HalfSpaceFluxCutoffSource.exists_uniform_bound
    A (fun i j ↦
      RiemannianBoundaryRellichCoefficient.contDiffOn_localizedFluxMatrix
        e C P i j) a ha hac
  refine ⟨RiemannianRellichSourceNorm.factor e C P * Cs,
    mul_nonneg (RiemannianRellichSourceNorm.factor_pos e C P).le hCs, ?_⟩
  intro hE S f G p L hLP hLa
  subst P
  subst a
  have hdivOld :=
    (L.base.harmonic.sourceFree.mono L.V_subset_harmonic).1
  have hdiv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ L.V →
      HalfSpaceLocalFluxDivergence.divergence A
        L.localization.originalFirst L.localization.originalSecond x = 0 := by
    filter_upwards [hdivOld] with x hx
    intro hxV
    have hAB : ∀ i j,
        A i j =ᶠ[𝓝 x]
          RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
            e C L.base.P.chartIndex L.base.P.modelPoint
              L.base.harmonic.R.eta i j := by
      intro i j
      filter_upwards [L.V_open.mem_nhds hxV] with y hy
      have hcut := L.patch_one y hy
      have heta := L.base.harmonic.R.eta_one y (L.V_subset_harmonic hy)
      change
        RiemannianBoundaryRellichCoefficient.localizedFluxMatrix
            e C L.base.P y i j =
          RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
            e C L.base.P.chartIndex L.base.P.modelPoint
              L.base.harmonic.R.eta i j y
      unfold RiemannianBoundaryRellichCoefficient.localizedFluxMatrix
        RiemannianC1FluxCoefficients.coefficient
        FullChartSmoothBoundaryScalar.scalar
        RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
      have hcut' : L.base.P.cutoff
          ((AffineHaarWeakTransport.affine (coordinateFrame e)
            (-coordinateFrame e L.base.P.modelPoint)).symm y) = 1 := by
        simpa only [RiemannianPoissonHarmonicDifferenceGreen.centeredMap]
          using hcut
      simp only [hcut', heta, one_mul, sub_self, zero_mul, add_zero,
        RiemannianPoissonHarmonicDifferenceGreen.centeredMap]
    rw [HalfSpaceLocalFluxDivergence.divergence_eq_of_eventuallyEq
      A (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
        e C L.base.P.chartIndex L.base.P.modelPoint
          L.base.harmonic.R.eta) L.localization.originalFirst
            L.localization.originalSecond x hAB]
    exact hx hxV
  obtain ⟨hfixedMem, hfixedBound⟩ := hsource
    L.localization.originalValue L.localization.originalFirst
      L.localization.originalSecond
      (HalfSpaceGreenLinear.UpperGreenW22Data.sub
        L.base.paired.poissonGreen L.base.harmonic.Qc.Q).value_memLp
      (HalfSpaceGreenLinear.UpperGreenW22Data.sub
        L.base.paired.poissonGreen L.base.harmonic.Qc.Q).first_memLp
      L.V L.localization.support_region hdiv
  have hchi : ∀ x ∈ tsupport L.localization.a,
      L.base.harmonic.R.eta x = 1 := fun x hx ↦
    L.base.harmonic.R.eta_one x
      (L.V_subset_harmonic (L.localization.support_region hx))
  have hcut : ∀ x ∈ tsupport L.localization.a,
      L.base.P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C L.base.P).symm x) = 1 := fun x hx ↦
    L.patch_one x (L.localization.support_region hx)
  have he := funext (RiemannianRellichSourceNorm.cutoff_divergence_eq
    e C L.base.P L.base.harmonic.R.eta L.localization.a
      L.localization.smooth hchi hcut L.localization.originalValue
        L.localization.originalFirst L.localization.originalSecond)
  obtain ⟨hmem, hbound⟩ := RiemannianRellichSourceNorm.cutoff_source_bound
    e C L.base.P L.base.harmonic.R.eta L.localization.a
      L.localization.smooth hchi hcut L.localization.originalValue
        L.localization.originalFirst L.localization.originalSecond
      (by rw [← he]; exact hfixedMem)
      (B := Cs *
        ((∫ x in tsupport L.localization.a,
            L.localization.originalValue x ^ 2
              ∂(volume.restrict upperHalfPlane)) +
          ∑ i, ∫ x in tsupport L.localization.a,
            L.localization.originalFirst i x ^ 2
              ∂(volume.restrict upperHalfPlane)))
      (by rw [← he]; exact hfixedBound)
  refine ⟨hmem, ?_⟩
  rw [physicalCompactMass, ← L.original_mass_eq_physical e]
  simpa only [mul_assoc] using hbound

/-- The reverse Rellich coefficient attached to an absorption-small patch
and its error bound is fixed before the localized harmonic packet. -/
theorem exists_fixed_patch_physical_normal_trace_estimate
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (err : ℝ)
    (hcut : ∀ x, P.cutoff x ∈ Set.Icc (0 : ℝ) 1)
    (herr : 0 ≤ err)
    (hclose : ∀ y ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P y i j -
        frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (hsmall :
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P → L.base.err = err →
        PhysicalNormalTraceEstimate e L C₁ := by
  obtain ⟨C₁, hC₁, hrellich⟩ :=
    RiemannianBoundaryGreenTransport.exists_uniform_normalized_normal_estimate
      e C P hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro hE S f G p L hLP hLerr
  subst P
  subst err
  unfold PhysicalNormalTraceEstimate
  rw [← L.original_mass_eq_physical e]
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
    _ ≤ _ := by gcongr

/-- Once a geometric Rellich patch is fixed, one constant controls the
physical compact remainder of every later localization based on that patch
and every harmonic global-conormal package. -/
theorem exists_fixed_patch_physicalCompactMass_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    (P : Patch (I e) C) :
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
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        physicalCompactMass e L ≤ B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  let c := C.centres P.chartIndex
  let T := centeredMap e P.modelPoint
  let K₀ := T '' P.buffer
  have hK₀ : IsCompact K₀ := P.compact_buffer.image T.continuous
  have hK₀T : K₀ ⊆ T.symm ⁻¹' (extChartAt (I e) c).target := by
    rintro x ⟨y, hy, rfl⟩
    change T.symm (T y) ∈ (extChartAt (I e) c).target
    rw [T.symm_apply_apply]
    exact P.buffer_subset_target hy
  obtain ⟨D, hD, hmass⟩ :=
    CompactChartPairMassControl.exists_bound_on_subsets
      (I e) (m e) (b e) volume (coordinateFrame e)
      (-coordinateFrame e P.modelPoint) c hK₀ hK₀T
  obtain ⟨Bg, hBg, hglobalMass⟩ :=
    RiemannianRobinGlobalReading.exists_fixed_global_scalar_gradient_bound
      e metric C hb hcomponent
  refine ⟨D * Bg, mul_nonneg hD hBg, ?_⟩
  intro hE S f G p L w n hLP hglobal
  subst P
  let K := tsupport L.localization.a ∩ upperHalfPlane
  have hKm : MeasurableSet K :=
    (isClosed_tsupport L.localization.a).measurableSet.inter
      isClosed_upper.measurableSet
  have hKK₀ : K ⊆ K₀ := by
    intro x hx
    have hcut : L.base.P.cutoff (T.symm x) = 1 :=
      L.patch_one x (L.localization.support_region hx.1)
    have hrange : T.symm x ∈ range (I e) :=
      FullChartBoundaryPullbackApprox.uncenter_mem_range
        e L.base.P.modelPoint L.base.P.modelPoint_mem_frontier hx.2
    have hbuffer : T.symm x ∈ L.base.P.buffer := L.base.P.support_range
      ⟨subset_tsupport L.base.P.cutoff
        (Function.mem_support.mpr (by rw [hcut]; norm_num)), hrange⟩
    exact ⟨T.symm x, hbuffer, T.apply_symm_apply x⟩
  let S₀ := (extChartAt (I e) c).symm '' (T.symm '' K₀)
  have hK₀T' : T.symm '' K₀ ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨x, hx, rfl⟩
    exact hK₀T hx
  have hS₀ : IsCompact S₀ :=
    (hK₀.image T.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hK₀T')
  have hglobal' := hglobal
  obtain ⟨Tread, _hTread, hread, _hweak, hG, _henergy, _hpair, _hgreen⟩ :=
    hglobal
  let KS₀ : {K : Set M // IsCompact K} := ⟨S₀, hS₀⟩
  have hf : MemLp f 2 (dA.restrict S₀) :=
    (Lp.memLp (Tread KS₀ w)).ae_eq (hread KS₀).symm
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
    filter_upwards [ae_restrict_mem hKm] with x hx
    rw [LocalizedData.physicalValue_eq_on_support e L hx.1]
  have hm := hmass hKm hKK₀ f G hf hG hJ
  change
    ((∫ x in K, f ((extChartAt (I e) c).symm (T.symm x)) ^ 2 ∂volume) +
      ∑ i, ∫ x in K, LocalizedData.physicalFirst e L i x ^ 2 ∂volume) ≤
      D * ((∫ q in S₀, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) at hm
  have hcoord : physicalCompactMass e L ≤
      D * ((∫ q in S₀, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) := by
    unfold physicalCompactMass
    rw [hr, hvalue]
    exact hm
  let KU : {K : Set M // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  have hfGlobal : MemLp f 2 (dA.restrict Set.univ) :=
    (Lp.memLp (Tread KU w)).ae_eq (hread KU).symm
  have hscalar : (∫ q in S₀, f q ^ 2 ∂dA) ≤
      ∫ q in Set.univ, f q ^ 2 ∂dA :=
    setIntegral_mono_set hfGlobal.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun (q : M) (_hq : q ∈ S₀) ↦ Set.mem_univ q)
  have htotal :
      (∫ q in S₀, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA ≤
        Bg * ‖w‖ ^ 2 :=
    (add_le_add hscalar le_rfl).trans (hglobalMass hglobal')
  calc
    physicalCompactMass e L ≤
        D * ((∫ q in S₀, f q ^ 2 ∂dA) + ∫ q, ‖G q‖ ^ 2 ∂dA) := hcoord
    _ ≤ D * (Bg * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left htotal hD
    _ = D * Bg * ‖w‖ ^ 2 := by ring

/-- For a fixed patch and cutoff, one preselected constant controls the
complete normalized bulk remainder by harmonic Robin energy. -/
theorem exists_fixed_patch_cutoff_normalizedBulkMass_energy_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    (P : Patch (I e) C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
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
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P → L.localization.a = a →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        normalizedBulkMass e L ≤ B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨Bn, hBn, hn⟩ :=
    exists_fixed_patch_cutoff_normalizedBulkMass_bound e C P a ha hac
  obtain ⟨Bc, hBc, hc⟩ :=
    exists_fixed_patch_physicalCompactMass_bound
      e metric C hb hcomponent P
  refine ⟨Bn * Bc, mul_nonneg hBn hBc, ?_⟩
  intro hE S f G p L w n hLP hLa hglobal
  calc
    normalizedBulkMass e L ≤ Bn * physicalCompactMass e L :=
      hn L hLP hLa
    _ ≤ Bn * (Bc * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hc L w n hLP hglobal) hBn
    _ = Bn * Bc * ‖w‖ ^ 2 := by ring

/-- For a fixed patch and cutoff, one preselected constant controls the
complete normalized commutator source by harmonic Robin energy. -/
theorem exists_fixed_patch_cutoff_normalizedSourceMass_energy_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    (P : Patch (I e) C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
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
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P → L.localization.a = a →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        MemLp (RiemannianRellichSourceNorm.source e C L.base.P
          L.localization.first L.localization.second) 2
            (volume.restrict upperHalfPlane) ∧
        (∫ x, RiemannianRellichSourceNorm.source e C L.base.P
            L.localization.first L.localization.second x ^ 2
              ∂(volume.restrict upperHalfPlane)) ≤
          B * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨Bn, hBn, hn⟩ :=
    exists_fixed_patch_cutoff_normalizedSourceMass_bound e C P a ha hac
  obtain ⟨Bc, hBc, hc⟩ :=
    exists_fixed_patch_physicalCompactMass_bound
      e metric C hb hcomponent P
  refine ⟨Bn * Bc, mul_nonneg hBn hBc, ?_⟩
  intro hE S f G p L w n hLP hLa hglobal
  obtain ⟨hmem, hsource⟩ := hn L hLP hLa
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ Bn * physicalCompactMass e L := hsource
    _ ≤ Bn * (Bc * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hc L w n hLP hglobal) hBn
    _ = Bn * Bc * ‖w‖ ^ 2 := by ring

/-- All normalized-bulk constants for a fixed finite patch/cutoff family
are selected simultaneously before any harmonic datum. -/
theorem exists_fixed_family_cutoff_normalizedBulkMass_energy_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (a : Fin r → CoordinatePlane → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hac : ∀ i, HasCompactSupport (a i)) :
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
    ∃ B : Fin r → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P i → L.localization.a = a i →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        normalizedBulkMass e L ≤ B i * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  choose B hB hbound using fun i ↦
    exists_fixed_patch_cutoff_normalizedBulkMass_energy_bound
      e metric C hb hcomponent (P i) (a i) (ha i) (hac i)
  exact ⟨B, hB, hbound⟩

/-- All normalized-source constants for a fixed finite patch/cutoff family
are selected simultaneously before any harmonic datum. -/
theorem exists_fixed_family_cutoff_normalizedSourceMass_energy_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (a : Fin r → CoordinatePlane → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hac : ∀ i, HasCompactSupport (a i)) :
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
    ∃ B : Fin r → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P i → L.localization.a = a i →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        MemLp (RiemannianRellichSourceNorm.source e C L.base.P
          L.localization.first L.localization.second) 2
            (volume.restrict upperHalfPlane) ∧
        (∫ x, RiemannianRellichSourceNorm.source e C L.base.P
            L.localization.first L.localization.second x ^ 2
              ∂(volume.restrict upperHalfPlane)) ≤
          B i * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  choose B hB hbound using fun i ↦
    exists_fixed_patch_cutoff_normalizedSourceMass_energy_bound
      e metric C hb hcomponent (P i) (a i) (ha i) (hac i)
  exact ⟨B, hB, hbound⟩

/-- The reverse Rellich coefficients of a fixed finite absorption-small
patch family are selected simultaneously before any localized packet. -/
theorem exists_fixed_family_physical_normal_trace_estimate
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (err : Fin r → ℝ)
    (hcut : ∀ i x, (P i).cutoff x ∈ Set.Icc (0 : ℝ) 1)
    (herr : ∀ i, 0 ≤ err i)
    (hclose : ∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C (P i) y k l -
        frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i)
    (hsmall : ∀ i,
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2) :
    ∃ C₁ : Fin r → ℝ, (∀ i, 0 ≤ C₁ i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P i → L.base.err = err i →
        PhysicalNormalTraceEstimate e L (C₁ i) := by
  choose C₁ hC₁ hbound using fun i ↦
    exists_fixed_patch_physical_normal_trace_estimate
      e C (P i) (err i) (hcut i) (herr i) (hclose i) (hsmall i)
  exact ⟨C₁, hC₁, hbound⟩

/-- Compactness of the physical boundary selects a finite absorption-small
Rellich cover together with every reverse normal-trace coefficient before any
harmonic datum or localized packet is chosen. -/
theorem exists_finite_small_flux_cover_with_physical_normal_trace_constants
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
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C)
        (err C₁ : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l -
          frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      (∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2) ∧
      (∀ i, 0 ≤ C₁ i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p),
        L.base.P = P i → L.base.err = err i →
        PhysicalNormalTraceEstimate e L (C₁ i) := by
  intro instMetric instContinuous instContDiff
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  obtain ⟨r, P, err, hcover, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded
      e C hb
  obtain ⟨C₁, hC₁, hestimate⟩ :=
    exists_fixed_family_physical_normal_trace_estimate
      e C P err hcut herr hclose hsmall
  exact ⟨r, P, err, C₁, hcover, hcut, herr, hclose, hsmall, hC₁,
    hestimate⟩

/-- A finite geometric Rellich cover receives all of its compact-mass
constants simultaneously, before any harmonic datum or localization is
chosen. -/
theorem exists_fixed_family_physicalCompactMass_bound
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    {r : ℕ} (P : Fin r → Patch (I e) C) :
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
    ∃ B : Fin r → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M} (L : LocalizedData e C hE S f G p)
        (w : RobinEnergyCompletion.Space (I e) dA ds) (n : Lp ℝ 2 ds),
        L.base.P = P i →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        physicalCompactMass e L ≤ B i * ‖w‖ ^ 2 := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  choose B hB hbound using fun i ↦
    exists_fixed_patch_physicalCompactMass_bound
      e metric C hb hcomponent (P i)
  exact ⟨B, hB, hbound⟩

end SteklovLean.RiemannianPoissonHarmonicRellichUniformMass

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_physicalCompactMass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_physicalCompactMass_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedBulkMass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedBulkMass_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedSourceMass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedSourceMass_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_physical_normal_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_physical_normal_trace_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedBulkMass_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedBulkMass_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedSourceMass_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_patch_cutoff_normalizedSourceMass_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_cutoff_normalizedBulkMass_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_cutoff_normalizedBulkMass_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_cutoff_normalizedSourceMass_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_cutoff_normalizedSourceMass_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physical_normal_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physical_normal_trace_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_finite_small_flux_cover_with_physical_normal_trace_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_finite_small_flux_cover_with_physical_normal_trace_constants

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physicalCompactMass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physicalCompactMass_bound

end AxiomCheck
