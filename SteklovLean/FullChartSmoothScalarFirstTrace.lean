module

public import SteklovLean.FullChartSmoothScalarTrace

@[expose] public section

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartSmoothScalarFirstTrace

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartCompactBoundaryCompatibility FullChartAffineWeakJet FullChartBoundaryDensity
open FullChartBoundaryTraceOperator HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen HalfSpaceWithinApprox FullChartSmoothBoundaryScalar
open AffineHaarWeakTransport WeakDeriv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

variable (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (x : Domain e μ C F rho δ hE) (f : M → ℝ)
  (hx : ((show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
    CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv e)
      μ (halfSpaceBasis e) C F rho δ hE x) : M → ℝ)
        =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ] f)

open FullChartSmoothScalarTrace
include hx hrho hpos

/-- Both first weak slots agree with the actual within derivatives, from scalar equality alone. -/
theorem coordinateFirst_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) (i : Fin 2) :
    ((coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x).2.1 i : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (scalar e C P f) i := by
  let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
  have hv0 : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      coordinateValue e μ C F rho δ hE P.chartIndex (K := P.buffer) P.cutoff P.modelPoint x :=
    ae_restrict_of_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x)
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] scalar e C P f :=
    hv0.trans (coordinateValue_ae_scalar e μ C F rho δ hE hrho hpos P x f hx)
  have H := coordinateJet_weak e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint P.support_interior P.modelPoint_mem_frontier x i 0
  have H1 : HasWeakLineDerivAtOnLocallyL2 volume (J.1 : CoordinatePlane → ℝ) (J.2.1 i)
      (coordinateAxis i) openUpperHalfPlane :=
    ⟨H.1.1, fun K _ _ ↦ ⟨(Lp.memLp J.1).restrict K, (Lp.memLp (J.2.1 i)).restrict K⟩⟩
  have H1' := H1.congr_ae_on
    ((ae_imp_of_ae_restrict hv).mono (fun y hy hyu ↦ hy (open_upper_subset hyu)))
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  have hS := contDiffOn_scalar e C P hf
  have hmem := memLp_scalar_and_normal e C P hf
  have hmemi := memLp_withinPartial (hS.of_le (by norm_num)) (hasCompactSupport_scalar e C P f) i 2
  have H2 : HasWeakLineDerivAtOnLocallyL2 volume (scalar e C P f)
      (withinPartial (scalar e C P f) i) (coordinateAxis i) openUpperHalfPlane := by
    refine ⟨weak_withinPartial (hS.of_le (by norm_num)) i, ?_⟩
    intro K _ hKU
    have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hmem.1.mono_measure hm, hmemi.mono_measure hm⟩
  have he := H1'.unique_on isOpen_upper H2
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem isOpen_upper.measurableSet] with y hy hyu
  exact hy hyu

/-- Every second weak slot is forced by the same scalar representative. -/
theorem coordinateSecond_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) (i j : Fin 2) :
    ((coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x).2.2 i j : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (withinPartial (scalar e C P f) i) j := by
  let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
  have hv := coordinateFirst_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i
  have H := coordinateJet_weak e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint P.support_interior P.modelPoint_mem_frontier x i j
  have H1 : HasWeakLineDerivAtOnLocallyL2 volume (J.2.1 i : CoordinatePlane → ℝ) (J.2.2 i j)
      (coordinateAxis j) openUpperHalfPlane :=
    ⟨H.1.2, fun K _ _ ↦ ⟨(Lp.memLp (J.2.1 i)).restrict K, (Lp.memLp (J.2.2 i j)).restrict K⟩⟩
  have H1' := H1.congr_ae_on
    ((ae_imp_of_ae_restrict hv).mono (fun y hy hyu ↦ hy (open_upper_subset hyu)))
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  have hS := contDiffOn_scalar e C P hf
  have hSi := contDiffOn_withinPartial hS i
  have hci := hasCompactSupport_withinPartial (hasCompactSupport_scalar e C P f) i
  have hm1 := memLp_withinPartial (hS.of_le (by norm_num)) (hasCompactSupport_scalar e C P f) i 2
  have hm2 := memLp_withinPartial hSi hci j 2
  have H2 : HasWeakLineDerivAtOnLocallyL2 volume (withinPartial (scalar e C P f) i)
      (withinPartial (withinPartial (scalar e C P f) i) j) (coordinateAxis j) openUpperHalfPlane := by
    refine ⟨weak_withinPartial hSi j, ?_⟩
    intro K _ hKU
    have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hm1.mono_measure hm, hm2.mono_measure hm⟩
  have he := H1'.unique_on isOpen_upper H2
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem isOpen_upper.measurableSet] with y hy hyu
  exact hy hyu

/-- Both coordinate first traces read the genuine derivatives of the localized scalar. -/
theorem firstTrace_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) (i : Fin 2) :
    (FullChartCompactBoundaryCompatibility.firstTrace e μ C F rho δ hE hrho hpos P i x : ℝ → ℝ)
      =ᵐ[volume] fun t ↦ withinPartial (scalar e C P f) i (boundaryPoint t) := by
  have h := HalfSpaceWithinGreen.firstTrace_eq_boundary
    (coordinateInteriorApprox e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x P.support_interior P.modelPoint_mem_frontier)
    i (contDiffOn_withinPartial (contDiffOn_scalar e C P hf) i)
    (hasCompactSupport_withinPartial (hasCompactSupport_scalar e C P f) i)
    (coordinateFirst_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i)
    (coordinateSecond_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i 0)
  exact (coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x P.support_interior P.modelPoint_mem_frontier i).trans h

/-- The existing metric conormal line reads the actual localized scalar derivatives. -/
theorem conormalLine_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) :
    conormalLine e μ C F rho δ hE hrho hpos P x =ᵐ[volume]
      fun t ↦ ∑ i : Fin 2, FullChartBoundaryParameter.lineCoeff e P.modelPoint
        (C.centres P.chartIndex) F i t * withinPartial (scalar e C P f) i (boundaryPoint t) := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i : Fin 2,
      (FullChartCompactBoundaryCompatibility.firstTrace e μ C F rho δ hE hrho hpos P i x : ℝ → ℝ) t =
        withinPartial (scalar e C P f) i (boundaryPoint t) :=
    Filter.eventually_all.mpr (fun i ↦ firstTrace_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i)
  filter_upwards [h] with t ht
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg
    (fun z ↦ FullChartBoundaryParameter.lineCoeff e P.modelPoint (C.centres P.chartIndex) F i t * z) (ht i))

end SteklovLean.FullChartSmoothScalarFirstTrace

/-- info: 'SteklovLean.FullChartSmoothScalarFirstTrace.coordinateFirst_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarFirstTrace.coordinateFirst_ae_scalar

/-- info: 'SteklovLean.FullChartSmoothScalarFirstTrace.coordinateSecond_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarFirstTrace.coordinateSecond_ae_scalar

/-- info: 'SteklovLean.FullChartSmoothScalarFirstTrace.firstTrace_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarFirstTrace.firstTrace_ae_scalar

/-- info: 'SteklovLean.FullChartSmoothScalarFirstTrace.conormalLine_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarFirstTrace.conormalLine_ae_scalar
