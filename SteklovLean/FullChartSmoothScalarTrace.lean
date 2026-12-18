module

public import SteklovLean.FullChartSmoothBoundaryScalar
public import SteklovLean.FullChartCompactBoundaryCompatibility

@[expose] public section

/-!
# The original weak value trace reads a genuinely C² physical scalar

Only the global weighted L² scalar equality is assumed. Actual chart measure
transport gives the localized scalar equality. Local weak uniqueness derives
the normal derivative equality, so the trace equals the literal boundary value.
No boundary trace compatibility or derivative-slot equality is an input.
-/

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartSmoothScalarTrace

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

include hx hrho hpos in
/-- The original completed value becomes the literal localized scalar on the
closed physical half-plane by actual chart and affine measure transport. -/
theorem coordinateValue_ae_scalar :
    coordinateValue e μ C F rho δ hE P.chartIndex (K := P.buffer) P.cutoff P.modelPoint x
      =ᵐ[volume.restrict upperHalfPlane] scalar e C P f := by
  let J := FullChartCoherentWeakJet.coherentJet ((𝓡∂ 2).transContinuousLinearEquiv e)
    μ (halfSpaceBasis e) C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff x
  have hJ := FullChartCoherentWeakJet.coherentJet_value_ae ((𝓡∂ 2).transContinuousLinearEquiv e)
    μ (halfSpaceBasis e) C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff x
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (C.centres P.chartIndex)
      hrho hpos (2 * δ) P.compact_buffer P.buffer_subset_target (ae_restrict_of_ae hx)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq P.compact_buffer.measurableSet).mp
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := P.cutoff)) hp)
  have ht := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint) J.1 (hJ.trans hi)
  have hv := coordinateValue_ae e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
  have he : coordinateValue e μ C F rho δ hE P.chartIndex (K := P.buffer) P.cutoff P.modelPoint x
      =ᵐ[volume] (P.buffer.indicator (fun y ↦ P.cutoff y *
        f ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres P.chartIndex)).symm y))) ∘
          (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm := hv.symm.trans ht
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_upperHalfPlane] with y hy hyu
  rw [hy]
  dsimp only [Function.comp_apply, scalar]
  let z := (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm y
  by_cases hz : z ∈ P.buffer
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    have hc : P.cutoff z = 0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ hz
      (P.support_range ⟨hs, FullChartBoundaryPullbackApprox.uncenter_mem_range e P.modelPoint
        P.modelPoint_mem_frontier hyu⟩))
    change 0 = P.cutoff z * _
    rw [hc, zero_mul]

include hx hrho hpos in
/-- Weak uniqueness forces the actual local normal slot to be the within
derivative of the C² scalar. This is derived from scalar equality alone. -/
theorem coordinateNormal_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) :
    ((coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x).2.1 0 : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (scalar e C P f) 0 := by
  let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
  have hv0 : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      coordinateValue e μ C F rho δ hE P.chartIndex (K := P.buffer) P.cutoff P.modelPoint x :=
    ae_restrict_of_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x)
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] scalar e C P f :=
    hv0.trans (coordinateValue_ae_scalar e μ C F rho δ hE hrho hpos P x f hx)
  have H := coordinateJet_weak e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint P.support_interior P.modelPoint_mem_frontier x 0 0
  have H1 : HasWeakLineDerivAtOnLocallyL2 volume (J.1 : CoordinatePlane → ℝ) (J.2.1 0)
      (coordinateAxis 0) openUpperHalfPlane :=
    ⟨H.1.1, fun K _ _ ↦ ⟨(Lp.memLp J.1).restrict K, (Lp.memLp (J.2.1 0)).restrict K⟩⟩
  have H1' := H1.congr_ae_on
    ((ae_imp_of_ae_restrict hv).mono (fun y hy hyu ↦ hy (open_upper_subset hyu)))
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  have hS := contDiffOn_scalar e C P hf
  have hmem := memLp_scalar_and_normal e C P hf
  have H2 : HasWeakLineDerivAtOnLocallyL2 volume (scalar e C P f)
      (withinPartial (scalar e C P f) 0) (coordinateAxis 0) openUpperHalfPlane := by
    refine ⟨weak_withinPartial (hS.of_le (by norm_num)) 0, ?_⟩
    intro K _ hKU
    have hm := Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl (volume : Measure CoordinatePlane))
    exact ⟨hmem.1.mono_measure hm, hmem.2.mono_measure hm⟩
  have he := H1'.unique_on isOpen_upper H2
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem isOpen_upper.measurableSet] with y hy hyu
  exact hy hyu

include hx hrho hpos in
/-- The original patch value trace is the literal boundary restriction of
its localized C² scalar, proved from the original weighted scalar reading. -/
theorem valueTrace_ae_scalar
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 f) :
    (FullChartCompactBoundaryCompatibility.valueTrace e μ C F rho δ hE hrho hpos P x : ℝ → ℝ)
      =ᵐ[volume] fun t ↦ scalar e C P f (boundaryPoint t) := by
  have h := HalfSpaceWithinGreen.valueTrace_eq_boundary
    (coordinateInteriorApprox e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x P.support_interior P.modelPoint_mem_frontier)
    ((contDiffOn_scalar e C P hf).of_le (by norm_num)) (hasCompactSupport_scalar e C P f)
    (coordinateValue_ae_scalar e μ C F rho δ hE hrho hpos P x f hx)
    (coordinateNormal_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf)
  exact (coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x P.support_interior P.modelPoint_mem_frontier).trans h

end SteklovLean.FullChartSmoothScalarTrace

/-- info: 'SteklovLean.FullChartSmoothScalarTrace.coordinateValue_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarTrace.coordinateValue_ae_scalar

/-- info: 'SteklovLean.FullChartSmoothScalarTrace.coordinateNormal_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarTrace.coordinateNormal_ae_scalar

/-- info: 'SteklovLean.FullChartSmoothScalarTrace.valueTrace_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartSmoothScalarTrace.valueTrace_ae_scalar
