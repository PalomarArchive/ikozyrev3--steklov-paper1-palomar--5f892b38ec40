module

public import SteklovLean.FullChartSmoothScalarFirstTrace
public import SteklovLean.HalfSpacePlateauJetMultiplier

@[expose] public section

/-!
# The complete local coordinate jet of a smooth geometric scalar

For an actual smooth compatible element, scalar preservation and local weak uniqueness identify
all seven entries of the transported boundary-chart jet with the value and one-sided classical
derivatives of the localized scalar.  This packages the separate value, first, and second
identifications into the form used by the coordinate `W²,²` energy estimates.
-/

noncomputable section

open Bundle Manifold Set Function Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.FullChartSmoothCoordinateJet

open InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet FullChartBoundaryDensity HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceWithinApprox
open FullChartSmoothBoundaryScalar FullChartSmoothScalarTrace
open FullChartSmoothScalarFirstTrace HalfSpacePlateauJetMultiplier
open FullChartCompactBoundaryCompatibility

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (x : Domain e μ C F rho δ hE) (f : M → ℝ)
  (hx : ((show Lp ℝ 2
      (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
    CompatibleWeakLaplacian.completedValueToW02
      ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE x) :
        M → ℝ) =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e)
          μ (halfSpaceBasis e) rho δ] f)

include hx hrho hpos in
/-- The transported coordinate jet of a smooth scalar is its complete one-sided classical jet,
almost everywhere on the physical half-plane. -/
theorem coordinateJet_ae_withinJet
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (modelWithCornersSelf ℝ ℝ) 2 f) :
    let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
    ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      J.1 q = (withinJet (scalar e C P f) q).value ∧
      (∀ i, J.2.1 i q = (withinJet (scalar e C P f) q).first i) ∧
      ∀ i j, J.2.2 i j q = (withinJet (scalar e C P f) q).second i j := by
  let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
    P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x
  have hv0 : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      coordinateValue e μ C F rho δ hE P.chartIndex (K := P.buffer) P.cutoff
        P.modelPoint x :=
    ae_restrict_of_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos P.chartIndex
      P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint x)
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      scalar e C P f :=
    hv0.trans (coordinateValue_ae_scalar e μ C F rho δ hE hrho hpos P x f hx)
  have hfirst : ∀ i : Fin 2, (J.2.1 i : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane] withinPartial (scalar e C P f) i :=
    fun i ↦ coordinateFirst_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i
  have hsecond : ∀ i j : Fin 2, (J.2.2 i j : CoordinatePlane → ℝ)
      =ᵐ[volume.restrict upperHalfPlane]
        withinPartial (withinPartial (scalar e C P f) i) j :=
    fun i j ↦ coordinateSecond_ae_scalar e μ C F rho δ hE hrho hpos P x f hx hf i j
  dsimp only
  filter_upwards [hv, ae_all_iff.mpr hfirst,
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hsecond i))] with q hq hq1 hq2
  exact ⟨hq, fun i ↦ hq1 i, fun i j ↦ hq2 i j⟩

/-- For an actual compatible carrier, equality of its raw scalar with a smooth representative
is enough to identify every transported coordinate slot with the representative's within jet. -/
theorem coordinateJet_coe_ae_withinJet
    (u : CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    (hufn : (InvariantWeakW22T.raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ
      (halfSpaceBasis e) u.1).fn = f)
    (hf : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (modelWithCornersSelf ℝ ℝ) 2 f) :
    let J := coordinateJet e μ C F rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target P.cutoff P.smooth_cutoff P.modelPoint
      (u : UniformSpace.Completion (CompatibleWeakW22
        ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
        (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      J.1 q = (withinJet (scalar e C P f) q).value ∧
      (∀ i, J.2.1 i q = (withinJet (scalar e C P f) q).first i) ∧
      ∀ i j, J.2.2 i j q = (withinJet (scalar e C P f) q).second i j := by
  have hx : ((show Lp ℝ 2
      (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
    CompatibleWeakLaplacian.completedValueToW02
      ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE
      (u : UniformSpace.Completion (CompatibleWeakW22
        ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
        (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))) : M → ℝ)
      =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ
        (halfSpaceBasis e) rho δ] f :=
    (CompatibleWeakLaplacian.completedValueToW02_coe_ae
      ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE u).trans
        (.of_eq hufn)
  exact coordinateJet_ae_withinJet e μ C F rho δ hE hrho hpos P
    (u : UniformSpace.Completion (CompatibleWeakW22
      ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) F
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) f hx hf

/-- info: 'SteklovLean.FullChartSmoothCoordinateJet.coordinateJet_ae_withinJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_ae_withinJet

/-- info: 'SteklovLean.FullChartSmoothCoordinateJet.coordinateJet_coe_ae_withinJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_coe_ae_withinJet

end SteklovLean.FullChartSmoothCoordinateJet
