module

public import SteklovLean.RiemannianSmoothLocalGreen
public import SteklovLean.ConformalSmoothNormalTrace
public import SteklovLean.RiemannianPhysicalBoundaryPair

@[expose] public section

/-! # Local smooth Green with the genuine global boundary measure

Construct the actual normal derivative in physical L2 using smooth boundary
extension. The existing supported boundary pairing converts the local length
integral into an integral on the original surface with canonical length.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianSmoothPhysicalGreen
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open RiemannianSmoothGreenBoundary RiemannianGlobalBoundaryMeasure
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure (coreBoundary isCompact_coreBoundary coreBoundary_subset_source)

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : Model2 ≃L[ℝ] Model2)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ Model2
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
/-- The same metric with its regularity lowered to C1. -/
abbrev metricC1 : ContMDiffRiemannianMetric 𝓙 1 Model2
    (fun q : M ↦ TangentSpace 𝓙 q) :=
  { g with contMDiff := g.contMDiff.of_le (by simp) }
local notation "g₁" => metricC1 e g
local notation "ν" => boundaryMeasure e C g₁ hb

/-- A genuine smooth scalar has its genuine outward normal derivative in L2
of the compact physical boundary. The extension and integrability are proved. -/
theorem exists_normalL2 {u : M → ℝ} (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  ∃ v : BoundaryL2 e C g₁ hb, (v : M → ℝ) =ᵐ[ν] normalReading e u := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓙).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  have hs := ConformalSmoothNormalTrace.isSmoothBoundaryData_normalDerivativeRaw
    𝓙 e rfl g hu
  obtain ⟨F, hF, hFb⟩ := ConformalSmoothBoundaryExtension.exists_smooth_extension e hs
  have hFb' : EqOn F (normalReading e u) ((𝓙).boundary M) := hFb
  have hνb : ∀ᵐ q ∂ν, q ∈ (𝓙).boundary M := by
    rw [← (boundaryMeasure_spec e C g₁ hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  letI : IsFiniteMeasure ν := (boundaryMeasure_spec e C g₁ hb).1
  obtain ⟨B, hB⟩ := hb.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hm : MemLp F 2 ν := MemLp.of_bound hF.continuous.aestronglyMeasurable B (hνb.mono hB)
  refine ⟨hm.toLp F, ?_⟩
  filter_upwards [hm.coeFn_toLp, hνb] with q hq hqb
  exact hq.trans (hFb' hqb)

/-- Local intrinsic Green with the physical global length measure, for an
arbitrary smooth solution and a C1 test with support in the genuine patch core.
No zero trace is imposed on either scalar. -/
theorem physical_green (P : Patch 𝓙 C) {u f : M → ℝ}
    (hu : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ u) (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) 1 f)
    (hfS : tsupport f ⊆ P.core) :
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let rm := (Pointwise.riemannianMeasure 𝓙 (halfSpaceBasis e).addHaar b).restrict
    (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source
  Integrable (fun q ↦ inner ℝ (ContGrad.grad 𝓙 u q) (ContGrad.grad 𝓙 f q)) rm ∧
    Integrable (fun q ↦ RiemannianSmoothChartFlux.laplacianField 𝓙 u q * f q) rm ∧
    Integrable (fun q ↦ normalReading e u q * f q) ν ∧
    (∫ q, inner ℝ (ContGrad.grad 𝓙 u q) (ContGrad.grad 𝓙 f q) ∂rm) =
      (∫ q, normalReading e u q * f q ∂ν) -
        ∫ q, RiemannianSmoothChartFlux.laplacianField 𝓙 u q * f q ∂rm := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace 𝓙 q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle 𝓙 ∞ Model2 (fun q : M ↦ TangentSpace 𝓙 q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  obtain ⟨v, hv⟩ := exists_normalL2 e C g hb hu
  let z := P.modelPoint
  let c := C.centres P.chartIndex
  let B := coreBoundary e C P
  let n : ℝ → ℝ := fun t ↦ normalReading e u (physicalPoint e z c t)
  have hread : (v : M → ℝ) =ᵐ[(ν).restrict B] n ∘ boundaryCoordinate e z c := by
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (isCompact_coreBoundary e C P).measurableSet]
      with q hq hqb
    rw [hq]
    dsimp only [Function.comp_apply, n]
    rw [physicalPoint_boundaryCoordinate e z c
      P.modelPoint_mem_frontier (coreBoundary_subset_source e C P hqb) hqb.2]
  have hpair := RiemannianPhysicalBoundaryPair.integral_pair_eq_buffer e C g₁ hb P
    v n hread hf.continuous hfS
  have hlocal := RiemannianSmoothLocalGreen.physical_green e C P g₁ (hu.of_le (by simp)) hf hfS
  dsimp only at hlocal
  have heq : (fun q ↦ v q * f q) =ᵐ[ν] (fun q ↦ normalReading e u q * f q) :=
    hv.mono (fun _ h ↦ congrArg (fun a ↦ a * _) h)
  have hboundary : (∫ q, normalReading e u q * f q ∂ν) =
      ∫ t, normalReading e u (physicalPoint e z c t) * f (physicalPoint e z c t)
        ∂RiemannianBoundaryLengthMeasure.lengthMeasure e z c g₁
          (FullChartBoundaryBuffer.boundaryParameters e z P.buffer) :=
    (integral_congr_ae heq).symm.trans hpair.2
  exact ⟨hlocal.1, hlocal.2.1, hpair.1.congr heq,
    hlocal.2.2.2.trans (congrArg (fun a ↦ a - _) hboundary.symm)⟩

end SteklovLean.RiemannianSmoothPhysicalGreen

/-- info: 'SteklovLean.RiemannianSmoothPhysicalGreen.exists_normalL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothPhysicalGreen.exists_normalL2

/-- info: 'SteklovLean.RiemannianSmoothPhysicalGreen.physical_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothPhysicalGreen.physical_green
