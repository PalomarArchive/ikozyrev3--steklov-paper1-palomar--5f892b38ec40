module

public import SteklovLean.FullChartBoundaryPrincipalRhsOperator

@[expose] public section

/-!
# Peetre estimate for the genuine localized boundary Green carrier

This module specializes the inverse-normalizer estimate to the actual
partition-multiplied coordinate Green jet.  Its zero seam traces are derived
from the global zero Dirichlet trace, so no abstract one-sided Green data or
trace hypotheses remain at the boundary-chart interface.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Matrix
open scoped ContDiff Manifold Topology ENNReal Matrix BigOperators

namespace SteklovLean.FullChartBoundaryLocalizedPeetre

open ImmersionCoordinates BoundaryInteriorAtlas FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryLocalizationSystem FullChartBoundaryJetSystem
open FullChartCompactBoundaryCompatibility FullChartBoundaryTraceOperator
open FullChartGlobalZeroTraceLocal FullChartGlobalBoundaryMeasure
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open FullChartBoundaryLocalizedOddExtension FullChartBoundaryNormalizedOddExtension
open FullChartBoundaryFrozenNormalizer FullChartBoundaryNormalizedGreenTrace
open FullChartBoundaryPrincipalRhsOperator
open InvariantWeakW22CompactW12Restriction
open FullChartCompactW12Readings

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

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "A" => C.fullAtlas I
local notation "QSpace" => CompatibleQuadraticHilbert.Space I μ b F rho δ hE A
local notation "X" => FullChartCompactBoundaryCompatibility.Domain
  e μ C F rho δ hE

/-- The exact right side produced by boundary absorption and factorization. -/
def boundaryPeetreRhs {r : ℕ} (P : Fin r → Patch I C)
    (Q : Partition I C P) (i : Fin r) (W : WholePlaneWeakW22) (x : QSpace) : ℝ :=
  let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
  2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
    (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
      (‖normalizedBoundaryLaplacianPost e μ C F rho δ hrho hpos P Q i‖ *
          ‖CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE A
              (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x)‖ +
       ‖normalizedBoundaryLowerPost
          e μ C F rho δ hE hrho hpos P Q i‖ *
          ‖quadraticCompactW12Restriction I μ b F rho δ hE A
            (chartRegion I C (P i).chartIndex (P i).compact_buffer
              (P i).buffer_subset_target) x‖))

/-- Sum of the four explicit inverse-normalizer factors. -/
def inverseNormalizedHessianSumFactor
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) : ℝ :=
  ∑ k : Fin 2, ∑ l : Fin 2, inverseNormalizedHessianFactor L k l

/-- Once the normalized standard estimate is available, every second slot
of the genuine localized coordinate Green jet satisfies the factored bound. -/
theorem localizedSecond_le_of_standardBound {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (hscale : 0 < scale)
    (J : (j : Fin r) → Jet e μ C F rho δ hE hrho hpos (P j) scale hscale)
    (hwindow : ∀ j, coreParameters e C (P j) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads
      e μ C F rho δ hE hrho hpos hboundary V N)
    (x : QSpace)
    (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
    (i : Fin r) (k l : Fin 2)
    (hbound :
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      let W := localizedNormalizedOddExtension
        e μ C F rho δ hE hrho hpos hboundary
          P Q J hwindow V N hread xc hx i
      let L := ContinuousLinearEquiv.refl ℝ CoordinatePlane
      (∑ kl : Fin 2 × Fin 2,
        ‖WholePlaneWeakW22NormalizedIdentityEstimate.standardSecond
          L W kl.1 kl.2‖) ≤
        2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (‖WholePlaneWeakW22NormalizedIdentityEstimate.standardValue L W‖ +
            ‖normalizedBoundaryPrincipalRhsOperator
              e μ C F rho δ hE hrho hpos P Q i x‖)) :
    let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
    let W := localizedNormalizedOddExtension
      e μ C F rho δ hE hrho hpos hboundary
        P Q J hwindow V N hread xc hx i
    (eLpNorm
      (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i k l)
      2 (volume.restrict upperHalfPlane)).toReal ≤
        inverseNormalizedHessianFactor (boundaryNormalizerEquiv e C F (P i)) k l *
          boundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i W x := by
  dsimp only
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q xc i
  have htr := localizedCoordinateGreen_trace_zero
    e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread xc hx i
  have H := eLpNorm_second_le_factored_of_principalRhs
    e μ C F rho δ hE hrho hpos P Q i G htr.1 htr.2 x k l hbound
  simpa only [G, boundaryPeetreRhs, localizedNormalizedOddExtension] using H

set_option maxHeartbeats 600000 in
/-- For the canonical metric induced by the immersion, coefficient
smallness alone supplies the standard estimate, hence the genuine localized
second slot has the complete factored Peetre bound. -/
theorem localizedSecond_le_factored_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → Jet e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
      (hread : FullChartGlobalL2Traces.Reads
        e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace)
      (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
      (ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F (P i) y k l -
          frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2)
      (k l : Fin 2),
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      let W := localizedNormalizedOddExtension
        e μ C F rho δ hE hrho hpos hboundary
          P Q J hwindow V N hread xc hx i
      (eLpNorm
        (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i k l)
        2 (volume.restrict upperHalfPlane)).toReal ≤
          inverseNormalizedHessianFactor (boundaryNormalizerEquiv e C F (P i)) k l *
            boundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i W x := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall k l
  have hb := sum_norm_standardSecond_le_normalizedBoundaryPrincipalRhs_induced
    e μ C F rho δ hE hrho hpos P Q i hboundary
      hscale J hwindow V N hread x hx ε hε hclose hsmall
  exact localizedSecond_le_of_standardBound
    e μ C F rho δ hE hrho hpos P Q hscale J hwindow hboundary
      V N hread x hx i k l hb

set_option maxHeartbeats 600000 in
/-- The four genuine localized second slots satisfy one summed Peetre
estimate with a fixed factor depending only on the frozen boundary chart. -/
theorem sum_localizedSecond_le_factored_induced {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    (hboundary : IsCompact
      (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → Jet e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
      (hread : FullChartGlobalL2Traces.Reads
        e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace)
      (hx : V (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x) = 0)
      (ε : ℝ) (hε : 0 ≤ ε)
      (hclose : ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F (P i) y k l -
          frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε)
      (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F (P i)) * ε) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
      let W := localizedNormalizedOddExtension
        e μ C F rho δ hE hrho hpos hboundary
          P Q J hwindow V N hread xc hx i
      (∑ k : Fin 2, ∑ l : Fin 2,
        (eLpNorm
          (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i k l)
          2 (volume.restrict upperHalfPlane)).toReal) ≤
        inverseNormalizedHessianSumFactor (boundaryNormalizerEquiv e C F (P i)) *
          boundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i W x := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  have hb := sum_norm_standardSecond_le_normalizedBoundaryPrincipalRhs_induced
    e μ C F rho δ hE hrho hpos P Q i hboundary
      hscale J hwindow V N hread x hx ε hε hclose hsmall
  let xc := CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x
  let W := localizedNormalizedOddExtension
    e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread xc hx i
  let R := boundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i W x
  have hs (k l : Fin 2) :
      (eLpNorm
        (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q xc i k l)
        2 (volume.restrict upperHalfPlane)).toReal ≤
      inverseNormalizedHessianFactor (boundaryNormalizerEquiv e C F (P i)) k l * R := by
    exact localizedSecond_le_of_standardBound
      e μ C F rho δ hE hrho hpos P Q hscale J hwindow hboundary
        V N hread x hx i k l hb
  calc
    _ ≤ ∑ k : Fin 2, ∑ l : Fin 2,
        inverseNormalizedHessianFactor (boundaryNormalizerEquiv e C F (P i)) k l * R := by
      gcongr with k l
      exact hs k l
    _ = inverseNormalizedHessianSumFactor (boundaryNormalizerEquiv e C F (P i)) * R := by
      simp only [inverseNormalizedHessianSumFactor, Fin.sum_univ_two]
      ring
    _ = _ := by rfl

end SteklovLean.FullChartBoundaryLocalizedPeetre

/-- info: 'SteklovLean.FullChartBoundaryLocalizedPeetre.boundaryPeetreRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedPeetre.boundaryPeetreRhs

/-- info: 'SteklovLean.FullChartBoundaryLocalizedPeetre.localizedSecond_le_of_standardBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedPeetre.localizedSecond_le_of_standardBound

/-- info: 'SteklovLean.FullChartBoundaryLocalizedPeetre.localizedSecond_le_factored_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedPeetre.localizedSecond_le_factored_induced

/-- info: 'SteklovLean.FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor

/-- info: 'SteklovLean.FullChartBoundaryLocalizedPeetre.sum_localizedSecond_le_factored_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedPeetre.sum_localizedSecond_le_factored_induced
