module

public import SteklovLean.FullChartBoundaryNormalizedOddExtension
public import SteklovLean.FullChartInteriorPrincipalPart

@[expose] public section

/-!
# The localized boundary principal part in physical coordinates

This module identifies the coordinate-matrix contraction underlying the
corrected normalized odd carrier with the completed intrinsic Laplacian and
the first cutoff commutator.  The second, tangential partition commutator is
handled by `FullChartBoundaryNormalizedOddExtension`.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Matrix
open scoped ContDiff Manifold Topology ENNReal BigOperators Matrix

namespace SteklovLean.FullChartBoundaryPrincipalPart

open ImmersionCoordinates BoundaryInteriorAtlas AffineHaarWeakTransport
open FullChartAffineWeakJet FullChartAffineCoreJet FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility FullChartBoundaryFrozenNormalizer
open FullChartInteriorPrincipalPart
open LeviCompatibleWeakW22 HalfSpaceW22Extension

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

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "X" => Domain e μ C F rho δ hE

/-- A measurable part of an extended chart target lies in its open
`chartU` almost everywhere.  The only omitted points are on the model
frontier, which is Haar-null. -/
theorem ae_mem_chartU_of_mem_of_subset_target
    (c : M) {Z : Set E} (hZT : Z ⊆ (extChartAt I c).target) :
    ∀ᵐ z ∂μ, z ∈ Z → z ∈ ClosableManifold.chartU I c := by
  have hfront : ∀ᵐ z ∂μ, z ∉ frontier (range I) := by
    rw [ae_iff]
    apply measure_mono_null
      (show {z : E | ¬z ∉ frontier (range I)} ⊆ frontier (range I) by
        intro z hz
        simpa only [mem_setOf_eq, not_not] using hz)
    exact ClosableManifold.measure_frontier_range_eq_zero I μ
  filter_upwards [hfront] with z hzfront hzZ
  refine ⟨hZT hzZ, ?_⟩
  have hzR := extChartAt_target_subset_range c (hZT hzZ)
  by_contra hzi
  apply hzfront
  rw [(ModelWithCorners.isClosed_range I).frontier_eq]
  exact ⟨hzR, hzi⟩

/-- Symmetry of the physical flux matrix removes the ordered-Hessian
transpose used by the stored weak-flux convention. -/
theorem boundaryFluxMatrixAt_contract_transpose
    (P : Patch I C) (z : E)
    (hz : z ∈ ClosableManifold.chartU I (C.centres P.chartIndex))
    (s : Fin 2 → Fin 2 → ℝ) :
    (∑ kl : Fin 2 × Fin 2,
      boundaryFluxMatrixAt e C F P z kl.1 kl.2 * s kl.2 kl.1) =
      ∑ kl : Fin 2 × Fin 2,
        boundaryFluxMatrixAt e C F P z kl.1 kl.2 * s kl.1 kl.2 := by
  have hpSource : (extChartAt I (C.centres P.chartIndex)).symm z ∈
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres P.chartIndex)).map_target hz.1
  have hsym := ImmersionChartFluxCalculus.fluxCoeff_symm F (halfSpaceBasis e)
    (C.centres P.chartIndex) _ hpSource 1 0
  simp only [boundaryFluxMatrixAt, MinimalConjugateMetric.fluxMatrix,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hsym]
  ring

set_option maxHeartbeats 400000

/-- In centered boundary coordinates, the genuine localized coordinate
Hessian contracts with the original flux matrix to give cutoff times the
completed intrinsic Laplacian plus the original cutoff commutator. -/
theorem coordinatePrincipal_eq_completedLaplacian_add_cutoffCommutator
    (P : Patch I C) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : Domain e μ C F rho δ hE,
      let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
      let v := coordinateJet e μ C F rho δ hE hrho hpos
        P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff P.modelPoint x
      let lap := CompatibleWeakLaplacian.completedLaplacianToW02
        I μ (halfSpaceBasis e) F rho δ hE (C.fullAtlas I)
      ∃ u : CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE,
        (u : Domain e μ C F rho δ hE) = x ∧
        ∀ᵐ y ∂(volume : Measure CoordinatePlane),
          T.symm y ∈ P.buffer →
          (∑ kl : Fin 2 × Fin 2,
            boundaryFluxMatrixAt e C F P (T.symm y) kl.1 kl.2 *
              v.2.2 kl.1 kl.2 y) =
            P.cutoff (T.symm y) *
                ImmersionChartFlux.area F (halfSpaceBasis e) (C.centres P.chartIndex)
                  ((extChartAt I (C.centres P.chartIndex)).symm (T.symm y)) *
                ((show Lp ℝ 2 (MS.mu0 I μ (halfSpaceBasis e) rho (δ + 2)) from
                  lap x) : M → ℝ)
                  ((extChartAt I (C.centres P.chartIndex)).symm (T.symm y)) +
              cutoffCommutator I μ (halfSpaceBasis e) C F rho δ hE
                P.chartIndex P.cutoff u (T.symm y) := by
  intro g instMetric instContinuous x
  let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target
    P.cutoff P.smooth_cutoff P.modelPoint x
  let lap := CompatibleWeakLaplacian.completedLaplacianToW02
    I μ (halfSpaceBasis e) F rho δ hE (C.fullAtlas I)
  obtain ⟨u, hu, hp⟩ := completed_principal_eq
    I μ (halfSpaceBasis e) C F rho δ hE hrho hpos P.chartIndex
      P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff x
  refine ⟨u, hu, ?_⟩
  have ht : ∀ᵐ y ∂(volume : Measure CoordinatePlane), ∀ k l : Fin 2,
      v.2.2 k l y =
        (FullChartCoherentWeakJet.coherentJet I μ (halfSpaceBasis e) C F rho δ hE
          hrho hpos P.chartIndex P.compact_buffer P.buffer_subset_target
            P.cutoff P.smooth_cutoff x).2.2 k l (T.symm y) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro l
    have hh := transportedJet_second_coe_ae I μ (halfSpaceBasis e) C F rho δ hE
      hrho hpos P.chartIndex P.compact_buffer P.buffer_subset_target
        P.cutoff P.smooth_cutoff volume (coordinateFrame e)
          (-coordinateFrame e P.modelPoint) x k l
    filter_upwards [hh] with y hy
    exact hy
  have hpT := ae_inverse μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint) hp
  have hchart := ae_mem_chartU_of_mem_of_subset_target
    e μ (C.centres P.chartIndex) P.buffer_subset_target
  have hchartT := ae_inverse μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint) hchart
  filter_upwards [ht, hpT, hchartT] with y hty hpy hcy hyK
  have hyU := hcy hyK
  have H := hpy hyK hyU
  let w := FullChartCoherentWeakJet.coherentJet I μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos P.chartIndex P.compact_buffer P.buffer_subset_target
      P.cutoff P.smooth_cutoff x
  have hswap := boundaryFluxMatrixAt_contract_transpose e C F P (T.symm y) hyU
    (fun k l ↦ w.2.2 k l (T.symm y))
  change (∑ kl : Fin 2 × Fin 2,
      boundaryFluxMatrixAt e C F P (T.symm y) kl.1 kl.2 *
        v.2.2 kl.1 kl.2 y) = _
  calc
    _ = ∑ kl : Fin 2 × Fin 2,
        boundaryFluxMatrixAt e C F P (T.symm y) kl.1 kl.2 *
          w.2.2 kl.1 kl.2 (T.symm y) := by
      apply Finset.sum_congr rfl
      intro kl _
      rw [hty kl.1 kl.2]
    _ = ∑ kl : Fin 2 × Fin 2,
        boundaryFluxMatrixAt e C F P (T.symm y) kl.1 kl.2 *
          w.2.2 kl.2 kl.1 (T.symm y) := hswap.symm
    _ = _ := by
      simpa only [Fintype.sum_prod_type, boundaryFluxMatrixAt,
        MinimalConjugateMetric.fluxMatrix, T, lap, w] using H

end SteklovLean.FullChartBoundaryPrincipalPart

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPrincipalPart.ae_mem_chartU_of_mem_of_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalPart.ae_mem_chartU_of_mem_of_subset_target

/-- info: 'SteklovLean.FullChartBoundaryPrincipalPart.boundaryFluxMatrixAt_contract_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalPart.boundaryFluxMatrixAt_contract_transpose

/-- info: 'SteklovLean.FullChartBoundaryPrincipalPart.coordinatePrincipal_eq_completedLaplacian_add_cutoffCommutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPrincipalPart.coordinatePrincipal_eq_completedLaplacian_add_cutoffCommutator

end AxiomCheck
