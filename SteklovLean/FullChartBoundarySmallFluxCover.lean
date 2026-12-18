module

public import SteklovLean.FullChartBoundaryFrozenNormalizer
public import SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate

@[expose] public section

/-!
# Boundary patches with absorbably small flux oscillation

Continuity of the four flux coefficients and compactness of the physical boundary produce a finite
cover whose entire compact buffers satisfy the coefficient-freezing absorption threshold.
-/

noncomputable section

open Bundle Manifold Set Filter Function Metric Module
open scoped Manifold Topology ContDiff

namespace SteklovLean.FullChartBoundarySmallFluxCover

open ImmersionCoordinates ImmersionPullbackMetric BoundaryInteriorAtlas
open FullChartFiniteBoundaryCover FullChartBoundaryFrozenNormalizer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- At each physical boundary point one can choose a genuine patch and a nonnegative coefficient
error which is small enough for absorption on the whole compact patch buffer. -/
theorem exists_patch_at_small_flux_bounded
    {p : M} (hp : p ∈ (I e).boundary M) :
    let metric := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (P : Patch (I e) C) (err : ℝ), P.anchor.val = p ∧
      (∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ err ∧
      (∀ y ∈ P.buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F P y k l - frozenBoundaryFluxMatrix e C F P k l‖ ≤ err) ∧
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F P) * err) ≤ 1 / 2 := by
  intro metric instMetric instContinuous
  obtain ⟨P0, hP0⟩ := exists_patch_at (I e) C hp
  let A0 := frozenBoundaryFluxMatrix e C F P0
  let D := WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
    ConjugateMetricMatrix.boundaryNormalizationErrorConstant A0
  let err : ℝ := 1 / (2 * (D + 1))
  have hD : 0 ≤ D := mul_nonneg
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant_nonneg
    (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg A0)
  have herr : 0 < err := by dsimp only [err]; positivity
  let z := P0.modelPoint
  let target := (extChartAt (I e) (C.centres P0.chartIndex)).target
  have hz : z ∈ target := P0.modelPoint_mem_target
  have hnear (k l : Fin 2) :
      {y | ‖boundaryFluxMatrixAt e C F P0 y k l -
        frozenBoundaryFluxMatrix e C F P0 k l‖ ≤ err} ∈ 𝓝[target] z := by
    have hc := (boundaryFluxMatrixAt_apply_continuousOn e C F P0 k l) z hz
    have ht := Metric.tendsto_nhds.mp hc err herr
    filter_upwards [ht] with y hy
    change ‖boundaryFluxMatrixAt e C F P0 y k l -
      boundaryFluxMatrixAt e C F P0 P0.modelPoint k l‖ ≤ err
    simpa only [Real.dist_eq, dist_eq_norm] using hy.le
  let W := {y | ∀ k l : Fin 2,
    ‖boundaryFluxMatrixAt e C F P0 y k l -
      frozenBoundaryFluxMatrix e C F P0 k l‖ ≤ err}
  have hWtarget : W ∈ 𝓝[target] z := by
    change ∀ᶠ y in 𝓝[target] z, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C F P0 y k l -
        frozenBoundaryFluxMatrix e C F P0 k l‖ ≤ err
    exact Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun l ↦ hnear k l
  have htargetRange : target ∈ 𝓝[range (I e)] z :=
    extChartAt_target_mem_nhdsWithin_of_mem hz
  have hle : 𝓝[range (I e)] z ≤ 𝓝[target] z := by
    exact le_inf inf_le_left (le_principal_iff.mpr htargetRange)
  have hW : W ∈ 𝓝[range (I e)] z := hle hWtarget
  have hpSource : p ∈ (extChartAt (I e) (C.centres P0.chartIndex)).source := by
    rw [← hP0]
    exact P0.core_subset_source (P0.region_subset_core P0.anchor_mem_region)
  have hzEq : P0.modelPoint = extChartAt (I e) (C.centres P0.chartIndex) p := by
    simp only [Patch.modelPoint, hP0]
  obtain ⟨P, hPa, hPi, hPW, hPcut⟩ := exists_patch_at_buffer_subset_bounded
    (I e) C hp P0.chartIndex hpSource (W := W) (by rw [← hzEq]; exact hW)
  have hvar (y : E) : boundaryFluxMatrixAt e C F P y =
      boundaryFluxMatrixAt e C F P0 y := by
    simp only [boundaryFluxMatrixAt, hPi]
  have hfreeze : frozenBoundaryFluxMatrix e C F P = A0 := by
    apply Matrix.ext
    intro k l
    simp only [frozenBoundaryFluxMatrix, A0, Patch.modelPoint, hPi, hPa, hP0]
  refine ⟨P, err, hPa, hPcut, herr.le, ?_, ?_⟩
  · intro y hy k l
    rw [hvar, hfreeze]
    exact hPW hy k l
  · rw [hfreeze]
    rw [show WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant A0 * err) = D * err by
        dsimp only [D]; ring]
    dsimp only [err]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (D + 1))).2
    nlinarith

/-- Compatibility form of the small-flux patch theorem. -/
theorem exists_patch_at_small_flux
    {p : M} (hp : p ∈ (I e).boundary M) :
    let metric := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (P : Patch (I e) C) (err : ℝ), P.anchor.val = p ∧ 0 ≤ err ∧
      (∀ y ∈ P.buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F P y k l - frozenBoundaryFluxMatrix e C F P k l‖ ≤ err) ∧
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F P) * err) ≤ 1 / 2 := by
  intro metric instMetric instContinuous
  obtain ⟨P, err, hPa, _hcut, herr, hclose, hsmall⟩ :=
    exists_patch_at_small_flux_bounded e C F hp
  exact ⟨P, err, hPa, herr, hclose, hsmall⟩

/-- Compactness extracts a finite cover carrying the same pointwise absorption conclusions. -/
theorem exists_finite_small_flux_cover
    (hboundary : IsCompact ((I e).boundary M)) :
    let metric := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C) (err : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F (P i) y k l -
          frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ err i) ∧
      ∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F (P i)) * err i) ≤ 1 / 2 := by
  intro metric instMetric instContinuous
  classical
  choose P err hdata using fun p : (I e).boundary M ↦
    exists_patch_at_small_flux e C F p.property
  have hcover : (I e).boundary M ⊆ ⋃ p : (I e).boundary M, (P p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    simpa only [hdata ⟨p, hp⟩ |>.1] using (P ⟨p, hp⟩).anchor_mem_region
  obtain ⟨s, hs⟩ := hboundary.elim_finite_subcover
    (fun p : (I e).boundary M ↦ (P p).region) (fun p ↦ (P p).open_region) hcover
  let pick (i : Fin (Fintype.card s)) : (I e).boundary M :=
    ((Fintype.equivFin s).symm i).val
  refine ⟨Fintype.card s, fun i ↦ P (pick i), fun i ↦ err (pick i), ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
    refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
    simpa only [pick, Equiv.symm_apply_apply] using hpq
  · intro i
    exact (hdata (pick i)).2.1
  · intro i
    exact (hdata (pick i)).2.2.1
  · intro i
    exact (hdata (pick i)).2.2.2

/-- The finite small-flux cover with the actual cutoff range retained for the
convex localization used by the Rellich coefficient. -/
theorem exists_finite_small_flux_cover_bounded
    (hboundary : IsCompact ((I e).boundary M)) :
    let metric := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace (I e) q) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C) (err : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C F (P i) y k l -
          frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ err i) ∧
      ∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C F (P i)) * err i) ≤ 1 / 2 := by
  intro metric instMetric instContinuous
  classical
  choose P err hdata using fun p : (I e).boundary M ↦
    exists_patch_at_small_flux_bounded e C F p.property
  have hcover : (I e).boundary M ⊆ ⋃ p : (I e).boundary M, (P p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    simpa only [hdata ⟨p, hp⟩ |>.1] using (P ⟨p, hp⟩).anchor_mem_region
  obtain ⟨s, hs⟩ := hboundary.elim_finite_subcover
    (fun p : (I e).boundary M ↦ (P p).region) (fun p ↦ (P p).open_region) hcover
  let pick (i : Fin (Fintype.card s)) : (I e).boundary M :=
    ((Fintype.equivFin s).symm i).val
  refine ⟨Fintype.card s, fun i ↦ P (pick i), fun i ↦ err (pick i),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
    refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
    simpa only [pick, Equiv.symm_apply_apply] using hpq
  · intro i x
    exact (hdata (pick i)).2.1 x
  · intro i
    exact (hdata (pick i)).2.2.1
  · intro i
    exact (hdata (pick i)).2.2.2.1
  · intro i
    exact (hdata (pick i)).2.2.2.2

end SteklovLean.FullChartBoundarySmallFluxCover

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundarySmallFluxCover.exists_patch_at_small_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySmallFluxCover.exists_patch_at_small_flux

/-- info: 'SteklovLean.FullChartBoundarySmallFluxCover.exists_finite_small_flux_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySmallFluxCover.exists_finite_small_flux_cover

/-- info: 'SteklovLean.FullChartBoundarySmallFluxCover.exists_patch_at_small_flux_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySmallFluxCover.exists_patch_at_small_flux_bounded

/-- info: 'SteklovLean.FullChartBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded

end AxiomCheck
