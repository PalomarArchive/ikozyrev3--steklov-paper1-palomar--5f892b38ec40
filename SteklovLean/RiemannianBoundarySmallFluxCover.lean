module

public import SteklovLean.RiemannianBoundaryFrozenNormalizer
public import SteklovLean.WholePlaneWeakW22NormalizedIdentityEstimate

@[expose] public section

/-!
# Boundary patches with absorbably small flux oscillation

Continuity of the four flux coefficients and compactness of the physical boundary produce a finite
cover whose entire compact buffers satisfy the coefficient-freezing absorption threshold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Function Metric Module
open scoped Manifold Topology ContDiff

namespace SteklovLean.RiemannianBoundarySmallFluxCover

open ImmersionCoordinates BoundaryInteriorAtlas
open FullChartFiniteBoundaryCover RiemannianBoundaryFrozenNormalizer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- At a prescribed boundary chart, a small-flux patch can be chosen inside
any relative model neighborhood fixed in advance.  Thus coefficient
freezing does not enlarge a buffer selected for a separate local regularity
argument. -/
theorem exists_patch_at_small_flux_bounded_buffer_subset
    {p : M} (hp : p ∈ (I e).boundary M) (n : ℕ)
    (hpn : p ∈ (extChartAt (I e) (C.centres n)).source)
    {W : Set E}
    (hW : W ∈ 𝓝[range (I e)] (extChartAt (I e) (C.centres n) p)) :
    ∃ (P : Patch (I e) C) (err : ℝ), P.anchor.val = p ∧
      P.chartIndex = n ∧ P.buffer ⊆ W ∧
      (∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ err ∧
      (∀ y ∈ P.buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C P y k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err) ∧
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2 := by
  obtain ⟨P0, hP0, hP0i, _hP0W⟩ :=
    exists_patch_at_buffer_subset (I e) C hp n hpn hW
  let A0 := frozenBoundaryFluxMatrix e C P0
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
      {y | ‖boundaryFluxMatrixAt e C P0 y k l -
        frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err} ∈ 𝓝[target] z := by
    have hc := (boundaryFluxMatrixAt_apply_continuousOn e C P0 k l) z hz
    have ht := Metric.tendsto_nhds.mp hc err herr
    filter_upwards [ht] with y hy
    change ‖boundaryFluxMatrixAt e C P0 y k l -
      boundaryFluxMatrixAt e C P0 P0.modelPoint k l‖ ≤ err
    simpa only [Real.dist_eq, dist_eq_norm] using hy.le
  let V := {y | ∀ k l : Fin 2,
    ‖boundaryFluxMatrixAt e C P0 y k l -
      frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err}
  have hVtarget : V ∈ 𝓝[target] z := by
    change ∀ᶠ y in 𝓝[target] z, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P0 y k l -
        frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err
    exact Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun l ↦ hnear k l
  have htargetRange : target ∈ 𝓝[range (I e)] z :=
    extChartAt_target_mem_nhdsWithin_of_mem hz
  have hle : 𝓝[range (I e)] z ≤ 𝓝[target] z := by
    exact le_inf inf_le_left (le_principal_iff.mpr htargetRange)
  have hV : V ∈ 𝓝[range (I e)] z := hle hVtarget
  have hzEq : z = extChartAt (I e) (C.centres n) p := by
    simp only [z, Patch.modelPoint, hP0i, hP0]
  have hWz : W ∈ 𝓝[range (I e)] z := by
    rw [hzEq]
    exact hW
  have hWV : W ∩ V ∈ 𝓝[range (I e)]
      (extChartAt (I e) (C.centres n) p) := by
    rw [← hzEq]
    exact inter_mem hWz hV
  obtain ⟨P, hPa, hPi, hPWV, hPcut⟩ :=
    exists_patch_at_buffer_subset_bounded
      (I e) C hp n hpn (W := W ∩ V) hWV
  have hvar (y : E) : boundaryFluxMatrixAt e C P y =
      boundaryFluxMatrixAt e C P0 y := by
    simp only [boundaryFluxMatrixAt, hPi, hP0i]
  have hfreeze : frozenBoundaryFluxMatrix e C P = A0 := by
    apply Matrix.ext
    intro k l
    simp only [frozenBoundaryFluxMatrix, A0, Patch.modelPoint,
      hPi, hPa, hP0i, hP0]
  refine ⟨P, err, hPa, hPi, fun y hy ↦ (hPWV hy).1,
    hPcut, herr.le, ?_, ?_⟩
  · intro y hy k l
    rw [hvar, hfreeze]
    exact (hPWV hy).2 k l
  · rw [hfreeze]
    rw [show WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant A0 * err) = D * err by
        dsimp only [D]; ring]
    dsimp only [err]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (D + 1))).2
    nlinarith

/-- At each physical boundary point one can choose a genuine patch and a nonnegative coefficient
error which is small enough for absorption on the whole compact patch buffer. -/
theorem exists_patch_at_small_flux_bounded
    {p : M} (hp : p ∈ (I e).boundary M) :
    ∃ (P : Patch (I e) C) (err : ℝ), P.anchor.val = p ∧
      (∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ err ∧
      (∀ y ∈ P.buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C P y k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err) ∧
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2 := by
  obtain ⟨P0, hP0⟩ := exists_patch_at (I e) C hp
  let A0 := frozenBoundaryFluxMatrix e C P0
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
      {y | ‖boundaryFluxMatrixAt e C P0 y k l -
        frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err} ∈ 𝓝[target] z := by
    have hc := (boundaryFluxMatrixAt_apply_continuousOn e C P0 k l) z hz
    have ht := Metric.tendsto_nhds.mp hc err herr
    filter_upwards [ht] with y hy
    change ‖boundaryFluxMatrixAt e C P0 y k l -
      boundaryFluxMatrixAt e C P0 P0.modelPoint k l‖ ≤ err
    simpa only [Real.dist_eq, dist_eq_norm] using hy.le
  let W := {y | ∀ k l : Fin 2,
    ‖boundaryFluxMatrixAt e C P0 y k l -
      frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err}
  have hWtarget : W ∈ 𝓝[target] z := by
    change ∀ᶠ y in 𝓝[target] z, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P0 y k l -
        frozenBoundaryFluxMatrix e C P0 k l‖ ≤ err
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
  have hvar (y : E) : boundaryFluxMatrixAt e C P y =
      boundaryFluxMatrixAt e C P0 y := by
    simp only [boundaryFluxMatrixAt, hPi]
  have hfreeze : frozenBoundaryFluxMatrix e C P = A0 := by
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

/-- The finite small-flux cover with the actual cutoff range retained for the
convex localization used by the Rellich coefficient. -/
theorem exists_finite_small_flux_cover_bounded
    (hboundary : IsCompact ((I e).boundary M)) :
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C) (err : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l -
          frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      ∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2 := by
  classical
  choose P err hdata using fun p : (I e).boundary M ↦
    exists_patch_at_small_flux_bounded e C p.property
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

/-- A prescribed relative neighborhood at every boundary point can be
respected simultaneously with coefficient absorption. Compactness then
selects finitely many of those already-subordinate patches. The selected
patch retains its anchor, so any geometric data indexed by that boundary
point can be recovered after taking the subcover. -/
theorem exists_finite_small_flux_cover_bounded_subordinate
    (hboundary : IsCompact ((I e).boundary M))
    (chartIndex : (I e).boundary M → ℕ)
    (hsource : ∀ p : (I e).boundary M,
      p.val ∈ (extChartAt (I e) (C.centres (chartIndex p))).source)
    (W : (p : (I e).boundary M) → Set E)
    (hW : ∀ p : (I e).boundary M,
      W p ∈ 𝓝[range (I e)]
        (extChartAt (I e) (C.centres (chartIndex p)) p.val)) :
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C) (err : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i, (P i).chartIndex = chartIndex (P i).anchor ∧
        (P i).buffer ⊆ W (P i).anchor) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l -
          frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      ∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2 := by
  classical
  choose P err hdata using fun p : (I e).boundary M ↦
    exists_patch_at_small_flux_bounded_buffer_subset
      e C p.property (chartIndex p) (hsource p) (hW p)
  have hanchor (p : (I e).boundary M) : (P p).anchor = p :=
    Subtype.ext (hdata p).1
  have hcover : (I e).boundary M ⊆ ⋃ p : (I e).boundary M, (P p).region := by
    intro p hp
    apply mem_iUnion.mpr
    refine ⟨⟨p, hp⟩, ?_⟩
    simpa only [hanchor ⟨p, hp⟩] using (P ⟨p, hp⟩).anchor_mem_region
  obtain ⟨s, hs⟩ := hboundary.elim_finite_subcover
    (fun p : (I e).boundary M ↦ (P p).region) (fun p ↦ (P p).open_region) hcover
  let pick (i : Fin (Fintype.card s)) : (I e).boundary M :=
    ((Fintype.equivFin s).symm i).val
  refine ⟨Fintype.card s, fun i ↦ P (pick i), fun i ↦ err (pick i),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp (hs hp)
    refine ⟨Fintype.equivFin s ⟨q, hqs⟩, ?_⟩
    simpa only [pick, Equiv.symm_apply_apply] using hpq
  · intro i
    have ha := hanchor (pick i)
    constructor
    · simpa only [ha] using (hdata (pick i)).2.1
    · simpa only [ha] using (hdata (pick i)).2.2.1
  · intro i x
    exact (hdata (pick i)).2.2.2.1 x
  · intro i
    exact (hdata (pick i)).2.2.2.2.1
  · intro i
    exact (hdata (pick i)).2.2.2.2.2.1
  · intro i
    exact (hdata (pick i)).2.2.2.2.2.2

/-- Positive radii fixed at all boundary points admit a finite Rellich cover
whose model buffers lie in the corresponding centered coordinate balls.
The radii and charts occur before the finite cover and hence before every
later harmonic datum. -/
theorem exists_finite_small_flux_cover_bounded_inside_centered_radii
    (hboundary : IsCompact ((I e).boundary M))
    (chartIndex : (I e).boundary M → ℕ)
    (hsource : ∀ p : (I e).boundary M,
      p.val ∈ (extChartAt (I e) (C.centres (chartIndex p))).source)
    (radius : (I e).boundary M → ℝ)
    (hradius : ∀ p, 0 < radius p) :
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C) (err : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i, (P i).chartIndex = chartIndex (P i).anchor) ∧
      (∀ i y, y ∈ (P i).buffer →
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e (P i).modelPoint)
        T y ∈ Metric.ball (T (P i).modelPoint) (radius (P i).anchor)) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖boundaryFluxMatrixAt e C (P i) y k l -
          frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      ∀ i, WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C (P i)) * err i) ≤ 1 / 2 := by
  let center (p : (I e).boundary M) : E :=
    extChartAt (I e) (C.centres (chartIndex p)) p.val
  let T (p : (I e).boundary M) :=
    AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e (center p))
  let W (p : (I e).boundary M) : Set E :=
    T p ⁻¹' Metric.ball (T p (center p)) (radius p)
  have hW (p : (I e).boundary M) :
      W p ∈ 𝓝[range (I e)]
        (extChartAt (I e) (C.centres (chartIndex p)) p.val) := by
    have hball : Metric.ball (T p (center p)) (radius p) ∈
        𝓝 (T p (center p)) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hradius p))
    have hpre : W p ∈ 𝓝 (center p) := (T p).continuous.continuousAt hball
    exact mem_nhdsWithin_of_mem_nhds (by simpa only [center] using hpre)
  obtain ⟨r, P, err, hcover, hsub, hcut, herr, hclose, hsmall⟩ :=
    exists_finite_small_flux_cover_bounded_subordinate
      e C hboundary chartIndex hsource W hW
  refine ⟨r, P, err, hcover, fun i ↦ (hsub i).1, ?_, hcut, herr, hclose, hsmall⟩
  intro i y hy
  have hmem := (hsub i).2 hy
  have hcenter : center (P i).anchor = (P i).modelPoint := by
    simp only [center, Patch.modelPoint, (hsub i).1]
  change T (P i).anchor y ∈
    Metric.ball (T (P i).anchor (center (P i).anchor))
      (radius (P i).anchor) at hmem
  simpa only [T, hcenter] using hmem

end SteklovLean.RiemannianBoundarySmallFluxCover


/-- info: 'SteklovLean.RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded

/-- info: 'SteklovLean.RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded_buffer_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmallFluxCover.exists_patch_at_small_flux_bounded_buffer_subset

/-- info: 'SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded

/-- info: 'SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_subordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_subordinate

/-- info: 'SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_inside_centered_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_inside_centered_radii
