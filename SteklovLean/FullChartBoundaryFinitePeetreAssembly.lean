module

public import SteklovLean.FullChartBoundaryDominantFiniteAssembly

@[expose] public section

/-!
# Finite assembly of the localized boundary Peetre estimates

The already absorbed estimate on each boundary patch is summed over the
fixed finite boundary partition.  The resulting right side contains only
explicit geometric coefficients, compact physical `W^{1,2}` restrictions,
and the single global completed Laplacian.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryFinitePeetreAssembly

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryLocalizedLowerControl
open FullChartCompactBoundaryCompatibility FullChartGlobalL2Traces
open InvariantWeakW22CompactW12Restriction FullChartAffineWeakJet
open FullChartCompactW12Readings FullChartBoundaryParameter
open FullChartGlobalZeroTraceLocal
open AffineHaarWeakTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev A := C.fullAtlas (I e)

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]

abbrev QSpace :=
  CompatibleQuadraticHilbert.Space (I e) μ (b e) F rho δ hE (A e C)

/-- The literal finite sum of the already proved local boundary Peetre right
sides.  No carrier-dependent or unassembled analytic premise is hidden in
this expression. -/
def finiteBoundaryPeetreRhs {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE)) : ℝ :=
  ∑ i,
    let R := quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
      (chartRegion (I e) C (P i).chartIndex (P i).compact_buffer
        (P i).buffer_subset_target)
    localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i * ‖R x‖ +
      FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
        (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
          compactBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i x


/-- The compact physical `W^{1,2}` region attached to one boundary patch. -/
def boundaryChartCompactRegion {r : ℕ} (P : Fin r → Patch (I e) C) (i : Fin r) :
    CompactRegion (M := M) :=
  chartRegion (I e) C (P i).chartIndex (P i).compact_buffer
    (P i).buffer_subset_target

/-- The one compact physical remainder region containing every boundary
chart region in the finite partition. -/
def finiteBoundaryCompactRegion {r : ℕ} (P : Fin r → Patch (I e) C) :
    CompactRegion (M := M) :=
  CompactRegion.finiteUnion (fun i ↦ boundaryChartCompactRegion e C P i)

/-- The finite coefficient multiplying the single global completed
Laplacian after expanding every local boundary Peetre right side. -/
def finiteBoundaryLaplacianFactor {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) : ℝ :=
  ∑ i,
    FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
        (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
      (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
        ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLaplacianPost
          e μ C F rho δ hrho hpos P Q i‖

/-- The finite coefficient multiplying the single compact physical
`W^{1,2}` restriction after expanding every local boundary Peetre RHS. -/
def finiteBoundaryLowerFactor {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) : ℝ :=
  ∑ i, (
    localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i +
      FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
          (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
        (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
          (‖standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i‖ +
            ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLowerPost
              e μ C F rho δ hE hrho hpos P Q i‖))

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)] in
/-- The finite sum of all localized one-sided boundary jets is bounded by
the literal finite Peetre right side, with the same single zero-trace input
and the actual per-patch absorption hypotheses. -/
theorem sum_localizedOneSidedW22Size_le_finiteBoundaryPeetreRhs {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (hboundary : IsCompact ((I e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
        e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : Domain e μ C F rho δ hE →L[ℝ]
        FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
      (hread : Reads e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
      (rho := rho) (δ := δ) (hE := hE))
      (hx : V (CompatibleQuadraticHilbert.equiv
        (I e) μ (b e) F rho δ hE (A e C) x) = 0)
      (ε : Fin r → ℝ) (hε : ∀ i, 0 ≤ ε i)
      (hclose : ∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖FullChartBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C F (P i) y k l -
          FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε i)
      (hsmall : ∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i)) *
              ε i) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv
        (I e) μ (b e) F rho δ hE (A e C) x
      (∑ i, localizedOneSidedW22Size e μ C F rho δ hE hrho hpos P Q xc i) ≤
        finiteBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q x := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  unfold finiteBoundaryPeetreRhs
  exact Finset.sum_le_sum fun i hi ↦
    localizedOneSidedW22Size_le_compact_induced
      e μ C F rho δ hE hrho hpos P Q i hboundary hscale J hwindow
        V N hread x hx (ε i) (hε i) (hclose i) (hsmall i)


/-- The literal finite Peetre right side collapses to one global completed
Laplacian norm and one compact physical `W^{1,2}` restriction on the finite
union of all boundary chart regions. -/
theorem finiteBoundaryPeetreRhs_le_global {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) :
    0 ≤ finiteBoundaryLaplacianFactor e μ C F rho δ hrho hpos P Q ∧
    0 ≤ finiteBoundaryLowerFactor e μ C F rho δ hE hrho hpos P Q ∧
    ∀ x : QSpace (e := e) (μ := μ) (C := C) (F := F)
        (rho := rho) (δ := δ) (hE := hE),
      finiteBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q x ≤
        finiteBoundaryLaplacianFactor e μ C F rho δ hrho hpos P Q *
          ‖CompatibleWeakLaplacian.completedLaplacianToW02
            (I e) μ (b e) F rho δ hE (A e C)
              (CompatibleQuadraticHilbert.equiv
                (I e) μ (b e) F rho δ hE (A e C) x)‖ +
        finiteBoundaryLowerFactor e μ C F rho δ hE hrho hpos P Q *
          ‖quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
            (finiteBoundaryCompactRegion e C P) x‖ := by
  have hc : 0 ≤ 2 *
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant :=
    mul_nonneg (by norm_num)
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant_nonneg
  have hH (i : Fin r) : 0 ≤
      FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
        (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) := by
    unfold FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
    exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun l hl ↦ by
      unfold FullChartBoundaryNormalizedOddExtension.inverseNormalizedHessianFactor
      apply mul_nonneg
      · unfold WholePlaneWeakW22LinearTransport.secondTransportNormFactor
        exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Finset.sum_nonneg fun a ha ↦
            Finset.sum_nonneg fun j hj ↦ abs_nonneg _)
      · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hLapFactor : 0 ≤ finiteBoundaryLaplacianFactor
      e μ C F rho δ hrho hpos P Q := by
    unfold finiteBoundaryLaplacianFactor
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (mul_nonneg (hH i) hc) (norm_nonneg _)
  have hLowerFactor : 0 ≤ finiteBoundaryLowerFactor
      e μ C F rho δ hE hrho hpos P Q := by
    unfold finiteBoundaryLowerFactor localizedLowerOperatorFactor
    exact Finset.sum_nonneg fun i hi ↦
      add_nonneg
        (add_nonneg (norm_nonneg _)
          (Finset.sum_nonneg fun k hk ↦ norm_nonneg _))
        (mul_nonneg (mul_nonneg (hH i) hc)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨hLapFactor, hLowerFactor, fun x ↦ ?_⟩
  let lap := ‖CompatibleWeakLaplacian.completedLaplacianToW02
    (I e) μ (b e) F rho δ hE (A e C)
      (CompatibleQuadraticHilbert.equiv
        (I e) μ (b e) F rho δ hE (A e C) x)‖
  let rest := ‖quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
    (finiteBoundaryCompactRegion e C P) x‖
  have hlocal (i : Fin r) :
      let R := quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
        (boundaryChartCompactRegion e C P i)
      localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i * ‖R x‖ +
        FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
          (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
            compactBoundaryPeetreRhs e μ C F rho δ hE hrho hpos P Q i x ≤
        (FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
            (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
          (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
          ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLaplacianPost
            e μ C F rho δ hrho hpos P Q i‖) * lap +
        (localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i +
          FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
            (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
          (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
          (‖standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i‖ +
            ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLowerPost
              e μ C F rho δ hE hrho hpos P Q i‖)) * rest := by
    dsimp only
    let Ri := ‖quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
      (boundaryChartCompactRegion e C P i) x‖
    have hmono : Ri ≤ rest := by
      dsimp only [Ri, rest]
      apply norm_quadraticCompactW12Restriction_mono
        (I e) μ (b e) F rho δ hE (A e C) hrho hpos
      exact CompactRegion.subset_finiteUnion
        (fun j ↦ boundaryChartCompactRegion e C P j) i
    have hRi : 0 ≤ Ri := norm_nonneg _
    have hrest : 0 ≤ rest := norm_nonneg _
    have hlap : 0 ≤ lap := norm_nonneg _
    have hL : 0 ≤ localizedLowerOperatorFactor
        e μ C rho δ hE hrho hpos P Q i := by
      unfold localizedLowerOperatorFactor
      positivity
    have hv : 0 ≤ ‖standardLocalizedValueOperator
        e μ C F rho δ hE hrho hpos P Q i‖ := norm_nonneg _
    have hp : 0 ≤ ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLaplacianPost
        e μ C F rho δ hrho hpos P Q i‖ := norm_nonneg _
    have hq : 0 ≤ ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLowerPost
        e μ C F rho δ hE hrho hpos P Q i‖ := norm_nonneg _
    unfold compactBoundaryPeetreRhs
    change _ * Ri + _ *
      ((2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
        (_ * Ri + (_ * lap + _ * Ri))) ≤ _
    nlinarith [mul_nonneg hL (sub_nonneg.mpr hmono),
      mul_nonneg (mul_nonneg (hH i) hc)
        (mul_nonneg (add_nonneg hv hq) (sub_nonneg.mpr hmono))]
  unfold finiteBoundaryPeetreRhs
  calc
    _ ≤ ∑ i, (
        (FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
            (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
          (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
          ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLaplacianPost
            e μ C F rho δ hrho hpos P Q i‖) * lap +
        (localizedLowerOperatorFactor e μ C rho δ hE hrho hpos P Q i +
          FullChartBoundaryLocalizedPeetre.inverseNormalizedHessianSumFactor
            (FullChartBoundaryFrozenNormalizer.boundaryNormalizerEquiv e C F (P i)) *
          (2 * WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant) *
          (‖standardLocalizedValueOperator e μ C F rho δ hE hrho hpos P Q i‖ +
            ‖FullChartBoundaryPrincipalRhsOperator.normalizedBoundaryLowerPost
              e μ C F rho δ hE hrho hpos P Q i‖)) * rest) :=
      Finset.sum_le_sum fun i hi ↦ hlocal i
    _ = _ := by
      dsimp only [lap, rest]
      unfold finiteBoundaryLaplacianFactor finiteBoundaryLowerFactor
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]


omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)] in
/-- The finite boundary Peetre estimate in its final analytic shape: all
localized boundary jets are controlled by one global completed Laplacian and
one compact physical `W^{1,2}` restriction. -/
theorem sum_localizedOneSidedW22Size_le_global {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (hboundary : IsCompact ((I e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ {scale : ℝ} (hscale : 0 < scale)
      (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
        e μ C F rho δ hE hrho hpos (P j) scale hscale)
      (hwindow : ∀ j, coreParameters e C (P j) ⊆
        Ioo (-scale * Real.pi) (scale * Real.pi))
      (V N : Domain e μ C F rho δ hE →L[ℝ]
        FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
      (hread : Reads e μ C F rho δ hE hrho hpos hboundary V N)
      (x : QSpace (e := e) (μ := μ) (C := C) (F := F)
        (rho := rho) (δ := δ) (hE := hE))
      (hx : V (CompatibleQuadraticHilbert.equiv
        (I e) μ (b e) F rho δ hE (A e C) x) = 0)
      (ε : Fin r → ℝ) (hε : ∀ i, 0 ≤ ε i)
      (hclose : ∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
        ‖FullChartBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C F (P i) y k l -
          FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε i)
      (hsmall : ∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i)) *
              ε i) ≤ 1 / 2),
      let xc := CompatibleQuadraticHilbert.equiv
        (I e) μ (b e) F rho δ hE (A e C) x
      (∑ i, localizedOneSidedW22Size e μ C F rho δ hE hrho hpos P Q xc i) ≤
        finiteBoundaryLaplacianFactor e μ C F rho δ hrho hpos P Q *
          ‖CompatibleWeakLaplacian.completedLaplacianToW02
            (I e) μ (b e) F rho δ hE (A e C) xc‖ +
        finiteBoundaryLowerFactor e μ C F rho δ hE hrho hpos P Q *
          ‖quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
            (finiteBoundaryCompactRegion e C P) x‖ := by
  intro metric instMetric instContinuous scale hscale J hwindow V N hread
    x hx ε hε hclose hsmall
  have hs := sum_localizedOneSidedW22Size_le_finiteBoundaryPeetreRhs
    e μ C F rho δ hE hrho hpos P Q hboundary hscale J hwindow
      V N hread x hx ε hε hclose hsmall
  have hg := finiteBoundaryPeetreRhs_le_global
    e μ C F rho δ hE hrho hpos P Q
  exact hs.trans (hg.2.2 x)


omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)] in
/-- The complete physical weighted `W^{2,2}` terms on a finite family of
compact dominant-collar pieces satisfy the final boundary Peetre estimate:
one global completed Laplacian plus one compact physical `W^{1,2}` remainder. -/
theorem exists_sum_physicalW22_le_global {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (D : Fin r → Set M) (hD : ∀ i, IsCompact (D i))
    (hDc : ∀ i, D i ⊆ FullChartBoundaryDominantCollar.physicalDominantCollar
      e C P Q i)
    (hboundary : IsCompact ((I e).boundary M)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {scale : ℝ} (hscale : 0 < scale)
        (J : (j : Fin r) → FullChartBoundaryJetSystem.Jet
          e μ C F rho δ hE hrho hpos (P j) scale hscale)
        (hwindow : ∀ j, coreParameters e C (P j) ⊆
          Ioo (-scale * Real.pi) (scale * Real.pi))
        (V N : Domain e μ C F rho δ hE →L[ℝ]
          FullChartGlobalBoundaryMeasure.BoundaryL2 e C F hboundary)
        (hread : Reads e μ C F rho δ hE hrho hpos hboundary V N)
        (u : CompatibleWeakW22 (I e) (b e) F (A e C) μ rho δ hE)
        (hu : V (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (b e) F (A e C) μ rho δ hE)) = 0)
        (ε : Fin r → ℝ) (hε : ∀ i, 0 ≤ ε i)
        (hclose : ∀ i, ∀ y ∈ (P i).buffer, ∀ k l : Fin 2,
          ‖FullChartBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C F (P i) y k l -
            FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i) k l‖ ≤ ε i)
        (hsmall : ∀ i,
          WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (FullChartBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C F (P i)) *
                ε i) ≤ 1 / 2),
        (∑ i, FullChartBoundaryDominantFiniteAssembly.physicalW22Term
          e μ C F rho δ hE (D := D i) u) ≤
          K *
            (finiteBoundaryLaplacianFactor e μ C F rho δ hrho hpos P Q *
              ‖CompatibleWeakLaplacian.completedLaplacianToW02
                (I e) μ (b e) F rho δ hE (A e C)
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 (I e) (b e) F (A e C) μ rho δ hE))‖ +
             finiteBoundaryLowerFactor e μ C F rho δ hE hrho hpos P Q *
              ‖quadraticCompactW12Restriction (I e) μ (b e) F rho δ hE (A e C)
                (finiteBoundaryCompactRegion e C P)
                (CompatibleQuadraticHilbert.ofRaw
                  (I e) μ (b e) F rho δ hE (A e C) u)‖) := by
  intro metric instMetric instContinuous
  obtain ⟨K, hK, hp⟩ :=
    FullChartBoundaryDominantFiniteAssembly.exists_sum_physicalW22_le_localized
      e μ C F rho δ hE hrho hpos P Q D hD hDc
  refine ⟨K, hK, ?_⟩
  intro scale hscale J hwindow V N hread u hu ε hε hclose hsmall
  let x := CompatibleQuadraticHilbert.ofRaw
    (I e) μ (b e) F rho δ hE (A e C) u
  have hx : CompatibleQuadraticHilbert.equiv
      (I e) μ (b e) F rho δ hE (A e C) x =
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (b e) F (A e C) μ rho δ hE)) := by
    exact CompatibleQuadraticHilbert.equiv_ofRaw
      (I e) μ (b e) F rho δ hE (A e C) u
  have hg := sum_localizedOneSidedW22Size_le_global
    e μ C F rho δ hE hrho hpos P Q hboundary hscale J hwindow
      V N hread x (by simpa only [hx] using hu) ε hε hclose hsmall
  have hp' := hp u
  rw [← hx] at hp'
  apply hp'.trans
  apply mul_le_mul_of_nonneg_left _ hK
  simpa only [x, hx] using hg

end SteklovLean.FullChartBoundaryFinitePeetreAssembly

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryPeetreRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryPeetreRhs

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.sum_localizedOneSidedW22Size_le_finiteBoundaryPeetreRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.sum_localizedOneSidedW22Size_le_finiteBoundaryPeetreRhs

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.boundaryChartCompactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.boundaryChartCompactRegion

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryCompactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryCompactRegion

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryLaplacianFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryLaplacianFactor

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryLowerFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryLowerFactor

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryPeetreRhs_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.finiteBoundaryPeetreRhs_le_global

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.sum_localizedOneSidedW22Size_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.sum_localizedOneSidedW22Size_le_global

/-- info: 'SteklovLean.FullChartBoundaryFinitePeetreAssembly.exists_sum_physicalW22_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryFinitePeetreAssembly.exists_sum_physicalW22_le_global

end AxiomCheck
