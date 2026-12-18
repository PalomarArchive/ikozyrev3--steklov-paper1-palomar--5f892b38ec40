module

public import SteklovLean.RiemannianPoissonHarmonicRellichFlux
public import SteklovLean.RiemannianPoissonHarmonicRellichRemainder
public import SteklovLean.RiemannianPoissonHarmonicRellichH1

@[expose] public section

/-!
# The finite harmonic Rellich remainder as one global energy bound

This file combines the physical boundary-measure comparison, the reverse
Rellich inequality, and the compact interior estimates.  The resulting
constant is selected from the fixed finite family before the harmonic datum.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open RiemannianGlobalBoundaryMeasure
open RiemannianPoissonHarmonicRellichPatch
open RiemannianPoissonHarmonicRellichEstimate
open RiemannianPoissonHarmonicRellichRemainder
open RiemannianPoissonHarmonicRellichFlux
open RiemannianPhysicalSobolevSpace FullChartBoundaryPartition
open RiemannianBoundaryFrozenNormalizer
open RiemannianNormalizedRobinConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

/-- The density/normalization weight attached to fixed Rellich geometry. -/
def fixedRellichWeight
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    (P : Patch (I e) C) (err kappa : ℝ) : ℝ :=
  (kappa * datumFactor e C P)⁻¹ *
    (2 * (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C P) * err + 1) ^ 2)

/-- The coefficient of one tangential packet energy after fixed Rellich
normalization. -/
def fixedTangentialCoefficient
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    (P : Patch (I e) C) (err kappa : ℝ) : ℝ :=
  fixedRellichWeight e P err kappa * (4 * datumFactor e C P)

/-- The coefficient of the harmonic energy remainder after inserting fixed
bulk and compact-reading bounds. -/
def fixedEnergyCoefficient
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    (P : Patch (I e) C) (err kappa Cnormal Bb sourceConstant Bc : ℝ) : ℝ :=
  fixedRellichWeight e P err kappa *
    (2 * Cnormal * Bb +
      2 * RiemannianRellichSourceNorm.factor e C P *
        (sourceConstant * Bc))

/-- Exact retained geometry transports both explicit Rellich coefficients
without any analytic argument.  This is the small rewrite used after the
finite-family index cast. -/
theorem fixed_coefficients_eq_of_geometry
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G p)
    (P : Patch (I e) C)
    (err kappa CnormalActual Cnormal Bb sourceConstant Bc : ℝ)
    (hP : L.base.P = P) (herr : L.base.err = err)
    (hnormal : CnormalActual = Cnormal)
    (hsource : L.localization.C = sourceConstant) :
    fixedTangentialCoefficient e L.base.P L.base.err kappa =
        fixedTangentialCoefficient e P err kappa ∧
      fixedEnergyCoefficient e L.base.P L.base.err kappa CnormalActual Bb
          L.localization.C Bc =
        fixedEnergyCoefficient e P err kappa Cnormal Bb sourceConstant Bc := by
  subst P
  subst err
  subst Cnormal
  subst sourceConstant
  exact ⟨rfl, rfl⟩

/-- One geometric constant controls the global physical conormal square by
the unnormalized tangential packet energies and the harmonic Robin energy.
All local density, normalization, cutoff, and compact-reading constants have
been absorbed into this single finite constant. -/
theorem exists_conormal_sq_le_tangential_add_energy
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {n : Lp ℝ 2 ds}
      (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
        e metric C hb hE S f G n)
      (w : RobinEnergyCompletion.Space (I e) dA ds),
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      ∃ B : ℝ, 0 ≤ B ∧
        ‖n‖ ^ 2 ≤ B *
          ((∑ i, ∫ t,
              (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
            ‖w‖ ^ 2) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G n F w hglobal
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨κ, hκ, hflux⟩ :=
    RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.exists_integral_sq_le_sum_remainder
      e metric C hb F
  choose Bb hBb hbulk using fun i ↦
    LocalizedData.exists_normalizedBulkMass_le
      e metric C hb (F.data.localized i) w n hglobal
  choose Bc hBc hcompact using fun i ↦
    LocalizedData.exists_physicalCompactMass_le
      e metric C hb (F.data.localized i) w n hglobal
  let D : Fin F.data.r → ℝ := fun i ↦
    ConjugateMetricMatrix.boundaryNormalizationErrorConstant
      (frozenBoundaryFluxMatrix e C (F.data.localized i).base.P) *
        (F.data.localized i).base.err + 1
  let W : Fin F.data.r → ℝ := fun i ↦
    (κ i * datumFactor e C (F.data.localized i).base.P)⁻¹ *
      (2 * D i ^ 2)
  let At : Fin F.data.r → ℝ := fun i ↦
    W i * (4 * datumFactor e C (F.data.localized i).base.P)
  let Aw : Fin F.data.r → ℝ := fun i ↦
    W i * (2 * F.data.C₁ i * Bb i +
      2 * RiemannianRellichSourceNorm.factor e C
          (F.data.localized i).base.P *
        ((F.data.localized i).localization.C * Bc i))
  have hW (i : Fin F.data.r) : 0 ≤ W i := by
    dsimp only [W]
    exact mul_nonneg
      (inv_nonneg.mpr (mul_nonneg (hκ i).le
        (datumFactor_pos e C (F.data.localized i).base.P).le))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hAt (i : Fin F.data.r) : 0 ≤ At i := by
    dsimp only [At]
    exact mul_nonneg (hW i)
      (mul_nonneg (by norm_num)
        (datumFactor_pos e C (F.data.localized i).base.P).le)
  have hAw (i : Fin F.data.r) : 0 ≤ Aw i := by
    dsimp only [Aw]
    exact mul_nonneg (hW i) (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (F.data.C₁_nonneg i)) (hBb i))
      (mul_nonneg
        (mul_nonneg (by norm_num)
          (RiemannianRellichSourceNorm.factor_pos e C
            (F.data.localized i).base.P).le)
        (mul_nonneg (F.data.localized i).localization.constant_nonneg (hBc i))))
  have hterm (i : Fin F.data.r) :
      let L := F.data.localized i
      let Di := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
      (κ i * datumFactor e C L.base.P)⁻¹ * (2 * Di ^ 2 *
        (4 * tangentialMass e L +
          2 * F.data.C₁ i * normalizedBulkMass e L +
          2 * RiemannianRellichSourceNorm.factor e C L.base.P *
            (L.localization.C * physicalCompactMass e L))) ≤
        At i * (∫ t, L.localization.packet.firstTrace 1 t ^ 2) +
          Aw i * ‖w‖ ^ 2 := by
    dsimp only
    rw [LocalizedData.tangentialMass_eq e]
    have hbulk' :
        2 * F.data.C₁ i * normalizedBulkMass e (F.data.localized i) ≤
          2 * F.data.C₁ i * (Bb i * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hbulk i)
        (mul_nonneg (by norm_num) (F.data.C₁_nonneg i))
    have hcompactInner :
        (F.data.localized i).localization.C *
            physicalCompactMass e (F.data.localized i) ≤
          (F.data.localized i).localization.C * (Bc i * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcompact i)
        (F.data.localized i).localization.constant_nonneg
    have hcompact' :
        2 * RiemannianRellichSourceNorm.factor e C
              (F.data.localized i).base.P *
            ((F.data.localized i).localization.C *
              physicalCompactMass e (F.data.localized i)) ≤
          2 * RiemannianRellichSourceNorm.factor e C
              (F.data.localized i).base.P *
            ((F.data.localized i).localization.C * (Bc i * ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcompactInner
        (mul_nonneg (by norm_num)
          (RiemannianRellichSourceNorm.factor_pos e C
            (F.data.localized i).base.P).le)
    have hinside :
        4 * (datumFactor e C (F.data.localized i).base.P *
              ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
            2 * F.data.C₁ i * normalizedBulkMass e (F.data.localized i) +
            2 * RiemannianRellichSourceNorm.factor e C
                (F.data.localized i).base.P *
              ((F.data.localized i).localization.C *
                physicalCompactMass e (F.data.localized i)) ≤
          4 * (datumFactor e C (F.data.localized i).base.P *
              ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
            2 * F.data.C₁ i * (Bb i * ‖w‖ ^ 2) +
            2 * RiemannianRellichSourceNorm.factor e C
                (F.data.localized i).base.P *
              ((F.data.localized i).localization.C * (Bc i * ‖w‖ ^ 2)) := by
      linarith
    calc
      _ = W i *
          (4 * (datumFactor e C (F.data.localized i).base.P *
              ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
            2 * F.data.C₁ i * normalizedBulkMass e (F.data.localized i) +
            2 * RiemannianRellichSourceNorm.factor e C
                (F.data.localized i).base.P *
              ((F.data.localized i).localization.C *
                physicalCompactMass e (F.data.localized i))) := by
        dsimp only [W, D]
        ring
      _ ≤ W i *
          (4 * (datumFactor e C (F.data.localized i).base.P *
              ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
            2 * F.data.C₁ i * (Bb i * ‖w‖ ^ 2) +
            2 * RiemannianRellichSourceNorm.factor e C
                (F.data.localized i).base.P *
              ((F.data.localized i).localization.C * (Bc i * ‖w‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hinside (hW i)
      _ = At i * (∫ t,
            (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          Aw i * ‖w‖ ^ 2 := by
        dsimp only [At, Aw]
        ring
  have hnint :
      (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) = ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.inner_apply, pow_two]
  let Bt := ∑ i, At i
  let Bw := ∑ i, Aw i
  have hBt : 0 ≤ Bt := Finset.sum_nonneg fun i _ ↦ hAt i
  have hBw : 0 ≤ Bw := Finset.sum_nonneg fun i _ ↦ hAw i
  refine ⟨Bt + Bw, add_nonneg hBt hBw, ?_⟩
  rw [← hnint]
  have ht_nonneg (i : Fin F.data.r) :
      0 ≤ ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have ht :
      (∑ i, At i *
        (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) ≤
          Bt * (∑ i, ∫ t,
            (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
    calc
      (∑ i, At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) ≤
          ∑ i, Bt *
            (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
        apply Finset.sum_le_sum
        intro i _hi
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hAt j) (Finset.mem_univ i))
          (ht_nonneg i)
      _ = Bt * (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
        rw [Finset.mul_sum]
  have hsumSplit :
      (∑ i, (At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
        Aw i * ‖w‖ ^ 2)) =
      (∑ i, At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) +
        Bw * ‖w‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have htraceSum : 0 ≤
      ∑ i, ∫ t,
        (F.data.localized i).localization.packet.firstTrace 1 t ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ ht_nonneg i
  calc
    (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) ≤
        ∑ i,
          let L := F.data.localized i
          let Di := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
          (κ i * datumFactor e C L.base.P)⁻¹ * (2 * Di ^ 2 *
            (4 * tangentialMass e L +
              2 * F.data.C₁ i * normalizedBulkMass e L +
              2 * RiemannianRellichSourceNorm.factor e C L.base.P *
                (L.localization.C * physicalCompactMass e L))) := hflux
    _ ≤ ∑ i, (At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
        Aw i * ‖w‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact hterm i
    _ = (∑ i, At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) +
        Bw * ‖w‖ ^ 2 := hsumSplit
    _ ≤ Bt * (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
        Bw * ‖w‖ ^ 2 := add_le_add ht le_rfl
    _ ≤ (Bt + Bw) *
        ((∑ i, ∫ t,
            (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg ‖w‖]

/-- One prescribed density weight and prescribed bulk/compact bounds give
the two explicit coefficients of a local Rellich remainder. -/
theorem weighted_remainder_le_of_bulk_compact_bounds
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G p)
    {X : Type*} [NormedAddCommGroup X] (w : X)
    (kappa Cnormal Bb Bc : ℝ)
    (hkappa : 0 < kappa) (hCnormal : 0 ≤ Cnormal)
    (hbulk : normalizedBulkMass e L ≤ Bb * ‖w‖ ^ 2)
    (hcompact : physicalCompactMass e L ≤ Bc * ‖w‖ ^ 2) :
    let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
    let W := (kappa * datumFactor e C L.base.P)⁻¹ * (2 * D ^ 2)
    W * (4 * tangentialMass e L +
        2 * Cnormal * normalizedBulkMass e L +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * physicalCompactMass e L)) ≤
      (W * (4 * datumFactor e C L.base.P)) *
          (∫ t, L.localization.packet.firstTrace 1 t ^ 2) +
        (W * (2 * Cnormal * Bb +
          2 * RiemannianRellichSourceNorm.factor e C L.base.P *
            (L.localization.C * Bc))) * ‖w‖ ^ 2 := by
  dsimp only
  have hinside :
      4 * (datumFactor e C L.base.P *
          (∫ t, L.localization.packet.firstTrace 1 t ^ 2)) +
        2 * Cnormal * normalizedBulkMass e L +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * physicalCompactMass e L) ≤
      4 * (datumFactor e C L.base.P *
          (∫ t, L.localization.packet.firstTrace 1 t ^ 2)) +
        2 * Cnormal * (Bb * ‖w‖ ^ 2) +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * (Bc * ‖w‖ ^ 2)) := by
    have hbulk' := mul_le_mul_of_nonneg_left hbulk
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCnormal)
    have hcompact' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcompact L.localization.constant_nonneg)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (RiemannianRellichSourceNorm.factor_pos e C L.base.P).le)
    linarith
  have hW : 0 ≤
      (kappa * datumFactor e C L.base.P)⁻¹ *
        (2 * (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg hkappa.le
      (datumFactor_pos e C L.base.P).le))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _))
  rw [LocalizedData.tangentialMass_eq e]
  calc
    _ ≤ (kappa * datumFactor e C L.base.P)⁻¹ *
        (2 * (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1) ^ 2) *
        (4 * (datumFactor e C L.base.P *
          (∫ t, L.localization.packet.firstTrace 1 t ^ 2)) +
        2 * Cnormal * (Bb * ‖w‖ ^ 2) +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * (Bc * ‖w‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hinside hW
    _ = _ := by ring

/-- Finite summation is independent of how the local Rellich coefficients
were selected.  This form lets a datum-independent geometric construction
supply the two coefficient arrays and the local bound. -/
theorem conormal_sq_le_tangential_add_energy_of_sum_local_bounds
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {n : Lp ℝ 2 ds}
      (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
        e metric C hb hE S f G n)
      (w : RobinEnergyCompletion.Space (I e) dA ds)
      (At Aw : Fin F.data.r → ℝ),
      (∀ i, 0 ≤ At i) → (∀ i, 0 ≤ Aw i) →
      (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) ≤
        ∑ i, (At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          Aw i * ‖w‖ ^ 2) →
      ‖n‖ ^ 2 ≤ ((∑ i, At i) + ∑ i, Aw i) *
        ((∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          ‖w‖ ^ 2) := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G n F w At Aw hAt hAw hlocal
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  have hnint :
      (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) = ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.inner_apply, pow_two]
  have ht_nonneg (i : Fin F.data.r) :
      0 ≤ ∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have ht :
      (∑ i, At i *
        (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) ≤
        (∑ i, At i) * (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
    calc
      _ ≤ ∑ i, (∑ j, At j) *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
        apply Finset.sum_le_sum
        intro i _hi
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hAt j) (Finset.mem_univ i))
          (ht_nonneg i)
      _ = (∑ i, At i) * (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) := by
        rw [Finset.mul_sum]
  have hsplit :
      (∑ i, (At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
        Aw i * ‖w‖ ^ 2)) =
      (∑ i, At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)) +
        (∑ i, Aw i) * ‖w‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hAtSum : 0 ≤ ∑ i, At i := Finset.sum_nonneg fun i _ ↦ hAt i
  have hAwSum : 0 ≤ ∑ i, Aw i := Finset.sum_nonneg fun i _ ↦ hAw i
  have htraceSum : 0 ≤
      ∑ i, ∫ t,
        (F.data.localized i).localization.packet.firstTrace 1 t ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ ht_nonneg i
  rw [← hnint]
  calc
    _ ≤ ∑ i, (At i *
        (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
      Aw i * ‖w‖ ^ 2) := hlocal
    _ = _ := hsplit
    _ ≤ (∑ i, At i) * (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
        (∑ i, Aw i) * ‖w‖ ^ 2 := add_le_add ht le_rfl
    _ ≤ ((∑ i, At i) + ∑ i, Aw i) *
        ((∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg ‖w‖]

/-- The last Young-absorption step is purely algebraic.  Once one fixed
constant controls the conormal square by tangential energy plus harmonic
energy and another fixed constant controls that tangential energy, the
displayed constant controls the conormal norm. -/
theorem conormal_bound_of_sq_tangential_energy
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      (w : RobinEnergyCompletion.Space (I e) dA ds)
      (n : Lp ℝ 2 ds) (phi : BoundaryL2 e C metric hb)
      {X : Type*} [NormedAddCommGroup X] (u : X)
      (tangential B K : ℝ),
      0 ≤ B → 0 ≤ K →
      RobinEnergyCompletion.boundary (I e) dA ds w = phi →
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      ‖phi‖ ≤ ‖u‖ →
      ‖n‖ ^ 2 ≤ B * (tangential + ‖w‖ ^ 2) →
      tangential ≤ K * ‖u‖ ^ 2 →
      ‖n‖ ≤ Real.sqrt (2 * B * (K + 1) + B ^ 2) * ‖u‖ := by
  intro instMetric instContinuous dA instFinite ds instDsFinite
    f G w n phi X instX u tangential B K hB hK hboundary hglobal hphi
    hrellich htangent
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  have hw := hglobal.norm_sq_le_conormal_boundary e dA ds
  have hw' : ‖w‖ ^ 2 ≤ ‖n‖ * ‖phi‖ + ‖phi‖ ^ 2 := by
    simpa only [hboundary] using hw
  have hphiSq : ‖phi‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg phi) (norm_nonneg u)).2 hphi
  have hmix : ‖n‖ * ‖phi‖ ≤ ‖n‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hphi (norm_nonneg n)
  have hwBound : ‖w‖ ^ 2 ≤ ‖n‖ * ‖u‖ + ‖u‖ ^ 2 :=
    hw'.trans (add_le_add hmix hphiSq)
  let C₀ := 2 * B * (K + 1) + B ^ 2
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    positivity
  have hnSquare : ‖n‖ ^ 2 ≤ C₀ * ‖u‖ ^ 2 := by
    have hfirst : ‖n‖ ^ 2 ≤
        B * (K * ‖u‖ ^ 2 + ‖w‖ ^ 2) :=
      hrellich.trans (mul_le_mul_of_nonneg_left
        (add_le_add htangent le_rfl) hB)
    have hsecond : ‖n‖ ^ 2 ≤
        B * (K * ‖u‖ ^ 2 + (‖n‖ * ‖u‖ + ‖u‖ ^ 2)) :=
      hfirst.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hwBound) hB)
    nlinarith [sq_nonneg (‖n‖ - B * ‖u‖)]
  have hsqrt : (Real.sqrt C₀) ^ 2 = C₀ := Real.sq_sqrt hC₀
  have hright : 0 ≤ Real.sqrt C₀ * ‖u‖ := mul_nonneg
    (Real.sqrt_nonneg _) (norm_nonneg _)
  change ‖n‖ ≤ Real.sqrt C₀ * ‖u‖
  nlinarith [norm_nonneg n]

/-- The full finite-family algebra in a form that accepts already assembled
local coefficients.  Geometry only has to provide their positivity, the
summed local flux bound, and the summed tangential bound. -/
theorem conormal_bound_of_sum_local_bounds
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {n : Lp ℝ 2 ds}
      (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
        e metric C hb hE S f G n)
      (w : RobinEnergyCompletion.Space (I e) dA ds)
      (phi : BoundaryL2 e C metric hb)
      {X : Type*} [NormedAddCommGroup X] (u : X)
      (At Aw : Fin F.data.r → ℝ) (K : ℝ),
      (∀ i, 0 ≤ At i) → (∀ i, 0 ≤ Aw i) → 0 ≤ K →
      RobinEnergyCompletion.boundary (I e) dA ds w = phi →
      RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n →
      ‖phi‖ ≤ ‖u‖ →
      (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) ≤
        ∑ i, (At i *
          (∫ t, (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          Aw i * ‖w‖ ^ 2) →
      (∑ i, ∫ t,
          (F.data.localized i).localization.packet.firstTrace 1 t ^ 2) ≤
        K * ‖u‖ ^ 2 →
      ‖n‖ ≤ Real.sqrt
        (2 * ((∑ i, At i) + ∑ i, Aw i) * (K + 1) +
          ((∑ i, At i) + ∑ i, Aw i) ^ 2) * ‖u‖ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G n F w phi X instX u At Aw K hAt hAw hK hboundary hglobal
    hphi hlocal htangent
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  have hsq := conormal_sq_le_tangential_add_energy_of_sum_local_bounds
    e metric C hb F w At Aw hAt hAw hlocal
  exact conormal_bound_of_sq_tangential_energy e metric C hb w n phi u
    (∑ i, ∫ t,
      (F.data.localized i).localization.packet.firstTrace 1 t ^ 2)
    ((∑ i, At i) + ∑ i, Aw i) K
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ hAt i)
      (Finset.sum_nonneg fun i _ ↦ hAw i))
    hK hboundary hglobal hphi hsq htangent

/-- For one fixed geometric Rellich family, the actual global conormal is
bounded by any physical `H¹` representative of its boundary value.  The
harmonic energy remainder is removed using the exact Green energy identity
and Young absorption; no interior norm remains on the right. -/
theorem exists_conormal_bound_of_physical_h1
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
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
      {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {n : Lp ℝ 2 ds}
      (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
        e metric C hb hE S f G n)
      (w : RobinEnergyCompletion.Space (I e) dA ds)
      (hglobal : RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
        e dA ds w f G n)
      (phi : BoundaryL2 e C metric hb)
      (hboundary : RobinEnergyCompletion.boundary (I e) dA ds w = phi)
      (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
        e metric C hb hE F.data.u phi)
      {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
      (R : Plateau Q) {sourceScale : ℝ}
      (A : Localization e C metric hb P Q sourceScale)
      (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
      (hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u = phi),
      ∃ c : ℝ, 0 ≤ c ∧ ‖n‖ ≤ c * ‖u‖ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite
    hE S f G n F w hglobal phi hboundary htrace r P Q R sourceScale A u hphysical
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨B, hB, hrellich⟩ :=
    exists_conormal_sq_le_tangential_add_energy e metric C hb F w hglobal
  obtain ⟨K, hK, htangent⟩ :=
    RiemannianPoissonHarmonicRellichH1.exists_sum_packet_firstTrace_energy_bound
      e metric C hb F phi htrace P Q R A u hphysical
  have hphi : ‖phi‖ ≤ ‖u‖ := by
    rw [← hphysical]
    exact A.norm_physical_le (by norm_num) u
  have hw := hglobal.norm_sq_le_conormal_boundary e dA ds
  have hw' : ‖w‖ ^ 2 ≤ ‖n‖ * ‖phi‖ + ‖phi‖ ^ 2 := by
    simpa only [hboundary] using hw
  have hphiSq : ‖phi‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg phi) (norm_nonneg u)).2 hphi
  have hmix : ‖n‖ * ‖phi‖ ≤ ‖n‖ * ‖u‖ :=
    mul_le_mul_of_nonneg_left hphi (norm_nonneg n)
  have hwBound : ‖w‖ ^ 2 ≤ ‖n‖ * ‖u‖ + ‖u‖ ^ 2 :=
    hw'.trans (add_le_add hmix hphiSq)
  let C₀ := 2 * B * (K + 1) + B ^ 2
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    positivity
  have hnSquare : ‖n‖ ^ 2 ≤ C₀ * ‖u‖ ^ 2 := by
    have hfirst : ‖n‖ ^ 2 ≤
        B * (K * ‖u‖ ^ 2 + ‖w‖ ^ 2) :=
      hrellich.trans (mul_le_mul_of_nonneg_left
        (add_le_add htangent le_rfl) hB)
    have hsecond : ‖n‖ ^ 2 ≤
        B * (K * ‖u‖ ^ 2 + (‖n‖ * ‖u‖ + ‖u‖ ^ 2)) :=
      hfirst.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hwBound) hB)
    nlinarith [sq_nonneg (‖n‖ - B * ‖u‖)]
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, ?_⟩
  have hsqrt : (Real.sqrt C₀) ^ 2 = C₀ := Real.sq_sqrt hC₀
  have hright : 0 ≤ Real.sqrt C₀ * ‖u‖ := mul_nonneg
    (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg n]

end SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixed_coefficients_eq_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixed_coefficients_eq_of_geometry

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedRellichWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedRellichWeight

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient


/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.weighted_remainder_le_of_bulk_compact_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.weighted_remainder_le_of_bulk_compact_bounds

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_sq_le_tangential_add_energy_of_sum_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_sq_le_tangential_add_energy_of_sum_local_bounds

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_bound_of_sum_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_bound_of_sum_local_bounds


/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_bound_of_sq_tangential_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.conormal_bound_of_sq_tangential_energy

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.exists_conormal_sq_le_tangential_add_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.exists_conormal_sq_le_tangential_add_energy

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.exists_conormal_bound_of_physical_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound.exists_conormal_bound_of_physical_h1
