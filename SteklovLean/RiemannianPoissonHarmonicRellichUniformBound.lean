module

public import SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover
public import SteklovLean.RiemannianPoissonHarmonicRellichUniformMass
public import SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1
public import SteklovLean.RiemannianPoissonHarmonicRellichEnergyBound
public import SteklovLean.RiemannianPoissonHarmonicRellichH1

@[expose] public section

/-!
# A uniform conormal bound from one fixed Rellich cover

All numerical constants are selected before the finite harmonic packet.
The packet may then vary as long as it retains the fixed patch geometry.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichUniformBound

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace
open RiemannianPoissonHarmonicRellichPatch
open RiemannianPoissonHarmonicRellichEstimate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

/-- One fixed geometric cover supplies a single conormal constant for every
matching finite harmonic Rellich family and every physical `H¹` datum. -/
theorem exists_conormal_bound_for_matching_fixed_family
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M)
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (hE : Module.finrank ℝ E = 2) :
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
    ∀ (U : RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover
      e metric C hb), ∃ c : ℝ, 0 ≤ c ∧
      ∀ {S : Set M} {f : M → ℝ}
        {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {n : Lp ℝ 2 ds}
        (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
          e metric C hb hE S f G n)
        (w : RobinEnergyCompletion.Space (I e) dA ds)
        (phi : BoundaryL2 e C metric hb)
        (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
        (hboundary : RobinEnergyCompletion.boundary (I e) dA ds w = phi)
        (hglobal : RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n)
        (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
          e metric C hb hE FC.data.u phi)
        (hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u = phi)
        (hr : FC.data.r = U.r)
        (hgeometry : ∀ i : Fin FC.data.r,
          let j := Fin.cast hr i
          (FC.data.localized i).base.P = U.P j ∧
          (FC.data.localized i).base.err = U.err j ∧
          (FC.data.localized i).localization.a = (U.rellichCutoffs j).a ∧
          (FC.data.localized i).localization.C = U.sourceConstant j ∧
          FC.data.C₁ i = U.normalConstant j),
        ‖n‖ ≤ c * ‖u‖ := by
  intro instMetric instContinuous instContDiff dA instFinite ds instDsFinite U
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  letI : IsFiniteMeasureOnCompacts dA := instFinite
  letI : IsFiniteMeasure ds := instDsFinite
  obtain ⟨kappa, hkappa, hkappaLower⟩ :=
    RiemannianPoissonHarmonicRellichFlux.exists_fixed_family_density_lower_bound
      e metric U.P
  obtain ⟨Bb, hBb, hbulk⟩ :=
    RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_cutoff_normalizedBulkMass_energy_bound
      e metric C hb hcomponent U.P (fun i ↦ (U.rellichCutoffs i).a)
        (fun i ↦ (U.rellichCutoffs i).a_smooth)
        (fun i ↦ (U.rellichCutoffs i).a_compact)
  obtain ⟨Bc, hBc, hcompact⟩ :=
    RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physicalCompactMass_bound
      e metric C hb hcomponent U.P
  obtain ⟨Kt, hKt, htangent⟩ :=
    RiemannianPoissonHarmonicRellichCutoffH1.exists_fixed_family_firstTrace_energy_bound
      e metric C hb P Q R A U.P (fun i ↦ (U.rellichCutoffs i).a)
  let At : Fin U.r → ℝ := fun i ↦
    RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient
      e (U.P i) (U.err i) (kappa i)
  let Aw : Fin U.r → ℝ := fun i ↦
    RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient
      e (U.P i) (U.err i) (kappa i) (U.normalConstant i) (Bb i)
        (U.sourceConstant i) (Bc i)
  let K := ∑ i, Kt i
  let c := Real.sqrt
    (2 * ((∑ i, At i) + ∑ i, Aw i) * (K + 1) +
      ((∑ i, At i) + ∑ i, Aw i) ^ 2)
  have hAt (i) : 0 ≤ At i := by
    unfold At RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient
      RiemannianPoissonHarmonicRellichEnergyBound.fixedRellichWeight
    exact mul_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (mul_nonneg (hkappa i).le
          (RiemannianNormalizedRobinConormal.datumFactor_pos e C (U.P i)).le))
        (mul_nonneg (by norm_num) (sq_nonneg _)))
      (mul_nonneg (by norm_num)
        (RiemannianNormalizedRobinConormal.datumFactor_pos e C (U.P i)).le)
  have hAw (i) : 0 ≤ Aw i := by
    unfold Aw RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient
      RiemannianPoissonHarmonicRellichEnergyBound.fixedRellichWeight
    exact mul_nonneg
      (mul_nonneg
        (inv_nonneg.mpr (mul_nonneg (hkappa i).le
          (RiemannianNormalizedRobinConormal.datumFactor_pos e C (U.P i)).le))
        (mul_nonneg (by norm_num) (sq_nonneg _)))
      (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (U.normalConstant_nonneg i))
          (hBb i))
        (mul_nonneg (mul_nonneg (by norm_num)
          (RiemannianRellichSourceNorm.factor_pos e C (U.P i)).le)
          (mul_nonneg (U.sourceConstant_nonneg i) (hBc i))))
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hKt i
  refine ⟨c, Real.sqrt_nonneg _, ?_⟩
  intro S f G n FC w phi u hboundary hglobal htrace hphysical hr hgeometry
  let castIndex : Fin FC.data.r → Fin U.r :=
    (Fin.castOrderIso hr).toEquiv
  let kappaF : Fin FC.data.r → ℝ := fun i ↦ kappa (castIndex i)
  let AtF : Fin FC.data.r → ℝ := fun i ↦
    RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient
      e (FC.data.localized i).base.P (FC.data.localized i).base.err (kappaF i)
  let AwF : Fin FC.data.r → ℝ := fun i ↦
    RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient
      e (FC.data.localized i).base.P (FC.data.localized i).base.err (kappaF i)
        (FC.data.C₁ i) (Bb (castIndex i))
        (FC.data.localized i).localization.C (Bc (castIndex i))
  have hkappaF (i) : 0 < kappaF i := hkappa (castIndex i)
  have hlowerF : ∀ i t,
      HalfSpaceW22SeamClosure.boundaryPoint t ∈
        tsupport (FC.data.localized i).localization.a →
      kappaF i ≤ RiemannianBoundaryLength.density e metric
        (FC.data.localized i).base.P.modelPoint
        (C.centres (FC.data.localized i).base.P.chartIndex) t := by
    intro i t ht
    exact hkappaLower (castIndex i) (FC.data.localized i)
      (hgeometry i).1 t ht
  have hremainder :=
    RiemannianPoissonHarmonicRellichFlux.FiniteConormalEstimatedData.integral_sq_le_sum_remainder_of_density_lower_bound
      e metric C hb FC kappaF hkappaF hlowerF
  have hterm (i : Fin FC.data.r) :
      let L := FC.data.localized i
      let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C L.base.P) *
            L.base.err + 1
      (kappaF i * RiemannianNormalizedRobinConormal.datumFactor e C L.base.P)⁻¹ *
          (2 * D ^ 2 *
            (4 * tangentialMass e L +
              2 * FC.data.C₁ i * normalizedBulkMass e L +
              2 * RiemannianRellichSourceNorm.factor e C L.base.P *
                (L.localization.C * physicalCompactMass e L))) ≤
        AtF i * (∫ t, L.localization.packet.firstTrace 1 t ^ 2) +
          AwF i * ‖w‖ ^ 2 := by
    dsimp only
    let j := castIndex i
    obtain ⟨hP, _herr, ha, _hsource, _hnormal⟩ := hgeometry i
    have hbnd := hbulk j (FC.data.localized i) w n hP ha hglobal
    have hcmp := hcompact j (FC.data.localized i) w n hP hglobal
    have hraw :=
      RiemannianPoissonHarmonicRellichEnergyBound.weighted_remainder_le_of_bulk_compact_bounds
        e (FC.data.localized i) w (kappaF i) (FC.data.C₁ i)
          (Bb j) (Bc j) (hkappaF i) (FC.data.C₁_nonneg i) hbnd hcmp
    simpa only [AtF, AwF,
      RiemannianPoissonHarmonicRellichEnergyBound.fixedTangentialCoefficient,
      RiemannianPoissonHarmonicRellichEnergyBound.fixedEnergyCoefficient,
      RiemannianPoissonHarmonicRellichEnergyBound.fixedRellichWeight,
      j, mul_assoc] using hraw
  have hlocal :
      (∫ x, ((n : M → ℝ) x) ^ 2 ∂ds) ≤
        ∑ i, (AtF i *
          (∫ t, (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2) +
          AwF i * ‖w‖ ^ 2) :=
    hremainder.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hcoeff (i : Fin FC.data.r) :
      AtF i = At (castIndex i) ∧ AwF i = Aw (castIndex i) := by
    obtain ⟨hP, herr, _ha, hsource, hnormal⟩ := hgeometry i
    exact RiemannianPoissonHarmonicRellichEnergyBound.fixed_coefficients_eq_of_geometry
      e (FC.data.localized i) (U.P (castIndex i)) (U.err (castIndex i))
        (kappaF i) (FC.data.C₁ i) (U.normalConstant (castIndex i))
        (Bb (castIndex i)) (U.sourceConstant (castIndex i))
        (Bc (castIndex i)) hP herr hnormal hsource
  have hpacket (i : Fin FC.data.r) :=
    RiemannianPoissonHarmonicRellichH1.packet_valueTrace_eq_cutoff_physical
      e metric C hb FC phi htrace i
  have htangentEach (i : Fin FC.data.r) :
      (∫ t, (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2) ≤
        Kt (castIndex i) * ‖u‖ ^ 2 := by
    obtain ⟨hP, _herr, ha, _hsource, _hnormal⟩ := hgeometry i
    apply htangent (castIndex i) (FC.data.localized i) hP ha u
    simpa only [hphysical] using hpacket i
  have htangentSum :
      (∑ i, ∫ t,
        (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2) ≤
        K * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ i, Kt (castIndex i) * ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ htangentEach i
      _ = (∑ i, Kt (castIndex i)) * ‖u‖ ^ 2 := by rw [Finset.sum_mul]
      _ = K * ‖u‖ ^ 2 := by
        have hs : (∑ i, Kt (castIndex i)) = ∑ i, Kt i := by
          simpa only [castIndex] using
            (Equiv.sum_comp (Fin.castOrderIso hr).toEquiv Kt)
        rw [hs]
  have hphi : ‖phi‖ ≤ ‖u‖ := by
    rw [← hphysical]
    exact A.norm_physical_le (by norm_num) u
  have hn :=
    RiemannianPoissonHarmonicRellichEnergyBound.conormal_bound_of_sum_local_bounds
      e metric C hb FC w phi u AtF AwF K
        (fun i ↦ (hcoeff i).1 ▸ hAt (castIndex i))
        (fun i ↦ (hcoeff i).2 ▸ hAw (castIndex i))
        hK hboundary hglobal hphi hlocal htangentSum
  have hsumAt : (∑ i, AtF i) = ∑ i, At i := by
    calc
      _ = ∑ i, At (castIndex i) :=
        Finset.sum_congr rfl fun i _ ↦ (hcoeff i).1
      _ = _ := Equiv.sum_comp (Fin.castOrderIso hr).toEquiv At
  have hsumAw : (∑ i, AwF i) = ∑ i, Aw i := by
    calc
      _ = ∑ i, Aw (castIndex i) :=
        Finset.sum_congr rfl fun i _ ↦ (hcoeff i).2
      _ = _ := Equiv.sum_comp (Fin.castOrderIso hr).toEquiv Aw
  simpa only [c, hsumAt, hsumAw] using hn

end SteklovLean.RiemannianPoissonHarmonicRellichUniformBound

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichUniformBound.exists_conormal_bound_for_matching_fixed_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichUniformBound.exists_conormal_bound_for_matching_fixed_family
