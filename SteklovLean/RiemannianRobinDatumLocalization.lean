module

public import SteklovLean.RiemannianRobinDatumWeights

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.RiemannianRobinDatumLocalization
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open ImmersionCoordinates RiemannianGlobalBoundaryMeasure BoundaryLinePeriodization
open FullChartBoundaryParameter RiemannianBoundaryLength RiemannianNormalizedRobinConormal
open RiemannianRobinDatumWeights FullChartBoundaryNormalizedCoefficient BoundaryPatchParameterSupport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "ν" => boundaryMeasure e C g hb
/-- The full corrected datum is L2 for arbitrary physical L2 representatives.
One constant is chosen before both inputs; no continuity of either input is
required and both the Robin value term and the cutoff correction are retained. -/
theorem exists_bound (P : Patch I C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v w : BoundaryL2 e C g hb) (ρ u : M → ℝ),
      (v : M → ℝ) =ᵐ[ν] ρ → (w : M → ℝ) =ᵐ[ν] u →
      let r := correctedDatum e C P a
        (fun t ↦ u (physicalPoint e P.modelPoint (C.centres P.chartIndex) t))
        (fun t ↦ density e g P.modelPoint (C.centres P.chartIndex) t *
          (ρ (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) -
            u (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)))
      MemLp r 2 volume ∧ (∫ t, (r t)^2) ≤ B * (‖v‖ + ‖w‖)^2 := by
  intro instMetric
  obtain ⟨hS, hSc, hSb, hcover⟩ := boundaryPiece_spec e C P
  have hs := weights_support e C g P a hplateau
  have hc := weights_continuous e C g P a ha hplateau
  obtain ⟨Lρ, _, _, _, hLρ⟩ := RiemannianBoundaryL2Localization.exists_lineLocalization
    e C g hb P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
    hS hSc hSb (loadWeight e C g P a) hc.1 (hs.1.trans hcover)
  obtain ⟨Lu, _, _, _, hLu⟩ := RiemannianBoundaryL2Localization.exists_lineLocalization
    e C g hb P.modelPoint (C.centres P.chartIndex) P.modelPoint_mem_frontier
    hS hSc hSb (responseWeight e C g P a) hc.2 (hs.2.trans hcover)
  refine ⟨(‖Lρ‖ + ‖Lu‖)^2, sq_nonneg _, ?_⟩
  intro v w ρ u hv hw r
  let z := Lρ v + Lu w
  have hz : (z : ℝ → ℝ) =ᵐ[volume] r := by
    filter_upwards [Lp.coeFn_add (Lρ v) (Lu w), hLρ v ρ hv, hLu w u hw] with t ht hρ hu
    rw [ht, Pi.add_apply, hρ, hu]
    exact (corrected_eq_weights e C g P a ρ u t).symm
  refine ⟨(Lp.memLp z).ae_eq hz, ?_⟩
  have he : (∫ t, (r t)^2) = ‖z‖^2 := by
    rw [Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp z)]
    exact integral_congr_ae (hz.symm.mono fun t ht ↦ congrArg (fun q : ℝ ↦ q^2) ht)
  have hsize : ‖z‖ ≤ (‖Lρ‖ + ‖Lu‖) * (‖v‖ + ‖w‖) := by
    calc
      _ ≤ ‖Lρ v‖ + ‖Lu w‖ := norm_add_le _ _
      _ ≤ ‖Lρ‖ * ‖v‖ + ‖Lu‖ * ‖w‖ := add_le_add (Lρ.le_opNorm _) (Lu.le_opNorm _)
      _ ≤ _ := by
        nlinarith only [mul_nonneg (norm_nonneg Lρ) (norm_nonneg w),
          mul_nonneg (norm_nonneg Lu) (norm_nonneg v)]
  rw [he, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hsize 2

/-- Contractivity of the actual response will discharge the sole norm
premise. The resulting datum bound depends only on the physical load norm;
the geometric constant still precedes all loads and all response classes. -/
theorem exists_contractive_bound (P : Patch I C) (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν)
      (τ : BoundaryL2 e C g hb), ‖τ‖ ≤ ‖hρ.toLp ρ‖ →
      let r := correctedDatum e C P a
        (fun t ↦ (τ : M → ℝ) (physicalPoint e P.modelPoint (C.centres P.chartIndex) t))
        (fun t ↦ density e g P.modelPoint (C.centres P.chartIndex) t *
          (ρ (physicalPoint e P.modelPoint (C.centres P.chartIndex) t) -
            (τ : M → ℝ) (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)))
      MemLp r 2 volume ∧ (∫ t, (r t)^2) ≤ B * ‖hρ.toLp ρ‖^2 := by
  intro instMetric
  obtain ⟨B, hB, hbound⟩ := exists_bound e C g hb P a ha hplateau
  refine ⟨4 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro ρ hρ τ hτ r
  obtain ⟨hr, hsq⟩ := hbound (hρ.toLp ρ) τ ρ τ hρ.coeFn_toLp .rfl
  refine ⟨hr, hsq.trans ?_⟩
  have hs : ‖hρ.toLp ρ‖ + ‖τ‖ ≤ 2 * ‖hρ.toLp ρ‖ := by linarith only [hτ]
  have hp := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hs 2
  nlinarith only [mul_le_mul_of_nonneg_left hp hB]

end SteklovLean.RiemannianRobinDatumLocalization

/-- info: 'SteklovLean.RiemannianRobinDatumLocalization.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDatumLocalization.exists_bound

/-- info: 'SteklovLean.RiemannianRobinDatumLocalization.exists_contractive_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinDatumLocalization.exists_contractive_bound
