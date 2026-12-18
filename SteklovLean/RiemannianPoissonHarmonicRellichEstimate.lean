module

public import SteklovLean.RiemannianPoissonHarmonicRellichConormal
public import SteklovLean.RiemannianRellichConormal

@[expose] public section

/-!
# Summing the quantitative harmonic Rellich estimates

The local harmonic Rellich construction stores its estimate as a predicate
with all integrals expanded.  This file names the four masses occurring in
that predicate, solves explicitly for the normalized normal mass, and sums
the result over the genuine finite plateau cover.  The result is the
quantitative input used after the physical boundary-measure comparison.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichEstimate

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open RiemannianPoissonHarmonicRellichPatch
open RiemannianBoundaryGreenTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryRellichCoefficient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- Squared normalized normal trace of one retained harmonic packet. -/
def normalMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  ∫ t, normalizedFirstTrace e C L.base.P L.localization.packet 0 t ^ 2

/-- Squared normalized tangential trace of one retained harmonic packet. -/
def tangentialMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  ∫ t, normalizedFirstTrace e C L.base.P L.localization.packet 1 t ^ 2

/-- The two normalized first-order bulk masses in the local Rellich bound. -/
def normalizedBulkMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  (∫ x, normalizedUpperFirst e C L.base.P
      L.localization.first 0 x ^ 2
        ∂(volume.restrict upperHalfPlane)) +
    ∫ x, normalizedUpperFirst e C L.base.P
      L.localization.first 1 x ^ 2
        ∂(volume.restrict upperHalfPlane)

/-- The compact zeroth/first-order physical remainder of one packet. -/
def physicalCompactMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  (∫ x in tsupport L.localization.a,
      LocalizedData.physicalValue e L x ^ 2
        ∂(volume.restrict upperHalfPlane)) +
    ∑ i, ∫ x in tsupport L.localization.a,
      LocalizedData.physicalFirst e L i x ^ 2
        ∂(volume.restrict upperHalfPlane)

/-- Squared normalized metric conormal of one retained packet. -/
def normalizedConormalMass
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) : ℝ :=
  ∫ t, RiemannianRellichConormal.conormal e C L.base.P
    (normalizedUpperGreen e C L.base.P L.localization.packet) t ^ 2

/-- The coefficient bound supplied by the absorption-small patch controls
its normalized metric conormal by the two normalized first traces. -/
theorem normalizedConormalMass_le
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) :
    let D := ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C L.base.P) * L.base.err + 1
    normalizedConormalMass e L ≤
      2 * D ^ 2 * (normalMass e L + tangentialMass e L) := by
  intro D
  let Q := normalizedUpperGreen e C L.base.P L.localization.packet
  have hD : 0 ≤ D := add_nonneg
    (mul_nonneg
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant_nonneg _)
      L.base.error_nonneg) (by norm_num)
  have hc (j : Fin 2) (t : ℝ) :
      ‖normalizedCoefficient e C L.base.P (boundaryPoint t) 0 j‖ ≤ D := by
    have ht : boundaryPoint t ∈ upperHalfPlane := by
      simp [boundaryPoint, upperHalfPlane]
    have he := norm_normalizedCoefficient_sub_one_apply_le
      e C L.base.P L.base.cutoff_range L.base.error_nonneg
        L.base.coefficient_close ht 0 j
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j‖ ≤ 1 := by
      fin_cases j <;> norm_num [Matrix.one_apply]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he h1)
  have hm (j : Fin 2) : MemLp
      (fun t ↦ normalizedCoefficient e C L.base.P (boundaryPoint t) 0 j *
        Q.firstTrace j t) 2 volume :=
    (RiemannianRellichConormal.boundaryCoefficient_memLp_top
      e C L.base.P L.base.cutoff_range L.base.error_nonneg
      L.base.coefficient_close j).fun_mul (Q.firstTrace_memLp j)
  have hconormal : MemLp
      (RiemannianRellichConormal.conormal e C L.base.P Q) 2 volume := by
    refine MemLp.ae_eq (Filter.Eventually.of_forall (fun t ↦ ?_))
      (((hm 0).add (hm 1)).neg)
    simp only [RiemannianRellichConormal.conormal, Fin.sum_univ_two,
      Pi.add_apply, Pi.neg_apply]
  have hzero : MemLp (Q.firstTrace 0) 2 volume := Q.firstTrace_memLp 0
  have hone : MemLp (Q.firstTrace 1) 2 volume := Q.firstTrace_memLp 1
  have hpoint (t : ℝ) :
      RiemannianRellichConormal.conormal e C L.base.P Q t ^ 2 ≤
        2 * D ^ 2 * (Q.firstTrace 0 t ^ 2 + Q.firstTrace 1 t ^ 2) := by
    let c₀ := normalizedCoefficient e C L.base.P (boundaryPoint t) 0 0
    let c₁ := normalizedCoefficient e C L.base.P (boundaryPoint t) 0 1
    let x := Q.firstTrace 0 t
    let y := Q.firstTrace 1 t
    have hc₀ : c₀ ^ 2 ≤ D ^ 2 := by
      calc
        c₀ ^ 2 = |c₀| ^ 2 := (sq_abs c₀).symm
        _ ≤ D ^ 2 := (sq_le_sq₀ (abs_nonneg c₀) hD).2
          (by simpa [Real.norm_eq_abs] using hc 0 t)
    have hc₁ : c₁ ^ 2 ≤ D ^ 2 := by
      calc
        c₁ ^ 2 = |c₁| ^ 2 := (sq_abs c₁).symm
        _ ≤ D ^ 2 := (sq_le_sq₀ (abs_nonneg c₁) hD).2
          (by simpa [Real.norm_eq_abs] using hc 1 t)
    have hx : (c₀ * x) ^ 2 ≤ D ^ 2 * x ^ 2 := by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right hc₀ (sq_nonneg x)
    have hy : (c₁ * y) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right hc₁ (sq_nonneg y)
    have hadd : (c₀ * x + c₁ * y) ^ 2 ≤
        2 * ((c₀ * x) ^ 2 + (c₁ * y) ^ 2) := by
      nlinarith [sq_nonneg (c₀ * x - c₁ * y)]
    unfold RiemannianRellichConormal.conormal
    simp only [Fin.sum_univ_two, neg_sq]
    nlinarith
  have hright : Integrable
      (fun t ↦ 2 * D ^ 2 * (Q.firstTrace 0 t ^ 2 + Q.firstTrace 1 t ^ 2))
      volume :=
    ((hzero.integrable_sq.add hone.integrable_sq).const_mul (2 * D ^ 2))
  calc
    normalizedConormalMass e L =
        ∫ t, RiemannianRellichConormal.conormal e C L.base.P Q t ^ 2 := rfl
    _ ≤ ∫ t, 2 * D ^ 2 *
        (Q.firstTrace 0 t ^ 2 + Q.firstTrace 1 t ^ 2) :=
      integral_mono hconormal.integrable_sq hright hpoint
    _ = 2 * D ^ 2 * (normalMass e L + tangentialMass e L) := by
      rw [integral_const_mul, integral_add hzero.integrable_sq hone.integrable_sq]
      rfl

/-- The stored reverse Rellich inequality, explicitly solved for the full
normalized normal mass. -/
theorem normalMass_le
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (L : LocalizedData e C hE S f G p) (C₁ : ℝ)
    (h : PhysicalNormalTraceEstimate e L C₁) :
    normalMass e L ≤
      3 * tangentialMass e L +
        2 * C₁ * normalizedBulkMass e L +
        2 * RiemannianRellichSourceNorm.factor e C L.base.P *
          (L.localization.C * physicalCompactMass e L) := by
  unfold PhysicalNormalTraceEstimate at h
  unfold normalMass tangentialMass normalizedBulkMass physicalCompactMass
  linarith

/-- Summing the preceding estimate over the actual finite plateau cover
retains every local geometric constant and every mass explicitly. -/
theorem FinitePlateauEstimatedData.sum_normalMass_le
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (F : FinitePlateauEstimatedData e C hE S f G) :
    (∑ i, normalMass e (F.localized i)) ≤
      ∑ i,
        (3 * tangentialMass e (F.localized i) +
          2 * F.C₁ i * normalizedBulkMass e (F.localized i) +
          2 * RiemannianRellichSourceNorm.factor e C
              (F.localized i).base.P *
            ((F.localized i).localization.C *
              physicalCompactMass e (F.localized i))) := by
  exact Finset.sum_le_sum fun i _ ↦
    normalMass_le e (F.localized i) (F.C₁ i) (F.estimate i)

/-- The same finite estimate for a family whose local normal rows have
already been identified with one global physical conormal. -/
theorem FiniteConormalEstimatedData.sum_normalMass_le
    {C : CountableChartCover (M := M) (I e)}
    {metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)}
    {hb : IsCompact ((I e).boundary M)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (RiemannianGlobalBoundaryMeasure.boundaryMeasure
      e C metric hb)}
    (F : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n) :
    (∑ i, normalMass e (F.data.localized i)) ≤
      ∑ i,
        (3 * tangentialMass e (F.data.localized i) +
          2 * F.data.C₁ i * normalizedBulkMass e (F.data.localized i) +
          2 * RiemannianRellichSourceNorm.factor e C
              (F.data.localized i).base.P *
            ((F.data.localized i).localization.C *
              physicalCompactMass e (F.data.localized i))) :=
  FinitePlateauEstimatedData.sum_normalMass_le e F.data

end SteklovLean.RiemannianPoissonHarmonicRellichEstimate

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEstimate.normalMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEstimate.normalMass_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEstimate.normalizedConormalMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEstimate.normalizedConormalMass_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEstimate.FinitePlateauEstimatedData.sum_normalMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEstimate.FinitePlateauEstimatedData.sum_normalMass_le

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichEstimate.FiniteConormalEstimatedData.sum_normalMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichEstimate.FiniteConormalEstimatedData.sum_normalMass_le
