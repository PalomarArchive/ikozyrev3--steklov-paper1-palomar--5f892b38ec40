module

public import SteklovLean.FullChartIntrinsicPoissonBoundaryGreen
public import SteklovLean.RiemannianBoundaryFlux
public import SteklovLean.RiemannianBoundaryLengthMeasure

@[expose] public section

/-! # Physical boundary reading of the finite intrinsic Poisson Green term

The coordinate normal row in the finite local Green identity is transported
to the genuine outward unit conormal and the intrinsic boundary length.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonFiniteBoundaryGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryParameter
open FullChartBoundaryBuffer
open FullChartAffineWeakJet
open FullChartSmoothBoundaryScalar FullChartIntrinsicC1FluxCoefficients
open FullChartIntrinsicPoissonBoundaryGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianPoissonFirstTraceLimit RiemannianChartConormal
open RiemannianBoundaryLengthMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- The signed normal-row term in the finite local Green identity is exactly
the true unit-conormal pairing integrated against intrinsic boundary length. -/
theorem integral_boundaryFlux_eq_length_conormal
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (v : M → ℝ) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let c := C.centres (P i).chartIndex
    let z := (P i).modelPoint
    let S := boundaryParameters e z (P i).buffer
    let φ := scalar e C (P i) v
    Eq
      (-(∫ t, ∑ j, coefficient e C (P i) 0 j (boundaryPoint t) *
          (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t *
            φ (boundaryPoint t)))
      (MeasureTheory.integral (lengthMeasure e z c metric S) (fun t ↦
        (∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
          (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t) *
            φ (boundaryPoint t))) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  let c := C.centres (P i).chartIndex
  let z := (P i).modelPoint
  let S := boundaryParameters e z (P i).buffer
  let φ := scalar e C (P i) v
  have hS : IsCompact S := isCompact_boundaryParameters e z (P i).compact_buffer
  have hSD : S ⊆ parameterDomain e z c :=
    boundaryParameters_subset_domain e z c (P i).buffer_subset_target
  have htrace (j : Fin 2) := localFirstTrace_zero_off_core_ae
    e C P Q R ha scale g N i j
  have hφzero (t : ℝ) (ht : t ∉ S) : φ (boundaryPoint t) = 0 := by
    rw [show φ (boundaryPoint t) = (P i).cutoff (linePoint e z t) *
        v (physicalPoint e z c t) from scalar_boundary e C (P i) v t]
    have hc : (P i).cutoff (linePoint e z t) = 0 := by
      by_contra hn
      apply ht
      exact (P i).support_range ⟨subset_tsupport (P i).cutoff hn,
        linePoint_mem_range e z (P i).modelPoint_mem_frontier t⟩
    rw [hc, zero_mul]
  have hzero (t : ℝ) (ht : t ∉ S) :
      -(∑ j, coefficient e C (P i) 0 j (boundaryPoint t) *
        (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t *
          φ (boundaryPoint t)) = 0 := by
    rw [hφzero t ht]
    simp
  have hpoint : ∀ᵐ t ∂(volume.restrict S),
      -(∑ j, coefficient e C (P i) 0 j (boundaryPoint t) *
        (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t *
          φ (boundaryPoint t)) =
      RiemannianBoundaryLength.density e metric z c t *
        ((∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) *
          (localFirstTrace e C P Q R ha scale g N i j : ℝ → ℝ) t) *
            φ (boundaryPoint t)) := by
    filter_upwards [ae_restrict_mem hS.measurableSet,
      ae_restrict_of_ae (htrace 0), ae_restrict_of_ae (htrace 1)]
      with t htS ht0 ht1
    have htD := hSD htS
    by_cases hpC : physicalPoint e z c t ∈ (P i).core
    · have hcut : (P i).cutoff (linePoint e (P i).modelPoint t) = 1 := by
        change (P i).cutoff (linePoint e z t) = 1
        rw [← physicalPoint_coordinates e z c htD]
        exact ((P i).cutoff_one_on_core (physicalPoint e z c t) hpC).self_of_nhds
      simp only [Fin.sum_univ_two, coefficient_boundary, hcut, one_mul]
      have hpSource := physicalPoint_mem_source e z c htD
      have h0 := length_mul_conormalCoeff (I e) (b e) c
        (physicalPoint e z c t) hpSource 0
      have h1 := length_mul_conormalCoeff (I e) (b e) c
        (physicalPoint e z c t) hpSource 1
      rw [RiemannianBoundaryFlux.density_eq_gram e metric z c htD]
      linear_combination
        -((localFirstTrace e C P Q R ha scale g N i 0 : ℝ → ℝ) t *
          φ (boundaryPoint t)) * h0 -
        ((localFirstTrace e C P Q R ha scale g N i 1 : ℝ → ℝ) t *
          φ (boundaryPoint t)) * h1
    · have hz0 := ht0 htD hpC
      have hz1 := ht1 htD hpC
      simp only [Fin.sum_univ_two, hz0, hz1, mul_zero, add_zero, neg_zero,
        zero_mul]
  have hρ : AEMeasurable
      (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e metric z c t))
      (volume.restrict S) :=
    (show ContinuousOn
        (fun t ↦ ENNReal.ofReal (RiemannianBoundaryLength.density e metric z c t)) S from
      fun _ ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
        (RiemannianBoundaryLength.contDiffAt_density e metric z c
          (P i).modelPoint_mem_frontier (hSD ht)).continuousAt).continuousWithinAt).aemeasurable
      hS.measurableSet
  have hfin : ∀ᵐ t ∂(volume.restrict S),
      ENNReal.ofReal (RiemannianBoundaryLength.density e metric z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  rw [← integral_neg]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    lengthMeasure, integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  apply integral_congr_ae
  filter_upwards [hpoint, ae_restrict_mem hS.measurableSet] with t ht htS
  rw [ENNReal.toReal_ofReal
    (RiemannianBoundaryLength.density_pos e metric z c
      (hSD htS)).le]
  simpa only [smul_eq_mul] using ht

/-- The finite local Poisson Green identity with its boundary term already
expressed as the genuine outward unit-conormal pairing in `L²(ds_g)`. -/
theorem green_surfacePlateauLocalPoisson_length
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q)
    {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    {v : M → ℝ} (hv : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 v) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    let u := FullChartH32PoissonPlateauPush.surfacePlateauLocalPoisson
      e C P Q R ha scale g N i
    let A := coefficient e C (P i)
    let c := C.centres (P i).chartIndex
    let z := (P i).modelPoint
    let S := boundaryParameters e z (P i).buffer
    let φ := scalar e C (P i) v
    Eq
      (∫ x, ∑ k, ∑ l,
        A k l x * HalfSpaceWithinGreen.withinPartial (scalar e C (P i) u) l x *
          HalfSpaceWithinGreen.withinPartial φ k x
        ∂(volume.restrict upperHalfPlane))
      ((MeasureTheory.integral (lengthMeasure e z c metric S) (fun t ↦
          (∑ l, conormalCoeff (I e) (b e) c l (physicalPoint e z c t) *
            (localFirstTrace e C P Q R ha scale g N i l : ℝ → ℝ) t) *
              φ (boundaryPoint t))) -
        ∫ x, ∑ k, ∑ l,
          (A k l x * HalfSpaceWithinGreen.withinPartial
              (HalfSpaceWithinGreen.withinPartial (scalar e C (P i) u) l) k x +
            HalfSpaceWithinGreen.withinPartial (A k l) k x *
              HalfSpaceWithinGreen.withinPartial (scalar e C (P i) u) l x) * φ x
          ∂(volume.restrict upperHalfPlane)) := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  have H := green_surfacePlateauLocalPoisson_boundary
    e C P Q R ha scale g N i hv
  have hb := integral_boundaryFlux_eq_length_conormal
    e metric C P Q R ha scale g N i v
  dsimp only at H hb
  rw [hb] at H
  exact H

end SteklovLean.RiemannianPoissonFiniteBoundaryGreen

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonFiniteBoundaryGreen.integral_boundaryFlux_eq_length_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteBoundaryGreen.integral_boundaryFlux_eq_length_conormal

/-- info: 'SteklovLean.RiemannianPoissonFiniteBoundaryGreen.green_surfacePlateauLocalPoisson_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonFiniteBoundaryGreen.green_surfacePlateauLocalPoisson_length
