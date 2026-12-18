module

public import SteklovLean.FullChartBoundaryDominantReconstruction
public import SteklovLean.FullChartBoundaryPhysicalEstimate

@[expose] public section

/-!
# Physical estimates on dominant boundary collars

The restricted coordinate reconstruction is transferred back to the weighted
physical norms on compact pieces of the genuine dominant collars.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryDominantPhysicalEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open ImmersionCoordinates BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryDominantCollar
open FullChartBoundaryDominantReconstruction FullChartCompactPartition
open InvariantWeakCoefficientBounds RiemannianGradient FullChartAffineWeakJet
open HalfSpaceW22Extension AffineHaarWeakTransport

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

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

private theorem weighted_four_collar_le
    {A00 A01 A10 A11 s00 s01 s10 s11 f : ℝ}
    (hA00 : 0 ≤ A00) (hA01 : 0 ≤ A01) (hA10 : 0 ≤ A10) (hA11 : 0 ≤ A11)
    (hs00 : 0 ≤ s00) (hs01 : 0 ≤ s01) (hs10 : 0 ≤ s10) (hs11 : 0 ≤ s11)
    :
    A00 * (s00 + f) + A01 * (s01 + f) +
        (A10 * (s10 + f) + A11 * (s11 + f)) ≤
      (A00 + A01 + A10 + A11) * (s00 + s01 + (s10 + s11) + f) := by
  nlinarith [
    mul_nonneg hA00 (add_nonneg (add_nonneg hs01 hs10) hs11),
    mul_nonneg hA01 (add_nonneg (add_nonneg hs00 hs10) hs11),
    mul_nonneg hA10 (add_nonneg (add_nonneg hs00 hs01) hs11),
    mul_nonneg hA11 (add_nonneg (add_nonneg hs00 hs01) hs10)]

private theorem weighted_three_collar_le
    {Av Ag Ah v s f : ℝ} (hAv : 0 ≤ Av) (hAg : 0 ≤ Ag) (hAh : 0 ≤ Ah)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    Av * v + Ag * f + Ah * (s + f) ≤ (Av + Ag + Ah) * (v + f + s) := by
  nlinarith [mul_nonneg hAv (add_nonneg hf hs), mul_nonneg hAg (add_nonneg hv hs),
    mul_nonneg hAh hv]

include hrho hpos in
/-- The weighted physical value on a compact piece of a dominant collar is
controlled by the original centered value restricted to its coordinate
dominant half-collar. -/
theorem exists_value_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (i : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q i) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * weakLpTerm
          (FullChartBoundaryDensity.coordinateValue e μ C F rho δ hE (P i).chartIndex
            (K := (P i).buffer) (P i).cutoff (P i).modelPoint
              (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE)))
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  let c := C.centres (P i).chartIndex
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDr : D ⊆ (P i).region := fun p hp ↦ (hDc hp).1
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    exact (P i).core_subset_source ((P i).region_subset_core (hDr hp))
  have hZ : IsCompact Z := hD.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) := by
    apply Measure.restrict_congr_set
    have hfront : ∀ᵐ y ∂μ, y ∉ frontier (range (I e)) := by
      rw [ae_iff]
      apply measure_mono_null
        (show {y : E | ¬y ∉ frontier (range (I e))} ⊆ frontier (range (I e)) by
          intro y hy
          simpa only [mem_setOf_eq, not_not] using hy)
      exact ClosableManifold.measure_frontier_range_eq_zero (I e) μ
    filter_upwards [hfront] with y hy
    apply propext
    constructor
    · intro hyZ
      refine ⟨hyZ, hZT hyZ, ?_⟩
      have hyR := extChartAt_target_subset_range c (hZT hyZ)
      by_contra hni
      apply hy
      rw [(I e).isClosed_range.frontier_eq]
      exact ⟨hyR, hni⟩
    · exact And.left
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ)
  let B := (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  have hw := hweighted (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
    ((InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).value_mem.restrict D)
  have hZK : Z ⊆ (P i).buffer := by
    rintro y ⟨p, hp, rfl⟩
    exact (P i).model_image_core_subset_buffer
      ⟨p, (P i).region_subset_core (hDr hp), rfl⟩
  have hone : ∀ y ∈ Z ∩ U, (P i).cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    exact (P i).cutoff_one_on_core p ((P i).region_subset_core (hDr hp))
  have hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) ''
      (Z ∩ U) ⊆ dominantHalfCollar e C P Q i := by
    rintro q ⟨y, ⟨⟨p, hp, rfl⟩, hyU⟩, rfl⟩
    have hpcol := (hDc hp).2
    change centeredPhysicalReading e C P i p ∈ dominantHalfCollar e C P Q i at hpcol
    simpa only [centeredPhysicalReading, c] using hpcol
  have hp := value_term_le_dominantHalfCollar e μ C F rho δ hE hrho hpos
    P Q i (hZ.measurableSet.inter
      (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone hTD u
  rw [hZU] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hp hA).trans_eq (by ring))

include hrho hpos in
/-- Each physical chart-frame gradient component on a compact dominant
collar is controlled by its original centered first slot restricted to the
coordinate dominant half-collar. -/
theorem exists_first_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (i : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q i) (k : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (fun p ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient p
            (chartFrameFib (I e) (C.centres (P i).chartIndex) p (halfSpaceBasis e k)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * weakLpTerm
          (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
            (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
            (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
              (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  let c := C.centres (P i).chartIndex
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDr : D ⊆ (P i).region := fun p hp ↦ (hDc hp).1
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    exact (P i).core_subset_source ((P i).region_subset_core (hDr hp))
  have hZ : IsCompact Z := hD.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) := by
    apply Measure.restrict_congr_set
    have hfront : ∀ᵐ y ∂μ, y ∉ frontier (range (I e)) := by
      rw [ae_iff]
      apply measure_mono_null
        (show {y : E | ¬y ∉ frontier (range (I e))} ⊆ frontier (range (I e)) by
          intro y hy
          simpa only [mem_setOf_eq, not_not] using hy)
      exact ClosableManifold.measure_frontier_range_eq_zero (I e) μ
    filter_upwards [hfront] with y hy
    apply propext
    constructor
    · intro hyZ
      refine ⟨hyZ, hZT hyZ, ?_⟩
      have hyR := extChartAt_target_subset_range c (hZT hyZ)
      by_contra hni
      apply hy
      rw [(I e).isClosed_range.frontier_eq]
      exact ⟨hyR, hni⟩
    · exact And.left
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ + 2)
  let B := (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  let f : M → ℝ := fun p ↦
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient p
      (chartFrameFib (I e) c p (halfSpaceBasis e k))
  have hf : MemLp f 2 ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) :=
    WeakW12ChartReadings.compact_reading_mem (I e) μ (halfSpaceBasis e) c k hD hDs
      (CompatibleWeakToW12.rawToWeak (I e) μ (halfSpaceBasis e) C F rho δ hE
        hrho hpos u)
  have hw := hweighted f hf
  have hZK : Z ⊆ (P i).buffer := by
    rintro y ⟨p, hp, rfl⟩
    exact (P i).model_image_core_subset_buffer
      ⟨p, (P i).region_subset_core (hDr hp), rfl⟩
  have hone : ∀ y ∈ Z ∩ U, (P i).cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    exact (P i).cutoff_one_on_core p ((P i).region_subset_core (hDr hp))
  have hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) ''
      (Z ∩ U) ⊆ dominantHalfCollar e C P Q i := by
    rintro q ⟨y, ⟨⟨p, hp, rfl⟩, hyU⟩, rfl⟩
    have hpcol := (hDc hp).2
    change centeredPhysicalReading e C P i p ∈ dominantHalfCollar e C P Q i at hpcol
    simpa only [centeredPhysicalReading, c] using hpcol
  have hp := first_term_le_dominantHalfCollar e μ C F rho δ hE hrho hpos
    P Q i (hZ.measurableSet.inter
      (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone hTD u k
  have hfirst :
      CompatibleInteriorCanonicalReadings.first (I e) μ (halfSpaceBasis e) F rho δ hE C
          (C.centres (P i).chartIndex) u k =
        InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient k := by
    funext y
    exact FullChartInteriorH2Rellich.canonical_first_eq_gradientFieldChartReading
      (I e) μ (halfSpaceBasis e) C F rho δ hE (P i).chartIndex u k y
  have hp' : weakLpTerm
      (InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient k)
      (μ.restrict (Z ∩ U)) ≤
      B * weakLpTerm
        (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
          (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
          (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
            (u : UniformSpace.Completion
              (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
        (volume.restrict (dominantHalfCollar e C P Q i)) := by
    rw [← hfirst]
    simpa only [B] using hp
  change weakLpTerm f ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤ _
  have hwc : weakLpTerm f ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      A * weakLpTerm
        (InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient k)
        (μ.restrict Z) := by
    have hmu : MS.mu1 (I e) μ (halfSpaceBasis e) rho δ =
        (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e)).withDensity
          (Pointwise.wt rho (2 * δ + 2)) := rfl
    have hcoord : (fun y ↦ f ((extChartAt (I e) c).symm y)) =
        InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient k := rfl
    rw [hmu]
    simpa only [hcoord, Z] using hw
  rw [hZU] at hwc
  exact hwc.trans ((mul_le_mul_of_nonneg_left hp' hA).trans_eq (by ring))

include hrho hpos in
/-- The full intrinsic physical gradient on a compact dominant collar is
controlled by the two original centered first slots on the coordinate
collar. -/
theorem exists_gradient_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (i : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q i) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (invariantGradientNorm (I e)
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * (∑ k : Fin 2, weakLpTerm
          (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
            (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
            (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
              (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
          (volume.restrict (dominantHalfCollar e C P Q i))) := by
  let c := C.centres (P i).chartIndex
  have hDr : D ⊆ (P i).region := fun p hp ↦ (hDc hp).1
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    exact (P i).core_subset_source ((P i).region_subset_core (hDr hp))
  obtain ⟨A0, hA0, h0⟩ := exists_first_term_le_collar
    e μ C F rho δ hE hrho hpos P Q i hD hDc 0
  obtain ⟨A1, hA1, h1⟩ := exists_first_term_le_collar
    e μ C F rho δ hE hrho hpos P Q i hD hDc 1
  obtain ⟨B, hB, hframe⟩ := RiemannianGradient.exists_uniform_coord_bound
    (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) hD
    (show D ⊆ (chartAt (EuclideanHalfSpace 2) c).source by
      simpa only [extChartAt_source] using hDs)
  refine ⟨B * (A0 + A1), mul_nonneg hB (add_nonneg hA0 hA1), fun u ↦ ?_⟩
  let g := (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient
  let q : Fin 2 → M → ℝ := fun k p ↦ ‖g p
    (chartFrameFib (I e) c p (halfSpaceBasis e k))‖
  let wu := CompatibleWeakToW12.rawToWeak (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos u
  have hg : ∀ k, MemLp
      (fun p ↦ g p (chartFrameFib (I e) c p (halfSpaceBasis e k))) 2
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := fun k ↦
    WeakW12ChartReadings.compact_reading_mem (I e) μ (halfSpaceBasis e) c k hD hDs wu
  have hsum : MemLp (B • (q 0 + q 1)) 2
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) :=
    (((hg 0).norm.add (hg 1).norm).const_smul B)
  have hmono : eLpNorm (invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)) 2
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      eLpNorm (B • (q 0 + q 1)) 2
        ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := by
    apply eLpNorm_mono_ae
      (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).gradient_mem.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    have ht := hframe p hp (g p)
    simp_rw [← chartFrameFib_basis_eq_frame (I e) (halfSpaceBasis e) c p (hDs hp)] at ht
    change ‖invariantGradientNorm (I e)
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1) p‖ ≤
      ‖B * (q 0 p + q 1 p)‖
    rw [Real.norm_of_nonneg
        (invariantGradientNorm_nonneg (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1) p),
      Real.norm_of_nonneg (mul_nonneg hB
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    simpa only [invariantGradientNorm, WeakCotangentRiemannian.intrinsicCotangentNorm,
      Fin.sum_univ_two, q, g, Real.norm_eq_abs] using ht
  have hcoord : weakLpTerm
      (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ
        (halfSpaceBasis e) u.1))
        ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      B * (weakLpTerm (fun p ↦ g p
          (chartFrameFib (I e) c p (halfSpaceBasis e 0)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm (fun p ↦ g p
          (chartFrameFib (I e) c p (halfSpaceBasis e 1)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D)) := by
    have hr := ENNReal.toReal_mono hsum.eLpNorm_ne_top hmono
    change weakLpTerm _ _ ≤ weakLpTerm (B • _) _ at hr
    rw [weakLpTerm_smul, abs_of_nonneg hB] at hr
    apply hr.trans
    have hadd := weakLpTerm_add_le (hg 0).norm (hg 1).norm
    simp only [weakLpTerm, eLpNorm_norm _ (hg 0).aestronglyMeasurable,
      eLpNorm_norm _ (hg 1).aestronglyMeasurable] at hadd
    exact mul_le_mul_of_nonneg_left hadd hB
  let s : Fin 2 → ℝ := fun k ↦ weakLpTerm
    (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
        (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
    (volume.restrict (dominantHalfCollar e C P Q i))
  have hs : ∀ k, 0 ≤ s k := fun k ↦ weakLpTerm_nonneg _ _
  have hc := hcoord.trans (mul_le_mul_of_nonneg_left (add_le_add (h0 u) (h1 u)) hB)
  simp only [Fin.sum_univ_two]
  change weakLpTerm _ _ ≤ B * (A0 + A1) * (s 0 + s 1)
  apply hc.trans
  dsimp only [s]
  nlinarith [mul_nonneg hA0 (hs 0), mul_nonneg hA1 (hs 1),
    mul_nonneg hA0 (hs 1), mul_nonneg hA1 (hs 0)]

include hrho hpos in
/-- Each weighted physical raw second chart coefficient on a compact
dominant collar is controlled by the corresponding original centered second
slot restricted to the coordinate collar. -/
theorem exists_second_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (i : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q i) (k l : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          ((InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).rawSecondCoeff
            (P i).chartIndex k l)
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * weakLpTerm
          (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
            (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
            (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
              (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE))).2.2 k l : CoordinatePlane → ℝ) q)
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  let c := C.centres (P i).chartIndex
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDr : D ⊆ (P i).region := fun p hp ↦ (hDc hp).1
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    exact (P i).core_subset_source ((P i).region_subset_core (hDr hp))
  have hZ : IsCompact Z := hD.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) := by
    apply Measure.restrict_congr_set
    have hfront : ∀ᵐ y ∂μ, y ∉ frontier (range (I e)) := by
      rw [ae_iff]
      apply measure_mono_null
        (show {y : E | ¬y ∉ frontier (range (I e))} ⊆ frontier (range (I e)) by
          intro y hy
          simpa only [mem_setOf_eq, not_not] using hy)
      exact ClosableManifold.measure_frontier_range_eq_zero (I e) μ
    filter_upwards [hfront] with y hy
    apply propext
    constructor
    · intro hyZ
      refine ⟨hyZ, hZT hyZ, ?_⟩
      have hyR := extChartAt_target_subset_range c (hZT hyZ)
      by_contra hni
      apply hy
      rw [(I e).isClosed_range.frontier_eq]
      exact ⟨hyR, hni⟩
    · exact And.left
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ + 4)
  let B := (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  let f : M → ℝ :=
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).rawSecondCoeff
      (P i).chartIndex k l
  have hDA : D ⊆ (C.fullAtlas (I e)).patch (P i).chartIndex := by
    simpa only [BoundaryInteriorAtlas.CountableChartCover.fullAtlas, c] using hDs
  have hf : MemLp f 2 ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) :=
    InducedLeviCoefficientBounds.rawSecondCoeff_memLp_on_compact
      (I e) μ (halfSpaceBasis e) F hrho hpos
      (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1) u.2
      (P i).chartIndex k l hD hDA
  have hw := hweighted f hf
  have hZK : Z ⊆ (P i).buffer := by
    rintro y ⟨p, hp, rfl⟩
    exact (P i).model_image_core_subset_buffer
      ⟨p, (P i).region_subset_core (hDr hp), rfl⟩
  have hone : ∀ y ∈ Z ∩ U, (P i).cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    exact (P i).cutoff_one_on_core p ((P i).region_subset_core (hDr hp))
  have hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) ''
      (Z ∩ U) ⊆ dominantHalfCollar e C P Q i := by
    rintro q ⟨y, ⟨⟨p, hp, rfl⟩, hyU⟩, rfl⟩
    have hpcol := (hDc hp).2
    change centeredPhysicalReading e C P i p ∈ dominantHalfCollar e C P Q i at hpcol
    simpa only [centeredPhysicalReading, c] using hpcol
  have hp := second_term_le_dominantHalfCollar e μ C F rho δ hE hrho hpos
    P Q i (hZ.measurableSet.inter
      (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone hTD u k l
  have heq :
      rawSecondChartReading (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          (P i).chartIndex k l =ᵐ[μ.restrict (Z ∩ U)]
        CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e)
          F rho δ hE C (C.centres (P i).chartIndex) u k l := by
    have hc := FullChartCoreJet.stored_eq_canonical (I e) μ (halfSpaceBasis e)
      C F rho δ hE hrho hpos (P i).chartIndex u k l
    filter_upwards [ae_restrict_of_ae hc,
      ae_restrict_mem (hZ.measurableSet.inter
        (ClosableManifold.isOpen_chartU (I e) c).measurableSet)] with y hy hyZU
    exact (hy (by simpa only [c] using hyZU.2)).2
  have hchart : weakLpTerm
      (rawSecondChartReading (I e)
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
        (P i).chartIndex k l) (μ.restrict (Z ∩ U)) =
      weakLpTerm
        (CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e)
          F rho δ hE C (C.centres (P i).chartIndex) u k l)
        (μ.restrict (Z ∩ U)) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae heq]
  change weakLpTerm f ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤ _
  have hwc : weakLpTerm f ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      A * weakLpTerm
        (rawSecondChartReading (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          (P i).chartIndex k l) (μ.restrict Z) := by
    have hmu : MS.mu2 (I e) μ (halfSpaceBasis e) rho δ =
        (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e)).withDensity
          (Pointwise.wt rho (2 * δ + 4)) := rfl
    have hcoord : (fun y ↦ f ((extChartAt (I e) c).symm y)) =
        rawSecondChartReading (I e)
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          (P i).chartIndex k l := rfl
    rw [hmu]
    simpa only [hcoord, Z] using hw
  rw [hZU, hchart] at hwc
  exact hwc.trans ((mul_le_mul_of_nonneg_left hp hA).trans_eq (by ring))

set_option maxHeartbeats 600000 in
include hrho hpos in
/-- A physical covariant-Hessian frame component is controlled by its raw
second slot and the two first slots on the same coordinate collar. -/
theorem exists_hessian_frame_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (a : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q a) (i j : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (fun p ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).hessian p
            (chartFrameFib (I e) (C.centres (P a).chartIndex) p (halfSpaceBasis e i))
            (chartFrameFib (I e) (C.centres (P a).chartIndex) p (halfSpaceBasis e j)))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A *
          (weakLpTerm
              (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
                (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
                (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                      (C.fullAtlas (I e)) μ rho δ hE))).2.2 i j : CoordinatePlane → ℝ) q)
              (volume.restrict (dominantHalfCollar e C P Q a)) +
            ∑ k : Fin 2, weakLpTerm
              (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
                (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
                (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                      (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
              (volume.restrict (dominantHalfCollar e C P Q a))) := by
  have hDA : D ⊆ (C.fullAtlas (I e)).patch (P a).chartIndex := by
    intro p hp
    change p ∈ (extChartAt (I e) (C.centres (P a).chartIndex)).source
    exact (P a).core_subset_source ((P a).region_subset_core (hDc hp).1)
  obtain ⟨A2, hA2, hsecond⟩ := exists_second_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc i j
  obtain ⟨A1, hA1, hfirst⟩ := exists_gradient_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc
  obtain ⟨B, hB, hphysical⟩ :=
    InducedLeviCoefficientBounds.exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      (I e) μ (halfSpaceBasis e) F rho δ hE hrho hpos
      (C.fullAtlas (I e)) (P a).chartIndex i j hD hDA
  refine ⟨A2 + B * A1, add_nonneg hA2 (mul_nonneg hB hA1), fun u ↦ ?_⟩
  let s2 := weakLpTerm
    (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
      (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
      (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
        (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE))).2.2 i j : CoordinatePlane → ℝ) q)
    (volume.restrict (dominantHalfCollar e C P Q a))
  let s1 := ∑ k : Fin 2, weakLpTerm
    (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
      (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
      (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
        (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE))).2.1 k : CoordinatePlane → ℝ) q)
    (volume.restrict (dominantHalfCollar e C P Q a))
  have hp := hphysical (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1) u.2
  have hs := hsecond u
  have hg := hfirst u
  have hmain := hp.trans (add_le_add hs (mul_le_mul_of_nonneg_left hg hB))
  change weakLpTerm _ _ ≤ (A2 + B * A1) * (s2 + s1)
  apply hmain.trans
  have hs2 : 0 ≤ s2 := weakLpTerm_nonneg _ _
  have hs1 : 0 ≤ s1 := by
    dsimp only [s1]
    exact Finset.sum_nonneg fun k hk ↦ weakLpTerm_nonneg _ _
  nlinarith [mul_nonneg hA2 hs1, mul_nonneg (mul_nonneg hB hA1) hs2]


set_option maxHeartbeats 600000 in
include hrho hpos in
/-- The full intrinsic physical Hessian norm on a compact dominant collar is
controlled by all four original centered second slots and both first slots on
the corresponding coordinate collar. -/
theorem exists_hessian_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (a : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q a) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (invariantHessianNorm (I e) hE
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * ((∑ i : Fin 2, ∑ j : Fin 2, weakLpTerm
              (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
                (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
                (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                      (C.fullAtlas (I e)) μ rho δ hE))).2.2 i j : CoordinatePlane → ℝ) q)
              (volume.restrict (dominantHalfCollar e C P Q a))) +
            ∑ i : Fin 2, weakLpTerm
              (fun q ↦ ((coordinateJet e μ C F rho δ hE hrho hpos
                (P a).chartIndex (P a).compact_buffer (P a).buffer_subset_target
                (P a).cutoff (P a).smooth_cutoff (P a).modelPoint
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                      (C.fullAtlas (I e)) μ rho δ hE))).2.1 i : CoordinatePlane → ℝ) q)
              (volume.restrict (dominantHalfCollar e C P Q a))) := by
  let c := C.centres (P a).chartIndex
  have hDsExt : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    exact (P a).core_subset_source ((P a).region_subset_core (hDc hp).1)
  have hDs : D ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using hDsExt
  obtain ⟨A00, hA00, h00⟩ := exists_hessian_frame_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc 0 0
  obtain ⟨A01, hA01, h01⟩ := exists_hessian_frame_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc 0 1
  obtain ⟨A10, hA10, h10⟩ := exists_hessian_frame_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc 1 0
  obtain ⟨A11, hA11, h11⟩ := exists_hessian_frame_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc 1 1
  obtain ⟨B, hB, hframe⟩ := PhysicalHessianNormComparison.exists_weakLpTerm_le_four_frame
    (I e) hE c (halfSpaceBasis e)
      (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ) hD hDs
  refine ⟨B * (A00 + A01 + A10 + A11),
    mul_nonneg hB (add_nonneg (add_nonneg (add_nonneg hA00 hA01) hA10) hA11), fun u ↦ ?_⟩
  let w := InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1
  have hmem : ∀ i j, MemLp
      (fun p ↦ w.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) j p))
      2 ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := by
    intro i j
    have hm := InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact
      (I e) μ (halfSpaceBasis e) (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1)
      (P a).chartIndex i j hD (show D ⊆ (C.fullAtlas (I e)).patch (P a).chartIndex by
        simpa only [BoundaryInteriorAtlas.CountableChartCover.fullAtlas, c] using hDsExt)
    apply hm.ae_eq
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    simp_rw [← chartFrameFib_basis_eq_frame (I e) (halfSpaceBasis e) c p (hDsExt hp)]
    rfl
  have hp := hframe w.hessian
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).hessian_symmetric hmem
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).hessian_mem.aestronglyMeasurable.restrict
  have heq (i j : Fin 2) : weakLpTerm
      (fun p ↦ w.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) j p))
      ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) =
      weakLpTerm
        (fun p ↦ w.hessian p (chartFrameFib (I e) c p (halfSpaceBasis e i))
          (chartFrameFib (I e) c p (halfSpaceBasis e j)))
        ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := by
    unfold weakLpTerm
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hpD
    simp_rw [← chartFrameFib_basis_eq_frame (I e) (halfSpaceBasis e) c p (hDsExt hpD)]
  simp only [Fin.sum_univ_two] at hp h00 h01 h10 h11 ⊢
  rw [heq 0 0, heq 0 1, heq 1 0, heq 1 1] at hp
  have hc := add_le_add (add_le_add (h00 u) (h01 u)) (add_le_add (h10 u) (h11 u))
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hc hB).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  apply weighted_four_collar_le hA00 hA01 hA10 hA11
  all_goals exact weakLpTerm_nonneg _ _


set_option maxHeartbeats 600000 in
include hrho hpos in
/-- The complete physical weighted `W^{2,2}` graph seminorm on a compact
piece of a dominant collar is controlled by the complete original centered
coordinate jet on that collar. -/
theorem exists_w22_term_le_collar {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P) (a : Fin r)
    {D : Set M} (hD : IsCompact D)
    (hDc : D ⊆ physicalDominantCollar e C P Q a) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm
          (invariantGradientNorm (I e)
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm
          (invariantHessianNorm (I e) hE
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * coordinateJetCollarSize e μ C F rho δ hE hrho hpos P Q
          (u : UniformSpace.Completion
            (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
              (C.fullAtlas (I e)) μ rho δ hE)) a := by
  obtain ⟨Av, hAv, hv⟩ := exists_value_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc
  obtain ⟨Ag, hAg, hg⟩ := exists_gradient_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc
  obtain ⟨Ah, hAh, hh⟩ := exists_hessian_term_le_collar
    e μ C F rho δ hE hrho hpos P Q a hD hDc
  refine ⟨Av + Ag + Ah, add_nonneg (add_nonneg hAv hAg) hAh, fun u ↦ ?_⟩
  have hc := add_le_add (add_le_add (hv u) (hg u)) (hh u)
  apply hc.trans
  rw [coordinateJetCollarSize]
  apply weighted_three_collar_le hAv hAg hAh
  · exact weakLpTerm_nonneg _ _
  · exact Finset.sum_nonneg fun i hi ↦
      Finset.sum_nonneg fun j hj ↦ weakLpTerm_nonneg _ _
  · exact Finset.sum_nonneg fun i hi ↦ weakLpTerm_nonneg _ _

end SteklovLean.FullChartBoundaryDominantPhysicalEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_value_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_value_term_le_collar

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_first_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_first_term_le_collar

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_gradient_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_gradient_term_le_collar


/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_second_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_second_term_le_collar

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_hessian_frame_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_hessian_frame_term_le_collar

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_hessian_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_hessian_term_le_collar

/-- info: 'SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_w22_term_le_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantPhysicalEstimate.exists_w22_term_le_collar

end AxiomCheck
