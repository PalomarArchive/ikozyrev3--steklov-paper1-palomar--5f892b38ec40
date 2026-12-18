module

public import SteklovLean.FullChartBoundaryPlateauEstimate
public import SteklovLean.FullChartCompactPartition
public import SteklovLean.CompatibleWeakToW12
public import SteklovLean.WeakW12CompactNorm
public import SteklovLean.PhysicalHessianNormComparison

@[expose] public section

/-!
# Physical compact estimates from one boundary chart reading

The model boundary is Haar-null.  Thus a compact physical piece meeting the manifold boundary can
be estimated on the honest Euclidean interior of its full chart, while the reflected readings keep
the entire centered half-plane norm.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryPhysicalEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartCompactPartition
open InvariantWeakCoefficientBounds RiemannianGradient FullChartAffineWeakJet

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

private theorem weighted_four_le
    {A00 A01 A10 A11 s00 s01 s10 s11 f0 f1 : ℝ}
    (hA00 : 0 ≤ A00) (hA01 : 0 ≤ A01) (hA10 : 0 ≤ A10) (hA11 : 0 ≤ A11)
    (hs00 : 0 ≤ s00) (hs01 : 0 ≤ s01) (hs10 : 0 ≤ s10) (hs11 : 0 ≤ s11) :
    A00 * (s00 + f0 + f1) + A01 * (s01 + f0 + f1) +
        (A10 * (s10 + f0 + f1) + A11 * (s11 + f0 + f1)) ≤
      (A00 + A01 + A10 + A11) * (s00 + s01 + (s10 + s11) + (f0 + f1)) := by
  nlinarith [
    mul_nonneg hA00 (add_nonneg (add_nonneg hs01 hs10) hs11),
    mul_nonneg hA01 (add_nonneg (add_nonneg hs00 hs10) hs11),
    mul_nonneg hA10 (add_nonneg (add_nonneg hs00 hs01) hs11),
    mul_nonneg hA11 (add_nonneg (add_nonneg hs00 hs01) hs10)]

private theorem weighted_three_le
    {Av Ag Ah v s f : ℝ} (hAv : 0 ≤ Av) (hAg : 0 ≤ Ag) (hAh : 0 ≤ Ah)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    Av * v + Ag * f + Ah * (s + f) ≤ (Av + Ag + Ah) * (v + s + f) := by
  nlinarith [mul_nonneg hAv (add_nonneg hs hf), mul_nonneg hAg (add_nonneg hv hs),
    mul_nonneg hAh hv]

private theorem restrict_image_to_chartU (c : M) {Z : Set E}
    (hZ : MeasurableSet Z) (hZT : Z ⊆ (extChartAt (I e) c).target) :
    μ.restrict Z = μ.restrict (Z ∩ ClosableManifold.chartU (I e) c) := by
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

/-- The physical value term on a compact boundary plateau is controlled by the reflected value
reading. -/
theorem exists_value_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * ‖FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos n
          P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
          P.cutoff P.smooth_cutoff z
          (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e)) u)‖ := by
  let c := C.centres n
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    simpa only [c, ← hPc] using P.region_subset_source (hDr hp)
  have hZ : IsCompact Z := hD.image_of_continuousOn ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) :=
    restrict_image_to_chartU e μ c hZ.measurableSet hZT
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ)
  let B := ((AffineHaarWeakTransport.haarFactor
    (volume : Measure HalfSpaceW22Extension.CoordinatePlane) μ
    (coordinateFrame e).symm)⁻¹).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  have hw := hweighted (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
    ((InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).value_mem.restrict D)
  have hZK : Z ⊆ P.buffer := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := FullChartCompactPush.tsupport_push_subset (I e) P.centre
      P.compact_buffer P.buffer_subset P.support_range
      (P.region_subset_support (hDr hp))
    have hqt := P.buffer_subset hq
    have he := congrArg (extChartAt (I e) P.centre) hqp
    rw [(extChartAt (I e) P.centre).right_inv hqt] at he
    simpa only [c, ← hPc] using he.symm ▸ hq
  have hone : ∀ y ∈ Z ∩ U, P.cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    have hn : (extChartAt (I e) c).target ∈ 𝓝 (extChartAt (I e) c p) :=
      mem_of_superset (ClosableManifold.isOpen_chartU (I e) c |>.mem_nhds hyU)
        (ClosableManifold.chartU_subset_target (I e) c)
    have hnP : (extChartAt (I e) P.centre).target ∈ 𝓝 (extChartAt (I e) P.centre p) := by
      simpa only [c, hPc] using hn
    simpa only [c, hPc] using P.cutoff_eventuallyEq_one_at_coord (hDr hp) hnP
  have hp := FullChartBoundaryPlateauEstimate.value_term_le e μ C F rho δ hE
    hrho hpos n P.compact_buffer
    (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z hz
    (hZ.measurableSet.inter (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone u
  rw [hZU] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hp hA).trans_eq (by ring))

/-- Every chart-frame gradient component on the same compact boundary plateau is controlled by
its reflected first reading. -/
theorem exists_first_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) (i : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (fun p ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient p
            (chartFrameFib (I e) (C.centres n) p (halfSpaceBasis e i)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
          P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
          P.cutoff P.smooth_cutoff z i
          (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e)) u)‖ := by
  let c := C.centres n
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    simpa only [c, ← hPc] using P.region_subset_source (hDr hp)
  have hZ : IsCompact Z := hD.image_of_continuousOn ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) :=
    restrict_image_to_chartU e μ c hZ.measurableSet hZT
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ + 2)
  let B := ((AffineHaarWeakTransport.haarFactor
    (volume : Measure HalfSpaceW22Extension.CoordinatePlane) μ
    (coordinateFrame e).symm)⁻¹).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  let f : M → ℝ := fun p ↦
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient p
      (chartFrameFib (I e) c p (halfSpaceBasis e i))
  have hf : MemLp f 2 ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) :=
    WeakW12ChartReadings.compact_reading_mem (I e) μ (halfSpaceBasis e) c i hD hDs
      (CompatibleWeakToW12.rawToWeak (I e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos u)
  have hw := hweighted f hf
  have hZK : Z ⊆ P.buffer := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := FullChartCompactPush.tsupport_push_subset (I e) P.centre
      P.compact_buffer P.buffer_subset P.support_range
      (P.region_subset_support (hDr hp))
    have hqt := P.buffer_subset hq
    have he := congrArg (extChartAt (I e) P.centre) hqp
    rw [(extChartAt (I e) P.centre).right_inv hqt] at he
    simpa only [c, ← hPc] using he.symm ▸ hq
  have hone : ∀ y ∈ Z ∩ U, P.cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    have hn : (extChartAt (I e) c).target ∈ 𝓝 (extChartAt (I e) c p) :=
      mem_of_superset (ClosableManifold.isOpen_chartU (I e) c |>.mem_nhds hyU)
        (ClosableManifold.chartU_subset_target (I e) c)
    have hnP : (extChartAt (I e) P.centre).target ∈ 𝓝 (extChartAt (I e) P.centre p) := by
      simpa only [c, hPc] using hn
    simpa only [c, hPc] using P.cutoff_eventuallyEq_one_at_coord (hDr hp) hnP
  have hp := FullChartBoundaryPlateauEstimate.first_term_le e μ C F rho δ hE
    hrho hpos n P.compact_buffer
    (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z hz
    (hZ.measurableSet.inter (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone u i
  change weakLpTerm f ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤ _
  have hwc : weakLpTerm f ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      A * weakLpTerm
        (InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient i)
        (μ.restrict Z) := by
    have hmu : MS.mu1 (I e) μ (halfSpaceBasis e) rho δ =
        (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e)).withDensity
          (Pointwise.wt rho (2 * δ + 2)) := rfl
    have hcoord : (fun y ↦ f ((extChartAt (I e) c).symm y)) =
        InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e) c
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient i := rfl
    rw [hmu]
    simpa only [hcoord, Z] using hw
  rw [hZU] at hwc
  exact hwc.trans ((mul_le_mul_of_nonneg_left hp hA).trans_eq (by ring))

/-- Every raw second coefficient on the same compact boundary plateau is controlled by its
reflected second reading.  The coefficient is the coordinate expression of the covariant Hessian
plus the induced Levi--Civita correction. -/
theorem exists_second_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) (i j : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          ((InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).rawSecondCoeff n i j)
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
          P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
          P.cutoff P.smooth_cutoff z i j
          (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
            (C.fullAtlas (I e)) u)‖ := by
  let c := C.centres n
  let Z : Set E := extChartAt (I e) c '' D
  let U := ClosableManifold.chartU (I e) c
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    simpa only [c, ← hPc] using P.region_subset_source (hDr hp)
  have hZ : IsCompact Z := hD.image_of_continuousOn ((continuousOn_extChartAt c).mono hDs)
  have hZT : Z ⊆ (extChartAt (I e) c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt (I e) c).map_source (hDs hp)
  have hZU : μ.restrict Z = μ.restrict (Z ∩ U) :=
    restrict_image_to_chartU e μ c hZ.measurableSet hZT
  obtain ⟨A, hA, hweighted⟩ := WeakW12CompactNorm.exists_weighted_restrict_le_chart
    (I e) μ (halfSpaceBasis e) c hrho hpos hZ hZT hD hDs (2 * δ + 4)
  let B := ((AffineHaarWeakTransport.haarFactor
    (volume : Measure HalfSpaceW22Extension.CoordinatePlane) μ
    (coordinateFrame e).symm)⁻¹).toReal ^ (1 / (2 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A * B, mul_nonneg hA hB, fun u ↦ ?_⟩
  let f : M → ℝ :=
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).rawSecondCoeff n i j
  have hDA : D ⊆ (C.fullAtlas (I e)).patch n := by
    simpa only [BoundaryInteriorAtlas.CountableChartCover.fullAtlas, c] using hDs
  have hf : MemLp f 2 ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) :=
    InducedLeviCoefficientBounds.rawSecondCoeff_memLp_on_compact
      (I e) μ (halfSpaceBasis e) F hrho hpos
      (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1) u.2 n i j hD hDA
  have hw := hweighted f hf
  have hZK : Z ⊆ P.buffer := by
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := FullChartCompactPush.tsupport_push_subset (I e) P.centre
      P.compact_buffer P.buffer_subset P.support_range
      (P.region_subset_support (hDr hp))
    have hqt := P.buffer_subset hq
    have he := congrArg (extChartAt (I e) P.centre) hqp
    rw [(extChartAt (I e) P.centre).right_inv hqt] at he
    simpa only [c, ← hPc] using he.symm ▸ hq
  have hone : ∀ y ∈ Z ∩ U, P.cutoff =ᶠ[𝓝 y] 1 := by
    rintro y ⟨⟨p, hp, rfl⟩, hyU⟩
    have hn : (extChartAt (I e) c).target ∈ 𝓝 (extChartAt (I e) c p) :=
      mem_of_superset (ClosableManifold.isOpen_chartU (I e) c |>.mem_nhds hyU)
        (ClosableManifold.chartU_subset_target (I e) c)
    have hnP : (extChartAt (I e) P.centre).target ∈ 𝓝 (extChartAt (I e) P.centre p) := by
      simpa only [c, hPc] using hn
    simpa only [c, hPc] using P.cutoff_eventuallyEq_one_at_coord (hDr hp) hnP
  have hp := FullChartBoundaryPlateauEstimate.second_term_le e μ C F rho δ hE
    hrho hpos n P.compact_buffer
    (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z hz
    (hZ.measurableSet.inter (ClosableManifold.isOpen_chartU (I e) c).measurableSet)
    inter_subset_right (inter_subset_left.trans hZK) hone u i j
  have heq :
      rawSecondChartReading (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          n i j =ᵐ[μ.restrict (Z ∩ U)]
        CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e) F rho δ hE C
          (C.centres n) u i j := by
    have hc := FullChartCoreJet.stored_eq_canonical (I e) μ (halfSpaceBasis e) C F rho δ hE
      hrho hpos n u i j
    filter_upwards [ae_restrict_of_ae hc,
      ae_restrict_mem (hZ.measurableSet.inter
        (ClosableManifold.isOpen_chartU (I e) c).measurableSet)] with y hy hyZU
    exact (hy (by simpa only [c] using hyZU.2)).2
  have hchart : weakLpTerm
      (rawSecondChartReading (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
        n i j) (μ.restrict (Z ∩ U)) =
      weakLpTerm
        (CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e) F rho δ hE C
          (C.centres n) u i j) (μ.restrict (Z ∩ U)) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae heq]
  change weakLpTerm f ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤ _
  have hwc : weakLpTerm f ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      A * weakLpTerm
        (rawSecondChartReading (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          n i j) (μ.restrict Z) := by
    have hmu : MS.mu2 (I e) μ (halfSpaceBasis e) rho δ =
        (Pointwise.riemannianMeasure (I e) μ (halfSpaceBasis e)).withDensity
          (Pointwise.wt rho (2 * δ + 4)) := rfl
    have hcoord : (fun y ↦ f ((extChartAt (I e) c).symm y)) =
        rawSecondChartReading (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
          n i j := by
      rfl
    rw [hmu]
    simpa only [hcoord, Z] using hw
  rw [hZU, hchart] at hwc
  exact hwc.trans ((mul_le_mul_of_nonneg_left hp hA).trans_eq (by ring))

/-- The full intrinsic gradient norm is bounded by the two reflected coordinate readings. -/
theorem exists_gradient_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * (‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
            P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
            P.cutoff P.smooth_cutoff z 0
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u)‖ +
          ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
            P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
            P.cutoff P.smooth_cutoff z 1
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u)‖) := by
  let c := C.centres n
  have hDs : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    simpa only [c, ← hPc] using P.region_subset_source (hDr hp)
  obtain ⟨A0, hA0, h0⟩ := exists_first_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 0
  obtain ⟨A1, hA1, h1⟩ := exists_first_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 1
  obtain ⟨B, hB, hframe⟩ := RiemannianGradient.exists_uniform_coord_bound
    (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) hD
    (show D ⊆ (chartAt (EuclideanHalfSpace 2) c).source by
      simpa only [extChartAt_source] using hDs)
  refine ⟨B * (A0 + A1), mul_nonneg hB (add_nonneg hA0 hA1), fun u ↦ ?_⟩
  let g := (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient
  let q : Fin 2 → M → ℝ := fun i p ↦ ‖g p (chartFrameFib (I e) c p (halfSpaceBasis e i))‖
  let wu := CompatibleWeakToW12.rawToWeak (I e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos u
  have hg : ∀ i, MemLp (fun p ↦ g p (chartFrameFib (I e) c p (halfSpaceBasis e i))) 2
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := fun i ↦
    WeakW12ChartReadings.compact_reading_mem (I e) μ (halfSpaceBasis e) c i hD hDs wu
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
    change ‖invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1) p‖ ≤
      ‖B * (q 0 p + q 1 p)‖
    rw [Real.norm_of_nonneg
        (invariantGradientNorm_nonneg (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1) p),
      Real.norm_of_nonneg (mul_nonneg hB (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    simpa only [invariantGradientNorm, WeakCotangentRiemannian.intrinsicCotangentNorm,
      Fin.sum_univ_two, q, g, Real.norm_eq_abs] using ht
  have hcoord : weakLpTerm
      (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
        ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
      B * (weakLpTerm (fun p ↦ g p (chartFrameFib (I e) c p (halfSpaceBasis e 0)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm (fun p ↦ g p (chartFrameFib (I e) c p (halfSpaceBasis e 1)))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D)) := by
    have hr := ENNReal.toReal_mono hsum.eLpNorm_ne_top hmono
    change weakLpTerm _ _ ≤ weakLpTerm (B • _) _ at hr
    rw [weakLpTerm_smul, abs_of_nonneg hB] at hr
    apply hr.trans
    have hadd := weakLpTerm_add_le (hg 0).norm (hg 1).norm
    simp only [weakLpTerm, eLpNorm_norm _ (hg 0).aestronglyMeasurable,
      eLpNorm_norm _ (hg 1).aestronglyMeasurable] at hadd
    exact mul_le_mul_of_nonneg_left hadd hB
  let r : Fin 2 → ℝ := fun i ↦
    ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
      P.cutoff P.smooth_cutoff z i
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ norm_nonneg _
  have hc' := hcoord.trans (mul_le_mul_of_nonneg_left (add_le_add (h0 u) (h1 u)) hB)
  change weakLpTerm _ _ ≤ B * (A0 + A1) * (r 0 + r 1)
  apply hc'.trans
  dsimp only [r]
  nlinarith [mul_nonneg hA0 (hr0 0), mul_nonneg hA1 (hr0 1),
    mul_nonneg hA0 (hr0 1), mul_nonneg hA1 (hr0 0)]

/-- Each physical covariant-Hessian frame component on a compact boundary plateau is controlled
by its reflected second reading together with the two reflected first readings. -/
theorem exists_hessian_frame_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) (i j : Fin 2) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (fun p ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).hessian p
            (chartFrameFib (I e) (C.centres n) p (halfSpaceBasis e i))
            (chartFrameFib (I e) (C.centres n) p (halfSpaceBasis e j)))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * (‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z i j
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖ +
          ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z 0
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖ +
          ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z 1
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖) := by
  have hDA : D ⊆ (C.fullAtlas (I e)).patch n := by
    intro p hp
    change p ∈ (extChartAt (I e) (C.centres n)).source
    simpa only [← hPc] using P.region_subset_source (hDr hp)
  obtain ⟨A2, hA2, hsecond⟩ := exists_second_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz i j
  obtain ⟨A1, hA1, hfirst⟩ := exists_gradient_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz
  obtain ⟨B, hB, hphysical⟩ :=
    InducedLeviCoefficientBounds.exists_hessianFrame_L2_bound_by_rawSecond_on_compact
      (I e) μ (halfSpaceBasis e) F rho δ hE hrho hpos (C.fullAtlas (I e)) n i j hD hDA
  refine ⟨A2 + B * A1, add_nonneg hA2 (mul_nonneg hB hA1), fun u ↦ ?_⟩
  let r2 : ℝ := ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
    P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
    P.cutoff P.smooth_cutoff z i j
    (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas (I e)) u)‖
  let r0 : ℝ := ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
    P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
    P.cutoff P.smooth_cutoff z 0
    (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas (I e)) u)‖
  let r1 : ℝ := ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
    P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
    P.cutoff P.smooth_cutoff z 1
    (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas (I e)) u)‖
  have hp := hphysical (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1)
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1) u.2
  have hs := hsecond u
  have hg := hfirst u
  have hmain := hp.trans (add_le_add hs (mul_le_mul_of_nonneg_left hg hB))
  change weakLpTerm _ _ ≤ (A2 + B * A1) * (r2 + r0 + r1)
  apply hmain.trans
  dsimp only [r2, r0, r1]
  nlinarith [norm_nonneg (FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
      P.cutoff P.smooth_cutoff z i j
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)),
    norm_nonneg (FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
      P.cutoff P.smooth_cutoff z 0
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)),
    norm_nonneg (FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
      P.cutoff P.smooth_cutoff z 1
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)), mul_nonneg hB hA1]

/-- The full intrinsic physical Hessian norm on a compact boundary plateau is controlled by the
four reflected second readings and the two reflected first readings. -/
theorem exists_hessian_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm
          (invariantHessianNorm (I e) hE
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * ((∑ i : Fin 2, ∑ j : Fin 2,
            ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z i j
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖) +
          ∑ i : Fin 2,
            ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z i
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖) := by
  let c := C.centres n
  have hDsExt : D ⊆ (extChartAt (I e) c).source := by
    intro p hp
    simpa only [c, ← hPc] using P.region_subset_source (hDr hp)
  have hDs : D ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using hDsExt
  obtain ⟨A00, hA00, h00⟩ := exists_hessian_frame_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 0 0
  obtain ⟨A01, hA01, h01⟩ := exists_hessian_frame_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 0 1
  obtain ⟨A10, hA10, h10⟩ := exists_hessian_frame_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 1 0
  obtain ⟨A11, hA11, h11⟩ := exists_hessian_frame_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz 1 1
  obtain ⟨B, hB, hframe⟩ := PhysicalHessianNormComparison.exists_weakLpTerm_le_four_frame
    (I e) hE c (halfSpaceBasis e)
      (MS.mu2 (I e) μ (halfSpaceBasis e) rho δ) hD hDs
  refine ⟨B * (A00 + A01 + A10 + A11),
    mul_nonneg hB (add_nonneg (add_nonneg (add_nonneg hA00 hA01) hA10) hA11), fun u ↦ ?_⟩
  let r := InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1
  have hmem : ∀ i j, MemLp
      (fun p ↦ r.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) j p))
      2 ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := by
    intro i j
    have hm := InducedLeviCoefficientBounds.hessianFrame_memLp_on_compact
      (I e) μ (halfSpaceBasis e) (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1)
      n i j hD (show D ⊆ (C.fullAtlas (I e)).patch n by
        simpa only [BoundaryInteriorAtlas.CountableChartCover.fullAtlas, c] using hDsExt)
    apply hm.ae_eq
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    simp_rw [← chartFrameFib_basis_eq_frame (I e) (halfSpaceBasis e) c p (hDsExt hp)]
    rfl
  have hp := hframe r.hessian
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).hessian_symmetric hmem
    (InvariantWeakW22T.data (I e) μ (halfSpaceBasis e) u.1).hessian_mem.aestronglyMeasurable.restrict
  have heq (i j : Fin 2) : weakLpTerm
      (fun p ↦ r.hessian p
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) i p)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace (I e) (M := M)) c) (halfSpaceBasis e) j p))
      ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) =
      weakLpTerm
        (fun p ↦ r.hessian p (chartFrameFib (I e) c p (halfSpaceBasis e i))
          (chartFrameFib (I e) c p (halfSpaceBasis e j)))
        ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) := by
    unfold weakLpTerm
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hpD
    simp_rw [← chartFrameFib_basis_eq_frame (I e) (halfSpaceBasis e) c p (hDsExt hpD)]
  simp only [Fin.sum_univ_two] at hp ⊢
  rw [heq 0 0, heq 0 1, heq 1 0, heq 1 1] at hp
  have hc := add_le_add (add_le_add (h00 u) (h01 u)) (add_le_add (h10 u) (h11 u))
  apply hp.trans
  apply (mul_le_mul_of_nonneg_left hc hB).trans
  have hs00 : 0 ≤ ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 0 0
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  have hs01 : 0 ≤ ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 0 1
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  have hs10 : 0 ≤ ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 1 0
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  have hs11 : 0 ≤ ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 1 1
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  have hf0 : 0 ≤ ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 0
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  have hf1 : 0 ≤ ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      P.compact_buffer (by simpa only [← hPc] using P.buffer_subset) P.cutoff P.smooth_cutoff z 1
      (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
        (C.fullAtlas (I e)) u)‖ := norm_nonneg _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  exact weighted_four_le hA00 hA01 hA10 hA11 hs00 hs01 hs10 hs11

/-- On a compact boundary plateau, the complete physical W22 graph seminorm is controlled by
the reflected value, four second, and two first readings of the localized full-chart jet. -/
theorem exists_w22_term_le (n : ℕ) (P : Patch (M := M) (I e))
    (hPc : P.centre = C.centres n) {D : Set M} (hD : IsCompact D)
    (hDr : D ⊆ P.region) (z : E) (hz : z ∈ frontier (range (I e))) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE,
      weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm
          (invariantGradientNorm (I e) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
        weakLpTerm
          (invariantHessianNorm (I e) hE
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
          ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D) ≤
        A * (‖FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖ +
          (∑ i : Fin 2, ∑ j : Fin 2,
            ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z i j
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖) +
          ∑ i : Fin 2,
            ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
              P.compact_buffer (by simpa only [← hPc] using P.buffer_subset)
              P.cutoff P.smooth_cutoff z i
              (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
                (C.fullAtlas (I e)) u)‖) := by
  obtain ⟨Av, hAv, hv⟩ := exists_value_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz
  obtain ⟨Ag, hAg, hg⟩ := exists_gradient_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz
  obtain ⟨Ah, hAh, hh⟩ := exists_hessian_term_le e μ C F rho δ hE hrho hpos
    n P hPc hD hDr z hz
  refine ⟨Av + Ag + Ah, add_nonneg (add_nonneg hAv hAg) hAh, fun u ↦ ?_⟩
  simp only [Fin.sum_univ_two] at hh ⊢
  have hc := add_le_add (add_le_add (hv u) (hg u)) (hh u)
  apply hc.trans
  apply weighted_three_le hAv hAg hAh
  · exact norm_nonneg _
  · positivity
  · positivity

end SteklovLean.FullChartBoundaryPhysicalEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_value_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_value_term_le

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_second_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_second_term_le

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_gradient_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_gradient_term_le

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_hessian_frame_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_hessian_frame_term_le

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_hessian_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_hessian_term_le

/-- info: 'SteklovLean.FullChartBoundaryPhysicalEstimate.exists_w22_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPhysicalEstimate.exists_w22_term_le

end AxiomCheck
