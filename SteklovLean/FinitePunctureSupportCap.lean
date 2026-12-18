module

public import SteklovLean.FinitePunctureGlobalMetric
public import SteklovLean.FinitePunctureHausdorff

@[expose] public section

/-!
# Closed support caps in a Hausdorff puncture filling

The support of an end cutoff includes the new centre and stays in a disk
strictly smaller than the filled chart.  We map that compact support into the
filling.  In a Hausdorff filling its image is closed, providing the open
core neighbourhood on which the global metric is unchanged.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureSupportCap

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureCutoffFamily FinitePunctureGlobalMetric
  FinitePunctureHausdorff

variable {M J : Type*} [TopologicalSpace M]

/-- The compact support, regarded as a subtype of the full end disk. -/
def supportToDisk
    (R r ρ : ℝ) {μ : ℂ → ℝ} (data : EndPatchData μ R r ρ) :
    {z : ℂ // z ∈ tsupport data.χ} → Disk (fun _ : Unit ↦ R) () :=
  fun z ↦ ⟨z, (data.tsupport_subset z.property).trans
    data.support_radius_lt⟩

theorem continuous_supportToDisk
    (R r ρ : ℝ) {μ : ℂ → ℝ} (data : EndPatchData μ R r ρ) :
    Continuous (supportToDisk R r ρ data) :=
  continuous_subtype_val.subtype_mk _

/-- The compact cutoff support, now including the filled puncture point. -/
def filledSupportMap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    {z : ℂ // z ∈ tsupport (data l).χ} → Filling (M := M) (J := J) :=
  fun z ↦ filledChartInverse p l z

theorem continuous_filledSupportMap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous (filledSupportMap p R r ρ data l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have htoDisk : Continuous
      (fun z : {z : ℂ // z ∈ tsupport (data l).χ} ↦
        (⟨z, (data l).tsupport_subset z.property |>.trans
          (data l).support_radius_lt⟩ : Disk R l)) :=
    continuous_subtype_val.subtype_mk _
  exact (continuous_filledChartInverse p R hR l).comp htoDisk

/-- The cutoff support has compact image in the filled surface. -/
theorem isCompact_range_filledSupportMap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (range (filledSupportMap p R r ρ data l)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : CompactSpace {z : ℂ // z ∈ tsupport (data l).χ} :=
    isCompact_iff_compactSpace.mp (data l).compactSupport_χ
  exact isCompact_range (continuous_filledSupportMap p R r ρ hR data l)

/-- In a Hausdorff filling, each compact support cap is closed. -/
theorem isClosed_range_filledSupportMap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J)
    (hT2 : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R; T2Space (Filling (M := M) (J := J))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsClosed (range (filledSupportMap p R r ρ data l)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := hT2
  exact (isCompact_range_filledSupportMap p R r ρ hR data l).isClosed

/-- Each cutoff cap is closed under the geometric end-at-infinity
hypothesis, with Hausdorffness of the filling now derived rather than
assumed. -/
theorem isClosed_range_filledSupportMap_of_puncturesLieAtInfinity
    [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsClosed (range (filledSupportMap p R r ρ data l)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) :=
    t2Space_filling p R hR htarget hdisjoint hinfinity
  exact (isCompact_range_filledSupportMap p R r ρ hR data l).isClosed

/-- The new puncture belongs to its cutoff support cap. -/
theorem puncture_mem_range_filledSupportMap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    puncture l ∈ range (filledSupportMap p R r ρ data l) := by
  refine ⟨⟨0, (data l).zero_mem_tsupport⟩, ?_⟩
  simp [filledSupportMap]

/-- A support cap lies inside the corresponding filled end chart. -/
theorem range_filledSupportMap_subset_filledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    range (filledSupportMap p R r ρ data l) ⊆
      (FinitePunctureOpenCharts.filledChart
        p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rintro x ⟨z, rfl⟩
  rw [FinitePunctureOpenCharts.filledChart_source]
  let w : Disk R l :=
    ⟨z, (data l).tsupport_subset z.property |>.trans
      (data l).support_radius_lt⟩
  exact ⟨w, by rfl⟩

/-- On the old surface, membership in a filled support cap is exactly the
active-end predicate used by the global tensor. -/
theorem ofOriginal_mem_range_filledSupportMap_iff
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J) (q : M) :
    ofOriginal q ∈ range (filledSupportMap p R r ρ data l) ↔
      IsActiveEnd p data q l := by
  constructor
  · rintro ⟨z, hz⟩
    have hz0 : (z : ℂ) ≠ 0 := by
      intro hzero
      have : puncture l = ofOriginal q := by
        simpa [filledSupportMap, hzero] using hz
      exact ofOriginal_ne_puncture q l this.symm
    have hzBallR : (z : ℂ) ∈ ball 0 (R l) :=
      ((data l).tsupport_subset z.property).trans (data l).support_radius_lt
    have hzTarget : (z : ℂ) ∈ (p l).target := by
      rw [htarget l]
      exact ⟨hzBallR, by simpa using hz0⟩
    have heq : (p l).symm z = q := by
      apply ofOriginal_injective
      simpa [filledSupportMap, filledChartInverse, hz0] using hz
    have hqSource : q ∈ (p l).source := by
      rw [← heq]
      exact (p l).symm.map_source hzTarget
    refine ⟨hqSource, ?_⟩
    rw [← heq, (p l).right_inv hzTarget]
    exact z.property
  · intro hactive
    have hzTarget : p l q ∈ (p l).target := (p l).map_source hactive.1
    have hz0 : p l q ≠ 0 := by
      rw [htarget l] at hzTarget
      simpa using hzTarget.2
    refine ⟨⟨p l q, hactive.2⟩, ?_⟩
    simp [filledSupportMap, filledChartInverse, hz0, (p l).left_inv hactive.1]

/-- Union of the compact regions where some end cutoff can modify the old
metric, together with all new puncture points. -/
def totalSupportCap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    Set (Filling (M := M) (J := J)) :=
  ⋃ l, range (filledSupportMap p R r ρ data l)

/-- Every point outside the total cap is an old point: each added puncture
belongs to its own cap. -/
theorem exists_eq_ofOriginal_of_notMem_totalSupportCap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (x : Filling (M := M) (J := J))
    (hx : x ∉ totalSupportCap p R r ρ data) :
    ∃ q : M, x = ofOriginal q := by
  cases x with
  | inl q => exact ⟨q, rfl⟩
  | inr l =>
      exfalso
      apply hx
      apply mem_iUnion.2
      exact ⟨l, puncture_mem_range_filledSupportMap p R r ρ data l⟩

theorem isCompact_totalSupportCap [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (totalSupportCap p R r ρ data) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact isCompact_iUnion fun l ↦
    isCompact_range_filledSupportMap p R r ρ hR data l

theorem isClosed_totalSupportCap [Fintype J]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l) {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hT2 : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R; T2Space (Filling (M := M) (J := J))) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsClosed (totalSupportCap p R r ρ data) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := hT2
  exact (isCompact_totalSupportCap p R r ρ hR data).isClosed

/-- The total finite cutoff cap is closed directly from the standing
end-at-infinity geometry. -/
theorem isClosed_totalSupportCap_of_puncturesLieAtInfinity
    [Fintype J] [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsClosed (totalSupportCap p R r ρ data) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) :=
    t2Space_filling p R hR htarget hdisjoint hinfinity
  exact (isCompact_totalSupportCap p R r ρ hR data).isClosed

/-- Outside the closed support cap the assembled tensor is literally the
transported original metric. -/
theorem globalPatchedInner_eq_transported_of_notMem_totalSupportCap
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      FinitePunctureGlobalMetric.Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M)
    (hq : letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
      ofOriginal q ∉ totalSupportCap p R r ρ data) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
        p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) =
      FinitePunctureMetricTransport.transportedOriginalInner
        p R hR htarget hdisjoint hp hpInv g q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
      p R hR htarget hdisjoint
  apply globalPatchedInner_ofOriginal_of_no_active
  rintro ⟨l, hl⟩
  apply hq
  apply mem_iUnion.2
  exact ⟨l, (ofOriginal_mem_range_filledSupportMap_iff
    p R r ρ htarget data l q).2 hl⟩

end SteklovLean.FinitePunctureSupportCap

section AxiomCheck

open SteklovLean.FinitePunctureSupportCap

/-- info: 'SteklovLean.FinitePunctureSupportCap.isClosed_range_filledSupportMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_range_filledSupportMap

/-- info: 'SteklovLean.FinitePunctureSupportCap.isClosed_totalSupportCap_of_puncturesLieAtInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_totalSupportCap_of_puncturesLieAtInfinity

end AxiomCheck
