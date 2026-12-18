module

public import SteklovLean.FinitePunctureTopology

@[expose] public section

/-!
# Open filled-disk charts

When the genuine end-chart sources are pairwise disjoint, every full disk in
the finite puncture filling is an open embedded chart.  This upgrades the
quotient-topology construction from a gluing scaffold to the local
topological atlas required at the added points.
-/

noncomputable section

set_option linter.style.haveILetI false

open Metric Set Topology

namespace SteklovLean.FinitePunctureOpenCharts

open FinitePunctureValueGluing FinitePunctureTopology

variable {M J : Type*} [TopologicalSpace M]

private theorem old_preimage_eq
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J)
    (V : Set (Disk R l)) :
    Sum.inl ⁻¹' (chartCoverMap p R ⁻¹' (filledDiskMap p R l '' V)) =
      (p l).symm '' ((Subtype.val '' V) \ {0}) := by
  ext q
  constructor
  · rintro ⟨z, hzV, hzq⟩
    by_cases hz0 : (z : ℂ) = 0
    · simp [filledDiskMap, chartCoverMap, filledChartInverse, puncture,
        ofOriginal, hz0] at hzq
    · refine ⟨(z : ℂ), ⟨⟨z, hzV, rfl⟩, by simpa using hz0⟩, ?_⟩
      simpa [filledDiskMap, chartCoverMap, filledChartInverse, ofOriginal,
        hz0] using hzq
  · rintro ⟨z, ⟨⟨w, hwV, hwz⟩, hz0⟩, hq⟩
    subst z
    refine ⟨w, hwV, ?_⟩
    subst q
    have hw0 : (w : ℂ) ≠ 0 := by simpa using hz0
    simp [filledDiskMap, chartCoverMap, filledChartInverse, ofOriginal, hw0]

private theorem old_preimage_isOpen
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J)
    (htarget : (p l).target = ball (0 : ℂ) (R l) \ {0})
    {V : Set (Disk R l)} (hV : IsOpen V) :
    IsOpen (Sum.inl ⁻¹' (chartCoverMap p R ⁻¹' (filledDiskMap p R l '' V))) := by
  rw [old_preimage_eq p R l V]
  have hval : IsOpen (Subtype.val '' V : Set ℂ) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap V hV
  have hopen : IsOpen ((Subtype.val '' V : Set ℂ) \ {0}) :=
    hval.sdiff isClosed_singleton
  have hsub : (Subtype.val '' V : Set ℂ) \ {0} ⊆ (p l).target := by
    rw [htarget]
    rintro z ⟨⟨w, -, rfl⟩, hz0⟩
    exact ⟨w.property, hz0⟩
  exact (p l).isOpen_image_symm_of_subset_target hopen hsub

private theorem same_disk_preimage_eq
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J)
    (htarget : (p l).target = ball (0 : ℂ) (R l) \ {0})
    (V : Set (Disk R l)) :
    Sigma.mk l ⁻¹' (Sum.inr ⁻¹'
      (chartCoverMap p R ⁻¹' (filledDiskMap p R l '' V))) = V := by
  ext z
  constructor
  · rintro ⟨w, hwV, hzw⟩
    have heq : filledChartInverse p l w = filledChartInverse p l z := by
      simpa [chartCoverMap, filledDiskMap] using hzw
    have hv := filledChartInverse_injOn p R l htarget w.property z.property heq
    have hwz : w = z := Subtype.ext hv
    simpa [hwz] using hwV
  · intro hzV
    exact ⟨z, hzV, by simp [chartCoverMap, filledDiskMap]⟩

private theorem other_disk_preimage_eq_empty
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) {l k : J}
    (hlk : l ≠ k)
    (htarget : ∀ j, (p j).target = ball (0 : ℂ) (R j) \ {0})
    (hdisjoint : Disjoint (p l).source (p k).source)
    (V : Set (Disk R l)) :
    Sigma.mk k ⁻¹' (Sum.inr ⁻¹'
      (chartCoverMap p R ⁻¹' (filledDiskMap p R l '' V))) = ∅ := by
  ext z
  constructor
  · rintro ⟨w, hwV, hEq⟩
    exfalso
    have heq : filledChartInverse p l w = filledChartInverse p k z := by
      simpa [chartCoverMap, filledDiskMap] using hEq
    by_cases hw0 : (w : ℂ) = 0
    · by_cases hz0 : (z : ℂ) = 0
      · have : l = k := by
          simpa [filledChartInverse, puncture, hw0, hz0] using heq
        exact hlk this
      · simp [filledChartInverse, puncture, ofOriginal, hw0, hz0] at heq
    · by_cases hz0 : (z : ℂ) = 0
      · simp [filledChartInverse, puncture, ofOriginal, hw0, hz0] at heq
      · have hval : (p l).symm (w : ℂ) = (p k).symm (z : ℂ) := by
          have hinl : (Sum.inl ((p l).symm (w : ℂ)) : M ⊕ J) =
              Sum.inl ((p k).symm (z : ℂ)) := by
            simpa [filledChartInverse, ofOriginal, hw0, hz0] using heq
          exact Sum.inl.inj hinl
        have hwTarget : (w : ℂ) ∈ (p l).target := by
          rw [htarget l]
          exact ⟨w.property, by simpa using hw0⟩
        have hzTarget : (z : ℂ) ∈ (p k).target := by
          rw [htarget k]
          exact ⟨z.property, by simpa using hz0⟩
        have hwSource : (p l).symm (w : ℂ) ∈ (p l).source := by
          simpa using (p l).symm.map_source hwTarget
        have hzSource : (p k).symm (z : ℂ) ∈ (p k).source := by
          simpa using (p k).symm.map_source hzTarget
        exact Set.disjoint_left.1 hdisjoint hwSource (hval ▸ hzSource)
  · simp

/-- Under pairwise disjointness of the physical end neighborhoods, the image
of every open subset of a filled disk is open in the final topology. -/
theorem isOpenMap_filledDiskMap
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsOpenMap (filledDiskMap p R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro V hV
  apply (chartCoverMap_isQuotientMap p R hR).isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · exact old_preimage_isOpen p R l (htarget l) hV
  · rw [isOpen_sigma_iff]
    intro k
    by_cases hlk : l = k
    · subst k
      rw [same_disk_preimage_eq p R l (htarget l) V]
      exact hV
    · rw [other_disk_preimage_eq_empty p R hlk htarget (hdisjoint hlk) V]
      exact isOpen_empty

/-- Every filled disk is an actual open topological chart. -/
theorem isOpenEmbedding_filledDiskMap
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsOpenEmbedding (filledDiskMap p R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_filledChartInverse p R hR l
  · intro z w hzw
    apply Subtype.ext
    exact filledChartInverse_injOn p R l (htarget l) z.property w.property hzw
  · exact isOpenMap_filledDiskMap p R hR htarget hdisjoint l

/-- The explicit filled puncture chart, obtained by lifting the ordinary
inclusion of the open disk into `ℂ` along the filled-disk open embedding. -/
def filledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    OpenPartialHomeomorph (Filling (M := M) (J := J)) ℂ := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let s : TopologicalSpace.Opens ℂ := ⟨ball 0 (R l), Metric.isOpen_ball⟩
  have hs : Nonempty s := ⟨⟨0, by simpa [s, mem_ball] using hR l⟩⟩
  exact (s.openPartialHomeomorphSubtypeCoe hs).lift_openEmbedding
    (isOpenEmbedding_filledDiskMap p R hR htarget hdisjoint l)

@[simp] theorem filledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (filledChart p R hR htarget hdisjoint l).source =
      Set.range (filledDiskMap p R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  simp [filledChart, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe]

@[simp] theorem filledChart_target
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (filledChart p R hR htarget hdisjoint l).target = ball (0 : ℂ) (R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  simp [filledChart, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe]
  ext z
  simp

@[simp] theorem filledChart_symm_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (R l)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (filledChart p R hR htarget hdisjoint l).symm z =
      filledChartInverse p l z := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  simp only [filledChart, OpenPartialHomeomorph.lift_openEmbedding_symm,
    Function.comp_apply]
  let s : TopologicalSpace.Opens ℂ := ⟨ball 0 (R l), Metric.isOpen_ball⟩
  have hs : Nonempty s := ⟨⟨0, by simpa [s, mem_ball] using hR l⟩⟩
  let e := s.openPartialHomeomorphSubtypeCoe hs
  have hzTarget : z ∈ e.target := by
    simpa [e, s] using hz
  have hval : ((e.symm z : s) : ℂ) = z := by
    simpa [e] using e.right_inv hzTarget
  simp [e, s, filledDiskMap, hval]

@[simp] theorem filledChart_symm_zero
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (filledChart p R hR htarget hdisjoint l).symm 0 = puncture l := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hz : (0 : ℂ) ∈ ball 0 (R l) := by
    simpa [mem_ball] using hR l
  rw [filledChart_symm_apply p R hR htarget hdisjoint l hz,
    filledChartInverse_zero]

theorem filledChart_symm_ne_zero
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (R l)) (hz0 : z ≠ 0) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (filledChart p R hR htarget hdisjoint l).symm z =
      ofOriginal ((p l).symm z) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [filledChart_symm_apply p R hR htarget hdisjoint l hz,
    filledChartInverse_of_ne p l hz0]

@[simp] theorem filledChart_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    filledChart p R hR htarget hdisjoint l (puncture l) = 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hz : (0 : ℂ) ∈ (filledChart p R hR htarget hdisjoint l).target := by
    rw [filledChart_target]
    simpa [mem_ball] using hR l
  have hr := (filledChart p R hR htarget hdisjoint l).right_inv hz
  simpa using hr

/-- On the original end the filled chart is literally the supplied puncture
chart.  Hence no new transition map is inserted away from the added centre. -/
theorem filledChart_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) {q : M} (hq : q ∈ (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    filledChart p R hR htarget hdisjoint l (ofOriginal q) = p l q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hzTarget : p l q ∈ (p l).target := (p l).map_source hq
  have hzBall : p l q ∈ ball (0 : ℂ) (R l) := by
    rw [htarget l] at hzTarget
    exact hzTarget.1
  have hz0 : p l q ≠ 0 := by
    rw [htarget l] at hzTarget
    simpa using hzTarget.2
  have hsymm : (filledChart p R hR htarget hdisjoint l).symm (p l q) =
      ofOriginal q := by
    rw [filledChart_symm_ne_zero p R hR htarget hdisjoint l hzBall hz0]
    rw [(p l).left_inv hq]
  have hr := (filledChart p R hR htarget hdisjoint l).right_inv (by
    rw [filledChart_target]
    exact hzBall)
  rwa [hsymm] at hr

/-- The filled disk consists exactly of the old end-chart source together
with its one new labelled centre. -/
theorem range_filledDiskMap_eq
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (l : J) :
    Set.range (filledDiskMap p R l) =
      {puncture l} ∪ ofOriginal '' (p l).source := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz0 : (z : ℂ) = 0
    · left
      simp [filledDiskMap, filledChartInverse, hz0]
    · right
      have hzTarget : (z : ℂ) ∈ (p l).target := by
        rw [htarget l]
        exact ⟨z.property, by simpa using hz0⟩
      refine ⟨(p l).symm z, ?_, ?_⟩
      · simpa using (p l).symm.map_source hzTarget
      · simp [filledDiskMap, filledChartInverse, hz0]
  · intro hx
    rcases hx with hx | ⟨q, hq, rfl⟩
    · have hx' : x = puncture l := by simpa using hx
      subst x
      let z : Disk R l := ⟨0, by simpa [mem_ball] using hR l⟩
      exact ⟨z, by simp [z, filledDiskMap, filledChartInverse]⟩
    · have hzTarget : p l q ∈ (p l).target := (p l).map_source hq
      have hzBall : p l q ∈ ball (0 : ℂ) (R l) := by
        rw [htarget l] at hzTarget
        exact hzTarget.1
      have hz0 : p l q ≠ 0 := by
        rw [htarget l] at hzTarget
        simpa using hzTarget.2
      let z : Disk R l := ⟨p l q, hzBall⟩
      refine ⟨z, ?_⟩
      simp [z, filledDiskMap, filledChartInverse, hz0, (p l).left_inv hq]

/-- The old open surface together with the filled charts covers every point
of the finite filling. -/
theorem original_or_mem_filledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (x : Filling (M := M) (J := J)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    x ∈ Set.range (ofOriginal : M → Filling (M := M) (J := J)) ∨
      ∃ l, x ∈ (filledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  cases x with
  | inl q => exact Or.inl ⟨q, rfl⟩
  | inr l =>
      right
      refine ⟨l, ?_⟩
      rw [filledChart_source, range_filledDiskMap_eq p R hR htarget l]
      exact Or.inl (by simp [puncture])

/-- Distinct filled end charts are disjoint when the original end
neighborhoods are disjoint.  Hence there are no new disk-to-disk transition
maps to check. -/
theorem disjoint_filledChart_sources
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {l k : J} (hlk : l ≠ k) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Disjoint (filledChart p R hR htarget hdisjoint l).source
      (filledChart p R hR htarget hdisjoint k).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [filledChart_source, filledChart_source,
    range_filledDiskMap_eq p R hR htarget l,
    range_filledDiskMap_eq p R hR htarget k]
  apply Set.disjoint_left.2
  intro x hxL hxK
  rcases hxL with hxLp | ⟨q, hqL, hxLq⟩
  · have hx : x = puncture l := by simpa using hxLp
    subst x
    rcases hxK with hxKp | ⟨q, hqK, hqeq⟩
    · have : l = k := by simpa [puncture] using hxKp
      exact hlk this
    · simp [puncture, ofOriginal] at hqeq
  · subst x
    rcases hxK with hxKp | ⟨r, hrK, hqr⟩
    · simp [puncture, ofOriginal] at hxKp
    · have hqr' : q = r := ofOriginal_injective hqr.symm
      subst r
      exact Set.disjoint_left.1 (hdisjoint hlk) hqL hrK

end SteklovLean.FinitePunctureOpenCharts

section AxiomCheck

open SteklovLean.FinitePunctureOpenCharts

/-- info: 'SteklovLean.FinitePunctureOpenCharts.isOpenEmbedding_filledDiskMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpenEmbedding_filledDiskMap

/-- info: 'SteklovLean.FinitePunctureOpenCharts.filledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filledChart

end AxiomCheck
