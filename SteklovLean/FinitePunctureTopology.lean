module

public import SteklovLean.FinitePunctureValueGluing
public import Mathlib.Topology.Maps.Basic

@[expose] public section

/-!
# The final topology for filling finitely many punctures

The filled carrier is covered by the original surface and one full disk for
each end.  We equip it with the topology coinduced by this surjective cover.
The resulting quotient-map theorem gives the exact continuity criterion
needed for gluing: a map out of the filling is continuous precisely when its
original-surface reading and every filled-disk reading are continuous.
-/

noncomputable section

set_option linter.style.haveILetI false

open Metric Set Topology

namespace SteklovLean.FinitePunctureTopology

open FinitePunctureValueGluing

variable {M J X : Type*} [TopologicalSpace M]

/-- The open disk used as the domain of filled chart `l`. -/
abbrev Disk (R : J → ℝ) (l : J) := ball (0 : ℂ) (R l)

/-- Disjoint-union cover by the original surface and all filled disks. -/
abbrev ChartCover (R : J → ℝ) := M ⊕ (Σ l : J, Disk R l)

/-- The cover map identifies a nonzero disk point with its old chart inverse
and sends the centre to the new puncture point. -/
def chartCoverMap (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) :
    ChartCover (M := M) R → Filling (M := M) (J := J)
  | Sum.inl q => ofOriginal q
  | Sum.inr z => filledChartInverse p z.1 z.2

/-- The `l`-th full disk as a map into the filled carrier. -/
def filledDiskMap (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (l : J) :
    Disk R l → Filling (M := M) (J := J) :=
  fun z ↦ filledChartInverse p l z

/-- The actual final topology determined by the old surface and the filled
disk charts. -/
@[instance_reducible] def fillingTopology
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) :
    TopologicalSpace (Filling (M := M) (J := J)) :=
  TopologicalSpace.coinduced (chartCoverMap p R) inferInstance

theorem chartCoverMap_surjective
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) : Function.Surjective (chartCoverMap p R) := by
  intro x
  cases x with
  | inl q => exact ⟨Sum.inl q, rfl⟩
  | inr l =>
      let z : Disk R l := ⟨0, by simpa [mem_ball] using hR l⟩
      refine ⟨Sum.inr ⟨l, z⟩, ?_⟩
      simp [chartCoverMap, z, filledChartInverse, puncture]

/-- The defining cover is a quotient map, not merely continuous. -/
theorem chartCoverMap_isQuotientMap
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsQuotientMap (chartCoverMap p R) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  refine ⟨⟨rfl⟩, chartCoverMap_surjective p R hR⟩

/-- The original surface maps continuously into the final topology. -/
theorem continuous_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact (chartCoverMap_isQuotientMap p R hR).continuous.comp continuous_inl

/-- Every full-disk inverse chart is continuous into the final topology. -/
theorem continuous_filledChartInverse
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous (filledDiskMap p R l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hcover := (chartCoverMap_isQuotientMap p R hR).continuous
  exact hcover.comp (continuous_inr.comp continuous_sigmaMk)

private theorem isOpen_chartCover_preimage_ofOriginal_image
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    {U : Set M} (hU : IsOpen U) :
    IsOpen (chartCoverMap p R ⁻¹' (ofOriginal '' U)) := by
  rw [isOpen_sum_iff]
  constructor
  · have heq : Sum.inl ⁻¹' (chartCoverMap p R ⁻¹' (ofOriginal '' U)) = U := by
      ext q
      simp [chartCoverMap, ofOriginal]
    rw [heq]
    exact hU
  · rw [isOpen_sigma_iff]
    intro l
    have hopen : IsOpen ((p l).target ∩ (p l).symm ⁻¹' U) :=
      (p l).symm.isOpen_inter_preimage hU
    have hsub : IsOpen (Subtype.val ⁻¹'
        ((p l).target ∩ (p l).symm ⁻¹' U) : Set (Disk R l)) :=
      hopen.preimage continuous_subtype_val
    convert hsub using 1
    ext z
    by_cases hz0 : (z : ℂ) = 0
    · simp [chartCoverMap, filledChartInverse, puncture, ofOriginal, hz0,
        htarget l]
    · have hzball : (z : ℂ) ∈ ball 0 (R l) := z.property
      simp [chartCoverMap, filledChartInverse, ofOriginal, hz0, htarget l]

/-- The original surface is an open subspace of the filled topology. -/
theorem isOpenMap_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsOpenMap (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro U hU
  apply (chartCoverMap_isQuotientMap p R hR).isCoinducing.isOpen_preimage.mp
  exact isOpen_chartCover_preimage_ofOriginal_image p R htarget hU

/-- Consequently the old surface embeds as an open subspace of the actual
filled topology. -/
theorem isOpenEmbedding_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsOpenEmbedding (ofOriginal : M → Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_ofOriginal p R hR) ofOriginal_injective
    (isOpenMap_ofOriginal p R hR htarget)

/-- Universal continuity criterion for the filled topology. -/
theorem continuous_iff
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) [TopologicalSpace X]
    (f : Filling (M := M) (J := J) → X) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous f ↔
      Continuous (f ∘ (ofOriginal : M → Filling (M := M) (J := J))) ∧
      ∀ l, Continuous (fun z : Disk R l ↦ f (filledChartInverse p l z)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [(chartCoverMap_isQuotientMap p R hR).continuous_iff, continuous_sum_dom,
    continuous_sigma_iff]
  simp only [Function.comp_def, chartCoverMap]

end SteklovLean.FinitePunctureTopology

section AxiomCheck

open SteklovLean.FinitePunctureTopology

/-- info: 'SteklovLean.FinitePunctureTopology.chartCoverMap_isQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartCoverMap_isQuotientMap

/-- info: 'SteklovLean.FinitePunctureTopology.continuous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureTopology.continuous_iff

/-- info: 'SteklovLean.FinitePunctureTopology.isOpenEmbedding_ofOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpenEmbedding_ofOriginal

end AxiomCheck
