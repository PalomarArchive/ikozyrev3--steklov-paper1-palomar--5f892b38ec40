module

public import SteklovLean.FinitePunctureOpenCharts
public import Mathlib.Geometry.Manifold.HasGroupoid

@[expose] public section

/-!
# Charted-space assembly for a finite puncture filling

The original atlas is transported through the proved open embedding
`M → M ⊕ J`.  One supplied chart at each new puncture then completes an atlas
on the filled carrier.  A separate theorem reduces smoothness of this atlas to
the three genuine transition families: old/new, new/old and new/new.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology
open Manifold

namespace SteklovLean.FinitePunctureChartedSpace

open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {H M J : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [Nonempty H] [ChartedSpace H M]

/-- A local homeomorphism of a model with corners belongs to its `C^n`
groupoid once both directions are manifold-`C^n` on their exact domains. -/
theorem mem_contDiffGroupoid_of_contMDiffOn
    {𝕜 E H' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H']
    (I : ModelWithCorners 𝕜 E H') {n : WithTop ℕ∞}
    (e : OpenPartialHomeomorph H' H')
    (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) :
    e ∈ contDiffGroupoid n I := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  constructor
  · change ContDiffOn 𝕜 n (I ∘ e ∘ I.symm)
      (I.symm ⁻¹' e.source ∩ range I)
    rw [← contMDiffOn_iff_contDiffOn]
    exact I.contMDiff.comp_contMDiffOn
      (he.comp (I.contMDiffOn_symm.mono inter_subset_right) inter_subset_left)
  · change ContDiffOn 𝕜 n (I ∘ e.symm ∘ I.symm)
      (I.symm ⁻¹' e.target ∩ range I)
    rw [← contMDiffOn_iff_contDiffOn]
    exact I.contMDiff.comp_contMDiffOn
      (he'.comp (I.contMDiffOn_symm.mono inter_subset_right) inter_subset_left)

/-- Convert the explicit complex filled chart into the ambient model `H`.
The model chart only has to contain the relevant complex disk in its source. -/
def modeledFilledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (modelChart : J → OpenPartialHomeomorph ℂ H) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    OpenPartialHomeomorph (Filling (M := M) (J := J)) H := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact (filledChart p R hR htarget hdisjoint l).trans (modelChart l)

theorem puncture_mem_modeledFilledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (modelChart : J → OpenPartialHomeomorph ℂ H)
    (hmodel : ∀ l, ball (0 : ℂ) (R l) ⊆ (modelChart l).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    puncture l ∈
      (modeledFilledChart p R hR htarget hdisjoint modelChart l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [modeledFilledChart, OpenPartialHomeomorph.trans_source]
  have hzTarget : (0 : ℂ) ∈
      (filledChart p R hR htarget hdisjoint l).target := by
    rw [filledChart_target]
    simpa [mem_ball] using hR l
  have hpSource : (puncture l : Filling (M := M) (J := J)) ∈
      (filledChart p R hR htarget hdisjoint l).source := by
    have := (filledChart p R hR htarget hdisjoint l).symm.map_source hzTarget
    simpa using this
  refine ⟨hpSource, ?_⟩
  change filledChart p R hR htarget hdisjoint l (puncture l) ∈
    (modelChart l).source
  rw [filledChart_puncture p R hR htarget hdisjoint l]
  exact hmodel l (by simpa [mem_ball] using hR l)

@[simp] theorem modeledFilledChart_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (modelChart : J → OpenPartialHomeomorph ℂ H) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    modeledFilledChart p R hR htarget hdisjoint modelChart l (puncture l) =
      modelChart l 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  simp [modeledFilledChart, OpenPartialHomeomorph.trans_apply,
    filledChart_puncture]

/-- Transport an old chart through the open embedding of the original surface
into its finite puncture filling. -/
def liftedOriginalChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (e : OpenPartialHomeomorph M H) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    OpenPartialHomeomorph (Filling (M := M) (J := J)) H := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact e.lift_openEmbedding (isOpenEmbedding_ofOriginal p R hR htarget)

/-- Atlas obtained from all old charts and one chosen chart around every new
puncture. -/
@[instance_reducible] def fillingChartedSpace
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (newChart : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      J → OpenPartialHomeomorph (Filling (M := M) (J := J)) H)
    (hnew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, puncture l ∈ (newChart l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ChartedSpace H (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let oldEmbedding := isOpenEmbedding_ofOriginal p R hR htarget
  exact
    { atlas :=
        (fun e ↦ e.lift_openEmbedding oldEmbedding) '' atlas H M ∪
          Set.range newChart
      chartAt := fun x ↦ match x with
        | Sum.inl q => (chartAt H q).lift_openEmbedding oldEmbedding
        | Sum.inr l => newChart l
      mem_chart_source := by
        intro x
        cases x with
        | inl q =>
            rw [OpenPartialHomeomorph.lift_openEmbedding_source]
            exact ⟨q, mem_chart_source H q, rfl⟩
        | inr l => exact hnew l
      chart_mem_atlas := by
        intro x
        cases x with
        | inl q =>
            left
            exact ⟨chartAt H q, chart_mem_atlas H q, rfl⟩
        | inr l =>
            right
            exact ⟨l, rfl⟩ }

theorem fillingChartedSpace_chartAt_ofOriginal
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (newChart : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      J → OpenPartialHomeomorph (Filling (M := M) (J := J)) H)
    (hnew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, puncture l ∈ (newChart l).source)
    (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace H (Filling (M := M) (J := J)) :=
      fillingChartedSpace p R hR htarget newChart hnew
    chartAt H (ofOriginal q : Filling (M := M) (J := J)) =
      liftedOriginalChart p R hR htarget (chartAt H q) :=
  rfl

theorem fillingChartedSpace_chartAt_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (newChart : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      J → OpenPartialHomeomorph (Filling (M := M) (J := J)) H)
    (hnew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, puncture l ∈ (newChart l).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace H (Filling (M := M) (J := J)) :=
      fillingChartedSpace p R hR htarget newChart hnew
    chartAt H (puncture l : Filling (M := M) (J := J)) = newChart l :=
  rfl

/-- Smooth/groupoid compatibility of the assembled atlas reduces exactly to
the transition maps involving a new puncture chart.  Old-old compatibility is
inherited from the original charted space. -/
theorem fillingHasGroupoid
    (G : StructureGroupoid H) [HasGroupoid M G]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (newChart : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      J → OpenPartialHomeomorph (Filling (M := M) (J := J)) H)
    (hnew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, puncture l ∈ (newChart l).source)
    (hOldNew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ e ∈ atlas H M, ∀ l,
        (liftedOriginalChart p R hR htarget e).symm ≫ₕ newChart l ∈ G)
    (hNewOld : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, ∀ e ∈ atlas H M,
        (newChart l).symm ≫ₕ liftedOriginalChart p R hR htarget e ∈ G)
    (hNewNew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l k, (newChart l).symm ≫ₕ newChart k ∈ G) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace H (Filling (M := M) (J := J)) :=
      fillingChartedSpace p R hR htarget newChart hnew
    HasGroupoid (Filling (M := M) (J := J)) G := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let oldEmbedding := isOpenEmbedding_ofOriginal p R hR htarget
  letI : ChartedSpace H (Filling (M := M) (J := J)) :=
    fillingChartedSpace p R hR htarget newChart hnew
  constructor
  intro e e' he he'
  rcases he with ⟨eOld, heOld, rfl⟩ | ⟨l, rfl⟩
  · rcases he' with ⟨eOld', heOld', rfl⟩ | ⟨l, rfl⟩
    · rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact G.compatible heOld heOld'
    · exact hOldNew eOld heOld l
  · rcases he' with ⟨eOld, heOld, rfl⟩ | ⟨k, rfl⟩
    · exact hNewOld l eOld heOld
    · exact hNewNew l k

end SteklovLean.FinitePunctureChartedSpace

section AxiomCheck

open SteklovLean.FinitePunctureChartedSpace

/-- info: 'SteklovLean.FinitePunctureChartedSpace.mem_contDiffGroupoid_of_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_contDiffGroupoid_of_contMDiffOn

/-- info: 'SteklovLean.FinitePunctureChartedSpace.fillingHasGroupoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fillingHasGroupoid

end AxiomCheck
