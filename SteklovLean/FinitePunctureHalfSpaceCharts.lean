module

public import SteklovLean.FinitePunctureChartedSpace
public import SteklovLean.ComplexHalfSpaceInteriorChart

@[expose] public section

/-!
# Concrete half-space charts for the finite puncture filling

The filled complex disk charts are composed with the explicit open embedding
of `ℂ` into the strict interior of `EuclideanHalfSpace 2`.  Hence the generic
atlas assembly now produces an actual half-space charted structure, with every
added puncture represented by an interior model point.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology
open scoped Manifold

open scoped ContDiff

namespace SteklovLean.FinitePunctureHalfSpaceCharts

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureChartedSpace
  ComplexHalfSpaceInteriorChart

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The concrete half-space chart at the new point of end `l`. -/
def halfSpaceFilledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    OpenPartialHomeomorph (Filling (M := M) (J := J))
      (EuclideanHalfSpace 2) :=
  modeledFilledChart p R hR htarget hdisjoint
    (fun _ ↦ complexInteriorChart) l

@[simp] theorem halfSpaceFilledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (halfSpaceFilledChart p R hR htarget hdisjoint l).source =
      (filledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [halfSpaceFilledChart, modeledFilledChart,
    OpenPartialHomeomorph.trans_source, complexInteriorChart_source]
  simp

theorem disjoint_halfSpaceFilledChart_sources
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {l k : J} (hlk : l ≠ k) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Disjoint (halfSpaceFilledChart p R hR htarget hdisjoint l).source
      (halfSpaceFilledChart p R hR htarget hdisjoint k).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [halfSpaceFilledChart_source, halfSpaceFilledChart_source]
  exact disjoint_filledChart_sources p R hR htarget hdisjoint hlk

/-- New charts of distinct punctures have empty transition domain; the
same-puncture transition is the identity. Thus all new/new transitions are
automatically smooth, independently of the original conformal charts. -/
theorem halfSpaceFilledChart_newNew_mem_contDiffGroupoid
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l k : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint k ∈
      contDiffGroupoid ∞ (𝓡∂ 2) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  by_cases hlk : l = k
  · subst k
    exact symm_trans_mem_contDiffGroupoid _
  · apply ContDiffGroupoid.mem_of_source_eq_empty
    rw [OpenPartialHomeomorph.trans_source]
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨z, hz⟩
    have hzL :
        (halfSpaceFilledChart p R hR htarget hdisjoint l).symm z ∈
          (halfSpaceFilledChart p R hR htarget hdisjoint l).source :=
      (halfSpaceFilledChart p R hR htarget hdisjoint l).symm.map_source hz.1
    have hzK :
        (halfSpaceFilledChart p R hR htarget hdisjoint l).symm z ∈
          (halfSpaceFilledChart p R hR htarget hdisjoint k).source := hz.2
    exact Set.disjoint_left.1
      (disjoint_halfSpaceFilledChart_sources p R hR htarget hdisjoint hlk)
      hzL hzK

theorem puncture_mem_halfSpaceFilledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    puncture l ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply puncture_mem_modeledFilledChart_source
  intro k z _hz
  rw [complexInteriorChart_source]
  exact Set.mem_univ z

theorem halfSpaceFilledChart_target_subset_modelInterior
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    (halfSpaceFilledChart p R hR htarget hdisjoint l).target ⊆
      {x : EuclideanHalfSpace 2 | x.1 ∈ interior (range (𝓡∂ 2))} := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro x hx
  have : x ∈ complexInteriorChart.target := by
    exact (by
      rw [halfSpaceFilledChart, modeledFilledChart,
        OpenPartialHomeomorph.trans_target] at hx
      exact hx.1)
  rwa [complexInteriorChart_target] at this

/-- The actual half-space charted structure on the filled carrier. -/
@[instance_reducible] def halfSpaceFillingChartedSpace
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact fillingChartedSpace p R hR htarget
    (halfSpaceFilledChart p R hR htarget hdisjoint)
    (puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint)

theorem halfSpaceFillingChartedSpace_chartAt_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    chartAt (EuclideanHalfSpace 2)
      (puncture l : Filling (M := M) (J := J)) =
        halfSpaceFilledChart p R hR htarget hdisjoint l :=
  rfl

/-- For the concrete half-space atlas, the new/new transitions are discharged
automatically. Only transitions between an original chart and a puncture chart
remain as inputs. -/
theorem halfSpaceFillingHasGroupoid
    [HasGroupoid M (contDiffGroupoid ∞ (𝓡∂ 2))]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hOldNew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ e ∈ atlas (EuclideanHalfSpace 2) M, ∀ l,
        (liftedOriginalChart p R hR htarget e).symm ≫ₕ
          halfSpaceFilledChart p R hR htarget hdisjoint l ∈
            contDiffGroupoid ∞ (𝓡∂ 2))
    (hNewOld : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, ∀ e ∈ atlas (EuclideanHalfSpace 2) M,
        (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
          liftedOriginalChart p R hR htarget e ∈
            contDiffGroupoid ∞ (𝓡∂ 2)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    HasGroupoid (Filling (M := M) (J := J))
      (contDiffGroupoid ∞ (𝓡∂ 2)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact fillingHasGroupoid (contDiffGroupoid ∞ (𝓡∂ 2))
    p R hR htarget
    (halfSpaceFilledChart p R hR htarget hdisjoint)
    (puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint)
    hOldNew hNewOld
    (halfSpaceFilledChart_newNew_mem_contDiffGroupoid
      p R hR htarget hdisjoint)

/-- Once the two original/puncture transition directions are smooth, the
filled carrier is a smooth two-dimensional manifold with boundary. -/
theorem halfSpaceFillingIsManifold
    [IsManifold (𝓡∂ 2) ∞ M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hOldNew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ e ∈ atlas (EuclideanHalfSpace 2) M, ∀ l,
        (liftedOriginalChart p R hR htarget e).symm ≫ₕ
          halfSpaceFilledChart p R hR htarget hdisjoint l ∈
            contDiffGroupoid ∞ (𝓡∂ 2))
    (hNewOld : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, ∀ e ∈ atlas (EuclideanHalfSpace 2) M,
        (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
          liftedOriginalChart p R hR htarget e ∈
            contDiffGroupoid ∞ (𝓡∂ 2)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : HasGroupoid (Filling (M := M) (J := J))
      (contDiffGroupoid ∞ (𝓡∂ 2)) :=
    halfSpaceFillingHasGroupoid p R hR htarget hdisjoint hOldNew hNewOld
  exact IsManifold.mk' (𝓡∂ 2) ∞ _

/-- A direct smoothness-facing version of `halfSpaceFillingIsManifold`.
Supplying `ContMDiffOn` for the two genuine transition directions is enough;
the groupoid bookkeeping and all new/new transitions are discharged here. -/
theorem halfSpaceFillingIsManifold_of_contMDiffOn_transitions
    [IsManifold (𝓡∂ 2) ∞ M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hOldNew : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ e ∈ atlas (EuclideanHalfSpace 2) M, ∀ l,
        let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
          halfSpaceFilledChart p R hR htarget hdisjoint l
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ t t.source)
    (hNewOld : letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
      ∀ l, ∀ e ∈ atlas (EuclideanHalfSpace 2) M,
        let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
          liftedOriginalChart p R hR htarget e
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ t t.source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply halfSpaceFillingIsManifold p R hR htarget hdisjoint
  · intro e he l
    let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
      halfSpaceFilledChart p R hR htarget hdisjoint l
    apply mem_contDiffGroupoid_of_contMDiffOn (𝓡∂ 2) t
    · exact hOldNew e he l
    · have h := hNewOld l e he
      have ht : t.symm =
          (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
            liftedOriginalChart p R hR htarget e := by
        simp only [t, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm]
      rw [← ht] at h
      simpa only [OpenPartialHomeomorph.symm_source] using h
  · intro l e he
    let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
      liftedOriginalChart p R hR htarget e
    apply mem_contDiffGroupoid_of_contMDiffOn (𝓡∂ 2) t
    · exact hNewOld l e he
    · have h := hOldNew e he l
      have ht : t.symm =
          (liftedOriginalChart p R hR htarget e).symm ≫ₕ
            halfSpaceFilledChart p R hR htarget hdisjoint l := by
        simp only [t, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm]
      rw [← ht] at h
      simpa only [OpenPartialHomeomorph.symm_source] using h

end SteklovLean.FinitePunctureHalfSpaceCharts

section AxiomCheck

open SteklovLean.FinitePunctureHalfSpaceCharts

/-- info: 'SteklovLean.FinitePunctureHalfSpaceCharts.halfSpaceFilledChart_newNew_mem_contDiffGroupoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFilledChart_newNew_mem_contDiffGroupoid

/-- info: 'SteklovLean.FinitePunctureHalfSpaceCharts.halfSpaceFillingIsManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFillingIsManifold

/-- info: 'SteklovLean.FinitePunctureHalfSpaceCharts.halfSpaceFillingIsManifold_of_contMDiffOn_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFillingIsManifold_of_contMDiffOn_transitions

/-- info: 'SteklovLean.FinitePunctureHalfSpaceCharts.halfSpaceFilledChart_target_subset_modelInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceFilledChart_target_subset_modelInterior

end AxiomCheck
