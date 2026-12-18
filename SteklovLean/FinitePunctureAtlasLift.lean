module

public import SteklovLean.FinitePunctureOldChartGeometry
public import SteklovLean.BoundaryInteriorAtlas

@[expose] public section

/-! # A filling atlas retaining every original selected chart centre -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Manifold Set Function ChartedSpace
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureAtlasLift
open BoundaryInteriorAtlas FinitePunctureValueGluing FinitePunctureTopology
open FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts FinitePunctureStandingGeometry
variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (geom : StandingEndGeometry p R)

/-- Exact source of an old chart after filling. -/
theorem source_ofOriginal (c : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    (extChartAt (𝓡∂ 2) (ofOriginal c : Filling (M := M) (J := J))).source =
      ofOriginal '' (extChartAt (𝓡∂ 2) c).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  simp only [extChartAt_source, fillingChartedSpace_chartAt_ofOriginal,
    liftedOriginalChart, OpenPartialHomeomorph.lift_openEmbedding_source]

/-- All old chart values are unchanged on the original open part. -/
theorem chart_apply_ofOriginal (c q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    extChartAt (𝓡∂ 2) (ofOriginal c : Filling (M := M) (J := J)) (ofOriginal q) =
      extChartAt (𝓡∂ 2) c q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  simp only [extChartAt_coe, fillingChartedSpace_chartAt_ofOriginal, liftedOriginalChart]
  simp only [Function.comp_apply, OpenPartialHomeomorph.lift_openEmbedding_apply]

/-- The full countable cover includes each original chosen chart literally,
as well as charts at all added points. -/
theorem exists_cover (C : CountableChartCover (M := M) (𝓡∂ 2)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    ∃ D : CountableChartCover (M := Filling (M := M) (J := J)) (𝓡∂ 2),
      ∃ index : ℕ → ℕ, ∀ n, D.centres (index n) = ofOriginal (C.centres n) := by
  classical
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  letI : Encodable J := Fintype.toEncodable J
  let decode : ℕ → ℕ ⊕ J := fun n ↦ (Encodable.decode (α := ℕ ⊕ J) n).getD (.inl 0)
  have hdecode (x : ℕ ⊕ J) : decode (Encodable.encode x) = x := by
    change (Encodable.decode (Encodable.encode x)).getD (.inl 0) = x
    rw [Encodable.encodek]
    rfl
  let centres : ℕ → Filling (M := M) (J := J) :=
    fun n ↦ Sum.elim (fun k ↦ ofOriginal (C.centres k)) puncture (decode n)
  have hold (n : ℕ) : centres (Encodable.encode (Sum.inl n : ℕ ⊕ J)) = ofOriginal (C.centres n) := by
    simp only [centres, hdecode, Sum.elim_inl]
  have hnew (l : J) : centres (Encodable.encode (Sum.inr l : ℕ ⊕ J)) = puncture l := by
    simp only [centres, hdecode, Sum.elim_inr]
  refine ⟨⟨centres, ?_⟩, fun n ↦ Encodable.encode (Sum.inl n : ℕ ⊕ J), hold⟩
  intro q
  cases q with
  | inl x =>
      obtain ⟨n, hn⟩ := C.cover x
      refine ⟨Encodable.encode (Sum.inl n : ℕ ⊕ J), ?_⟩
      rw [hold, source_ofOriginal p R geom]
      exact ⟨x, hn, rfl⟩
  | inr l =>
      refine ⟨Encodable.encode (Sum.inr l : ℕ ⊕ J), ?_⟩
      rw [hnew, extChartAt_source]
      exact mem_chart_source (EuclideanHalfSpace 2) (puncture l)

end SteklovLean.FinitePunctureAtlasLift

/-- info: 'SteklovLean.FinitePunctureAtlasLift.exists_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureAtlasLift.exists_cover
