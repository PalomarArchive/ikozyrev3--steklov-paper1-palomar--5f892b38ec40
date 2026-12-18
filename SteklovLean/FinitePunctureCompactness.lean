module

public import SteklovLean.FinitePunctureOpenCharts

@[expose] public section

/-!
# Compactness of the finite puncture filling

A compact truncated core together with finitely many closed subdisks covers
the filled surface.  This module proves compactness of the actual final
topology from that geometric exhaustion hypothesis.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology

namespace SteklovLean.FinitePunctureCompactness

open FinitePunctureValueGluing FinitePunctureTopology

variable {M J : Type*} [TopologicalSpace M] [Fintype J]

/-- A closed smaller disk, used as a compact cap in filled chart `l`. -/
abbrev ClosedDisk (rho : J → ℝ) (l : J) := closedBall (0 : ℂ) (rho l)

/-- Inclusion of a closed smaller disk into the open chart disk. -/
def closedDiskToDisk (R rho : J → ℝ) (hrhoR : ∀ l, rho l < R l) (l : J) :
    ClosedDisk rho l → Disk R l :=
  fun z ↦ ⟨z, z.property.trans_lt (hrhoR l)⟩

theorem continuous_closedDiskToDisk
    (R rho : J → ℝ) (hrhoR : ∀ l, rho l < R l) (l : J) :
    Continuous (closedDiskToDisk R rho hrhoR l) :=
  continuous_subtype_val.subtype_mk _

/-- The compact closed cap as a map into the filled surface. -/
def filledClosedDiskMap
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hrhoR : ∀ l, rho l < R l) (l : J) :
    ClosedDisk rho l → Filling (M := M) (J := J) :=
  filledDiskMap p R l ∘ closedDiskToDisk R rho hrhoR l

theorem continuous_filledClosedDiskMap
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrhoR : ∀ l, rho l < R l) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous (filledClosedDiskMap p R rho hrhoR l) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact (continuous_filledChartInverse p R hR l).comp
    (continuous_closedDiskToDisk R rho hrhoR l)

theorem isCompact_range_filledClosedDiskMap
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrhoR : ∀ l, rho l < R l) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (Set.range (filledClosedDiskMap p R rho hrhoR l)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact isCompact_range (continuous_filledClosedDiskMap p R rho hR hrhoR l)

/-- Compact set formed by the old compact core and all closed filled caps. -/
def compactCover
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hrhoR : ∀ l, rho l < R l) (K : Set M) :
    Set (Filling (M := M) (J := J)) :=
  ofOriginal '' K ∪ ⋃ l, Set.range (filledClosedDiskMap p R rho hrhoR l)

theorem isCompact_compactCover
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrhoR : ∀ l, rho l < R l)
    {K : Set M} (hK : IsCompact K) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (compactCover p R rho hrhoR K) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply hK.image (continuous_ofOriginal p R hR) |>.union
  exact isCompact_iUnion fun l ↦
    isCompact_range_filledClosedDiskMap p R rho hR hrhoR l

/-- The article's compact-core hypothesis implies compactness of the filled
surface.  Outside `K`, every old point must lie in one of the retained closed
end subdisks. -/
theorem isCompact_filling_univ
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrho : ∀ l, 0 ≤ rho l)
    (hrhoR : ∀ l, rho l < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ q : M, q ∈ K ∨ ∃ l, q ∈ (p l).source ∧ ‖p l q‖ ≤ rho l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (Set.univ : Set (Filling (M := M) (J := J))) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  have hcompact := isCompact_compactCover p R rho hR hrhoR hK
  have hcoverUniv : compactCover p R rho hrhoR K = Set.univ := by
    apply eq_univ_of_forall
    intro x
    cases x with
    | inl q =>
        rcases hcover q with hqK | ⟨l, hql, hnorm⟩
        · exact Or.inl ⟨q, hqK, rfl⟩
        · right
          apply Set.mem_iUnion.2
          refine ⟨l, ?_⟩
          have hzTarget : p l q ∈ (p l).target := (p l).map_source hql
          have hzBall : p l q ∈ ball (0 : ℂ) (R l) := by
            rw [htarget l] at hzTarget
            exact hzTarget.1
          have hzClosed : p l q ∈ closedBall (0 : ℂ) (rho l) := by
            simpa [mem_closedBall, dist_eq_norm] using hnorm
          let z : ClosedDisk rho l := ⟨p l q, hzClosed⟩
          refine ⟨z, ?_⟩
          have hz0 : p l q ≠ 0 := by
            rw [htarget l] at hzTarget
            simpa using hzTarget.2
          simp [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
            filledChartInverse, ofOriginal, z, hz0, (p l).left_inv hql]
    | inr l =>
        right
        apply Set.mem_iUnion.2
        refine ⟨l, ?_⟩
        have hzClosed : (0 : ℂ) ∈ closedBall 0 (rho l) := by
          simp [mem_closedBall, hrho l]
        let z : ClosedDisk rho l := ⟨0, hzClosed⟩
        refine ⟨z, ?_⟩
        simp [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
          filledChartInverse, puncture, z]
  rwa [← hcoverUniv]

/-- Instance-valued form for downstream compact Dirichlet theory. -/
theorem compactSpaceFilling
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrho : ∀ l, 0 ≤ rho l)
    (hrhoR : ∀ l, rho l < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ q : M, q ∈ K ∨ ∃ l, q ∈ (p l).source ∧ ‖p l q‖ ≤ rho l) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    CompactSpace (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact isCompact_univ_iff.mp
    (isCompact_filling_univ p R rho hR hrho hrhoR htarget hK hcover)

/-- The paper's truncated core: points outside every sufficiently small end
tail.  Its compactness is the standing "punctures lie at infinity" premise. -/
def truncatedCore
    (p : J → OpenPartialHomeomorph M ℂ) (rho : J → ℝ) : Set M :=
  {q | ∀ l, q ∈ (p l).source → rho l ≤ ‖p l q‖}

/-- The truncated core is closed.  Its complement is the union of the open
small-coordinate tails in the puncture charts.  No finiteness assumption on
the family is needed for this topological fact. -/
theorem isClosed_truncatedCore
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) (rho : J → ℝ) :
    IsClosed (truncatedCore p rho) := by
  classical
  rw [← isOpen_compl_iff]
  have hcompl : (truncatedCore p rho)ᶜ =
      ⋃ l, (p l).source ∩ (p l) ⁻¹' ball (0 : ℂ) (rho l) := by
    ext q
    simp only [truncatedCore, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, mem_ball,
      dist_zero_right]
    push Not
    rfl
  rw [hcompl]
  exact isOpen_iUnion fun l ↦ (p l).isOpen_inter_preimage Metric.isOpen_ball

/-- The canonical compact core associated with a family of puncture charts:
the complement of all chart sources. -/
def punctureCore
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) : Set M :=
  (⋃ l, (p l).source)ᶜ

theorem isClosed_punctureCore
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) :
    IsClosed (punctureCore p) := by
  exact (isOpen_iUnion fun l ↦ (p l).open_source).isClosed_compl

theorem punctureCore_subset_truncatedCore
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) (rho : J → ℝ) :
    punctureCore p ⊆ truncatedCore p rho := by
  intro q hq l hql
  exfalso
  exact hq (Set.mem_iUnion.2 ⟨l, hql⟩)

/-- Once one truncated core is compact, the canonical exact-complement core
is compact as a closed subset of it. -/
theorem isCompact_punctureCore_of_isCompact_truncatedCore
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) (rho : J → ℝ)
    (hcompact : IsCompact (truncatedCore p rho)) :
    IsCompact (punctureCore p) :=
  IsCompact.of_isClosed_subset hcompact (isClosed_punctureCore p)
    (punctureCore_subset_truncatedCore p rho)

theorem punctureCore_compl
    {J : Type*} (p : J → OpenPartialHomeomorph M ℂ) :
    (punctureCore p)ᶜ = ⋃ l, (p l).source := by
  simp [punctureCore]

/-- Direct compactification theorem from the article's compact-truncation
hypothesis, with no separate cover premise. -/
theorem isCompact_filling_of_isCompact_truncatedCore
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrho : ∀ l, 0 ≤ rho l)
    (hrhoR : ∀ l, rho l < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hcompact : IsCompact (truncatedCore p rho)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    IsCompact (Set.univ : Set (Filling (M := M) (J := J))) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply isCompact_filling_univ p R rho hR hrho hrhoR htarget hcompact
  intro q
  by_cases hq : q ∈ truncatedCore p rho
  · exact Or.inl hq
  · right
    simp only [truncatedCore, Set.mem_ofPred_eq] at hq
    push Not at hq
    obtain ⟨l, hql, hnorm⟩ := hq
    exact ⟨l, hql, hnorm.le⟩

/-- Compact-space instance-valued form of the direct truncated-core theorem. -/
theorem compactSpaceFilling_of_isCompact_truncatedCore
    (p : J → OpenPartialHomeomorph M ℂ) (R rho : J → ℝ)
    (hR : ∀ l, 0 < R l) (hrho : ∀ l, 0 ≤ rho l)
    (hrhoR : ∀ l, rho l < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hcompact : IsCompact (truncatedCore p rho)) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    CompactSpace (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  exact isCompact_univ_iff.mp
    (isCompact_filling_of_isCompact_truncatedCore
      p R rho hR hrho hrhoR htarget hcompact)

end SteklovLean.FinitePunctureCompactness

section AxiomCheck

open SteklovLean.FinitePunctureCompactness

/-- info: 'SteklovLean.FinitePunctureCompactness.isCompact_filling_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_filling_univ

/-- info: 'SteklovLean.FinitePunctureCompactness.compactSpaceFilling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactSpaceFilling

/-- info: 'SteklovLean.FinitePunctureCompactness.isCompact_filling_of_isCompact_truncatedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_filling_of_isCompact_truncatedCore

/-- info: 'SteklovLean.FinitePunctureCompactness.compactSpaceFilling_of_isCompact_truncatedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactSpaceFilling_of_isCompact_truncatedCore

end AxiomCheck
