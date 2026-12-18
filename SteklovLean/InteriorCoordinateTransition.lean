module

public import SteklovLean.ChartOverlap
public import SteklovLean.ClosableManifold

@[expose] public section

noncomputable section
open Manifold Set Filter
open scoped Topology ContDiff Manifold
namespace SteklovLean.InteriorCoordinateTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual extended-coordinate transition restricted to interior model points. -/
def localEquiv (a b : M) : PartialEquiv E E :=
  ((extChartAt I a).symm.trans (extChartAt I b)).restr (interior (range I))

private theorem open_region (a b : M) :
    IsOpen (((extChartAt I a).symm.trans (extChartAt I b)).source ∩ interior (range I)) := by
  rw [ext_coord_change_source_eq b a, inter_assoc,
    inter_eq_right.mpr (interior_subset : interior (range I) ⊆ range I)]
  exact (((chartAt H a).symm.trans (chartAt H b)).open_source.preimage I.continuous_symm).inter
    isOpen_interior

/-- The target is precisely the reverse overlap restricted to interior points;
no extra interior condition is hidden in the inverse preimage. -/
theorem target_eq (a b : M) :
    (localEquiv I a b).target = ((extChartAt I b).symm.trans (extChartAt I a)).source ∩
      interior (range I) := by
  ext y
  change (y ∈ ((extChartAt I b).symm.trans (extChartAt I a)).source ∧
    ((extChartAt I b).symm.trans (extChartAt I a)) y ∈ interior (range I)) ↔ _
  constructor
  · rintro ⟨hy, hi⟩
    exact ⟨hy, (mem_interior_range_ext_coord_change_iff a b hy).mpr hi⟩
  · rintro ⟨hy, hi⟩
    exact ⟨hy, (mem_interior_range_ext_coord_change_iff a b hy).mp hi⟩

/-- A genuine open partial homeomorphism made from the original manifold charts. -/
def transition (a b : M) : OpenPartialHomeomorph E E where
  toPartialEquiv := localEquiv I a b
  open_source := by exact open_region I a b
  open_target := by rw [target_eq]; exact open_region I b a
  continuousOn_toFun :=
    (contDiffOn_ext_coord_change (I := I) (n := 2) b a).continuousOn.mono inter_subset_left
  continuousOn_invFun := by
    rw [target_eq]
    exact (contDiffOn_ext_coord_change (I := I) (n := 2) a b).continuousOn.mono inter_subset_left

/-- Both actual maps are C2 on the open interior overlap, as required by
the local weak chain rule. The maps themselves have not been replaced. -/
theorem regularity (a b : M) :
    ContDiffOn ℝ 2 (transition I a b) (transition I a b).source ∧
    ContDiffOn ℝ 2 (transition I a b).symm (transition I a b).target := by
  constructor
  · exact (contDiffOn_ext_coord_change (I := I) (n := 2) b a).mono inter_subset_left
  · change ContDiffOn ℝ 2 _ (localEquiv I a b).target
    rw [target_eq]
    exact (contDiffOn_ext_coord_change (I := I) (n := 2) a b).mono inter_subset_left

/-- Source and target are contained in the actual open scalar-reading charts. -/
theorem chart_domains (a b : M) :
    (transition I a b).source ⊆ ClosableManifold.chartU I a ∧
    (transition I a b).target ⊆ ClosableManifold.chartU I b := by
  constructor
  · intro y hy
    exact ⟨hy.1.1, hy.2⟩
  · intro y hy
    change y ∈ (localEquiv I a b).target at hy
    rw [target_eq] at hy
    exact ⟨hy.1.1, hy.2⟩

/-- The true zero-extended scalar chart readings match on the target of
the interior transition. No global composition identity is asserted. -/
theorem scalar_eq (a b : M) (f : M → ℝ) {y : E}
    (hy : y ∈ (transition I a b).target) :
    ClosableManifold.chartRep I a f ((transition I a b).symm y) =
      ClosableManifold.chartRep I b f y := by
  have ha := (chart_domains I a b).1 ((transition I a b).map_target hy)
  have hb := (chart_domains I a b).2 hy
  rw [ClosableManifold.chartRep, Set.indicator_of_mem ha,
    ClosableManifold.chartRep, Set.indicator_of_mem hb,
    chartPull_eqOn a ha.1, chartPull_eqOn b hb.1]
  exact congrArg f ((extChartAt I a).left_inv hy.1.2)

end SteklovLean.InteriorCoordinateTransition

/-- info: 'SteklovLean.InteriorCoordinateTransition.localEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.localEquiv

/-- info: 'SteklovLean.InteriorCoordinateTransition.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.target_eq

/-- info: 'SteklovLean.InteriorCoordinateTransition.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.transition

/-- info: 'SteklovLean.InteriorCoordinateTransition.regularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.regularity

/-- info: 'SteklovLean.InteriorCoordinateTransition.chart_domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.chart_domains

/-- info: 'SteklovLean.InteriorCoordinateTransition.scalar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCoordinateTransition.scalar_eq
