module

public import SteklovLean.InducedLeviChristoffelTransition

@[expose] public section

/-! Canonical first and second coordinate derivatives on full chart overlaps,
including the model boundary. Ordinary interior derivatives are recovered. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff
namespace SteklovLean.BoundaryChartTransitionJet
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M] (c d : M)

def domain : Set E := ((extChartAt I d).symm.trans (extChartAt I c)).source

def transition : E → E := extChartAt I c ∘ (extChartAt I d).symm

def first : E → E →L[ℝ] E := fderivWithin ℝ (transition I c d) (domain I c d)

def second : E → E →L[ℝ] E →L[ℝ] E := fderivWithin ℝ (first I c d) (domain I c d)

theorem first_smooth : ContDiffOn ℝ ∞ (first I c d) (domain I c d) :=
  (contDiffOn_ext_coord_change (I := I) (n := ∞) c d).fderivWithin
    (uniqueDiffOn_ext_coord_change_source (I := I) c d) (by simp)

theorem second_smooth : ContDiffOn ℝ ∞ (second I c d) (domain I c d) :=
  (first_smooth I c d).fderivWithin
    (uniqueDiffOn_ext_coord_change_source (I := I) c d) (by simp)

theorem transition_hasFDerivWithinAt {y : E} (hy : y ∈ domain I c d) :
    HasFDerivWithinAt (transition I c d) (first I c d y) (domain I c d) y :=
  hasFDerivWithinAt_ext_coord_change (I := I) (n := ∞) (by simp) c d y hy

theorem first_hasFDerivWithinAt {y : E} (hy : y ∈ domain I c d) :
    HasFDerivWithinAt (first I c d) (second I c d y) (domain I c d) y :=
  ((first_smooth I c d).differentiableOn (by simp) y hy).hasFDerivWithinAt

theorem first_eq_tangentCoordChange {y : E} (hy : y ∈ domain I c d) :
    first I c d y = tangentCoordChange I d c ((extChartAt I d).symm y) :=
  fderivWithin_ext_coord_change_eq_tangentCoordChange I c d hy

theorem first_eq_interior {y : E} (hy : y ∈ interior (domain I c d)) :
    first I c d y = CovariantHessianTransition.extCoordChangeFirst (I := I) c d y := by
  exact fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)

theorem second_eq_interior {y : E} (hy : y ∈ interior (domain I c d)) (v w : E) :
    second I c d y v w = CovariantHessianTransition.extCoordChangeSecond (I := I) c d y v w := by
  have hnhds : domain I c d ∈ 𝓝 y := mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hd := (first_hasFDerivWithinAt I c d (interior_subset hy)).hasFDerivAt hnhds
  have he : (fun z => first I c d z w) =ᶠ[𝓝 y]
      (fun z => CovariantHessianTransition.extCoordChangeFirst (I := I) c d z w) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    rw [first_eq_interior I c d hz]
  have hdw := hd.clm_apply (hasFDerivAt_const w y)
  have h := congrArg (fun L : E →L[ℝ] E => L v) hdw.fderiv
  rw [he.fderiv_eq] at h
  simpa [CovariantHessianTransition.extCoordChangeSecond,
    CovariantHessianTransition.extCoordChangeFirst] using h.symm

/-- Every boundary overlap point is a limit of genuine interior overlap points.
Thus continuous identities proved in the interior extend to the full overlap. -/
theorem domain_subset_closure_interior :
    domain I c d ⊆ closure (interior (domain I c d)) := by
  unfold domain
  rw [ext_coord_change_source_eq]
  have hO : IsOpen (I.symm ⁻¹' ((chartAt H d).symm.trans (chartAt H c)).source) :=
    ((chartAt H d).symm.trans (chartAt H c)).open_source.preimage I.continuous_symm
  rw [interior_inter, hO.interior_eq]
  intro y hy
  exact hO.inter_closure ⟨hy.1, I.range_subset_closure_interior hy.2⟩

end SteklovLean.BoundaryChartTransitionJet

/-- info: 'SteklovLean.BoundaryChartTransitionJet.first_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.first_smooth

/-- info: 'SteklovLean.BoundaryChartTransitionJet.second_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.second_smooth

/-- info: 'SteklovLean.BoundaryChartTransitionJet.transition_hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.transition_hasFDerivWithinAt

/-- info: 'SteklovLean.BoundaryChartTransitionJet.first_hasFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.first_hasFDerivWithinAt

/-- info: 'SteklovLean.BoundaryChartTransitionJet.first_eq_tangentCoordChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.first_eq_tangentCoordChange

/-- info: 'SteklovLean.BoundaryChartTransitionJet.first_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.first_eq_interior

/-- info: 'SteklovLean.BoundaryChartTransitionJet.second_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.second_eq_interior

/-- info: 'SteklovLean.BoundaryChartTransitionJet.domain_subset_closure_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartTransitionJet.domain_subset_closure_interior
