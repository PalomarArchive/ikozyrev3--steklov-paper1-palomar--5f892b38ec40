module

public import SteklovLean.RegularEndFramedConstruction
public import SteklovLean.Paper1CutoffWeight

@[expose] public section

/-!
# Closed radial tails of independently framed regular ends

The planar projection of the actual immersion recovers the graph parameter.
It reflects properness of the inclusion of a closed exterior base, proving
that the corresponding closed radial tail is closed in the original surface.
No compact-tail or proper-chart hypothesis is added.
-/

noncomputable section

open Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndClosedTail

open ImmersionCoordinates ImmersionEuclideanFrame RegularEndCompactCore
open RegularEndSmoothParametrization RegularEndGraphTransportConstructor

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Global planar projection in this end's independently chosen affine frame. -/
def frameBase (D : ExteriorRegularGraphEnd F) (p : M) : GraphBase :=
  WithLp.toLp 2 ((D.frame (F.toFun p)) 0, (D.frame (F.toFun p)) 1)

theorem continuous_frameBase (D : ExteriorRegularGraphEnd F) : Continuous (frameBase D) := by
  have hF := D.frame.continuous.comp F.contMDiff_two.continuous
  unfold frameBase
  fun_prop

theorem frameBase_chart (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    frameBase D (D.chart x : M) = (x : GraphBase) := by
  unfold frameBase
  rw [D.immersion_chart]
  rfl

/-- The genuine planar radius of the framed immersion. -/
def frameRadius (D : ExteriorRegularGraphEnd F) : M → ℝ :=
  immersionPlanarRadius (postcompose F D.frame)

theorem frameRadius_eq_norm (D : ExteriorRegularGraphEnd F) (p : M) :
    frameRadius D p = ‖frameBase D p‖ := by
  simp [frameRadius, frameBase, immersionPlanarRadius, WithLp.prod_norm_eq_of_L2,
    C2Immersion.immersionCoordinate, Real.norm_eq_abs, sq_abs]

theorem continuous_frameRadius (D : ExteriorRegularGraphEnd F) : Continuous (frameRadius D) := by
  simpa only [funext (frameRadius_eq_norm D)] using (continuous_frameBase D).norm

theorem frameRadius_chart (D : ExteriorRegularGraphEnd F) (x : positiveExteriorBase D.R) :
    frameRadius D (D.chart x : M) = ‖(x : GraphBase)‖ := by
  rw [frameRadius_eq_norm, frameBase_chart]

/-- A radial tail including its inner circle, as a subset of the original surface. -/
def closedTail (D : ExteriorRegularGraphEnd F) (S : ℝ) : Set M :=
  {p | p ∈ D.endSet ∧ S ≤ frameRadius D p}

theorem closedTail_subset (D : ExteriorRegularGraphEnd F) (S : ℝ) :
    closedTail D S ⊆ D.endSet := fun _ hp ↦ hp.1

private def closedBaseParam (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (hS : 1 < S) : {x : GraphBase // S ≤ ‖x‖} → M :=
  fun x ↦ (D.chart ⟨x.1, hRS.trans_le x.2, hS.trans_le x.2⟩ : M)

private theorem continuous_closedBaseParam (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (hS : 1 < S) : Continuous (closedBaseParam D hRS hS) := by
  unfold closedBaseParam
  exact continuous_subtype_val.comp (D.chart.continuous.comp
    (continuous_subtype_val.subtype_mk _))

private theorem frameBase_closedBaseParam (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (hS : 1 < S) :
    frameBase D ∘ closedBaseParam D hRS hS =
      (Subtype.val : {x : GraphBase // S ≤ ‖x‖} → GraphBase) := by
  funext x
  exact frameBase_chart D _

private theorem range_closedBaseParam (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (hS : 1 < S) :
    Set.range (closedBaseParam D hRS hS) = closedTail D S := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(D.chart _).2, ?_⟩
    change S ≤ frameRadius D (D.chart _ : M)
    rw [frameRadius_chart]
    exact x.2
  · rintro ⟨hp, hr⟩
    let x := D.chart.symm ⟨p, hp⟩
    have hx : (D.chart x : M) = p := by simp [x]
    have hn : S ≤ ‖(x : GraphBase)‖ := by
      rw [← frameRadius_chart D x, hx]
      exact hr
    refine ⟨⟨x.1, hn⟩, ?_⟩
    exact hx

/-- Every tail above both base thresholds is closed in the original surface.
The proof reflects properness through the actual planar projection. -/
theorem isClosed_closedTail [T2Space M] (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (hS : 1 < S) : IsClosed (closedTail D S) := by
  have hbase : IsClosed {x : GraphBase | S ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  have hproper : IsProperMap (closedBaseParam D hRS hS) :=
    isProperMap_of_comp_of_t2 (continuous_closedBaseParam D hRS hS)
      (continuous_frameBase D) (by rw [frameBase_closedBaseParam]; exact hbase.isProperMap_subtypeVal)
  rw [← range_closedBaseParam D hRS hS]
  exact hproper.isClosed_range

end SteklovLean.RegularEndClosedTail

/-- info: 'SteklovLean.RegularEndClosedTail.frameBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.frameBase

/-- info: 'SteklovLean.RegularEndClosedTail.continuous_frameBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.continuous_frameBase

/-- info: 'SteklovLean.RegularEndClosedTail.frameBase_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.frameBase_chart

/-- info: 'SteklovLean.RegularEndClosedTail.frameRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.frameRadius

/-- info: 'SteklovLean.RegularEndClosedTail.frameRadius_eq_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.frameRadius_eq_norm

/-- info: 'SteklovLean.RegularEndClosedTail.continuous_frameRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.continuous_frameRadius

/-- info: 'SteklovLean.RegularEndClosedTail.frameRadius_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.frameRadius_chart

/-- info: 'SteklovLean.RegularEndClosedTail.closedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.closedTail

/-- info: 'SteklovLean.RegularEndClosedTail.closedTail_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.closedTail_subset

/-- info: 'SteklovLean.RegularEndClosedTail.isClosed_closedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndClosedTail.isClosed_closedTail
