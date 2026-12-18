module

public import SteklovLean.RegularEndCompactCore
public import SteklovLean.ImmersionEuclideanFrame

@[expose] public section

/-!
# Constructing geometric regular-end data in independent Euclidean frames

Each end is represented using the actual postcomposed immersion, its original
Cartesian chart and its exterior-only height. The exact end subsets still lie
on the same original surface, and properness of the original immersion
constructs the common compact core.
-/

noncomputable section

open Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndFramedConstruction

open ImmersionCoordinates ImmersionEuclideanFrame
open RegularEndCompactCore RegularEndCartesianRestriction
open RegularEndCoordinateAutomaticAssembly RegularEndSmoothParametrization

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Original scalar position on an end is recovered by the inverse affine frame. -/
theorem original_position_in_end_chart (D : ExteriorRegularGraphEnd F)
    (x : positiveExteriorBase D.R) :
    F.toFun (D.chart x : M) = D.frame.symm (positiveExteriorGraphAmbient3 D.f x) := by
  rw [← D.immersion_chart x]
  simp

/-- Exterior height extension and chart restriction apply to the genuine
postcomposed immersion in each end's independently chosen Euclidean frame. -/
theorem exists_framedDatum (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    ∃ Q : C2RegularGraphEndDatum I (postcompose F D.frame), Q.R = S ∧
      (∀ x, S ≤ ‖x‖ → Q.f x = D.f x) ∧
      Q.identification.toSmooth.toImmersed.endSet = restrictedEnd hRS.le D.chart :=
  exists_C2RegularGraphEndDatum_of_original_chart (postcompose F D.frame) D.hR hRS D.hf
    D.a D.b D.C D.A₀ D.A₂ D.Cslope D.hA₀ D.hA₂ D.hCslope
    D.residual_value D.residual_second D.slope D.endSet_open D.chart
    D.immersion_chart D.chart_contMDiff_two D.chart_isLocalDiffeomorph

/-- Constructed C² graph geometry for one independently framed end. -/
def framedDatum (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    C2RegularGraphEndDatum I (postcompose F D.frame) :=
  (exists_framedDatum D hRS).choose

theorem framedDatum_radius (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    (framedDatum D hRS).R = S :=
  (exists_framedDatum D hRS).choose_spec.1

theorem framedDatum_height (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (x : GraphBase) (hx : S ≤ ‖x‖) :
    (framedDatum D hRS).f x = D.f x :=
  (exists_framedDatum D hRS).choose_spec.2.1 x hx

theorem framedDatum_endSet (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    (framedDatum D hRS).identification.toSmooth.toImmersed.endSet =
      restrictedEnd hRS.le D.chart :=
  (exists_framedDatum D hRS).choose_spec.2.2

/-- The actual constructed end data and the proper enlarged core cover the
same original surface, although their ambient graph frames are independent. -/
theorem framedDatum_family_cover {κ : Type*}
    (D : κ → ExteriorRegularGraphEnd F) (S : κ → ℝ) (hRS : ∀ e, (D e).R < S e)
    {K : Set M} (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) :
    enlargedCore D S K ∪
      ⋃ e, (framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet = Set.univ := by
  simp_rw [framedDatum_endSet]
  exact enlargedCore_cover D S (fun e ↦ (hRS e).le) hcover

/-- Finite source geometric ends yield genuine C² graph end data and a
compact common core without a supplied enlarged-core or smaller-chart premise. -/
theorem exists_compact_core_with_framed_data {κ : Type*} [Finite κ]
    (D : κ → ExteriorRegularGraphEnd F) (S : κ → ℝ) (hRS : ∀ e, (D e).R < S e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧
      K' ∪ ⋃ e, (framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet = Set.univ := by
  exact ⟨enlargedCore D S K, isCompact_enlargedCore D S hproper hK,
    Set.subset_union_left, framedDatum_family_cover D S hRS hcover⟩

end SteklovLean.RegularEndFramedConstruction

/-- info: 'SteklovLean.RegularEndFramedConstruction.original_position_in_end_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.original_position_in_end_chart

/-- info: 'SteklovLean.RegularEndFramedConstruction.exists_framedDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.exists_framedDatum

/-- info: 'SteklovLean.RegularEndFramedConstruction.framedDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.framedDatum

/-- info: 'SteklovLean.RegularEndFramedConstruction.framedDatum_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.framedDatum_radius

/-- info: 'SteklovLean.RegularEndFramedConstruction.framedDatum_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.framedDatum_height

/-- info: 'SteklovLean.RegularEndFramedConstruction.framedDatum_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.framedDatum_endSet

/-- info: 'SteklovLean.RegularEndFramedConstruction.framedDatum_family_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.framedDatum_family_cover

/-- info: 'SteklovLean.RegularEndFramedConstruction.exists_compact_core_with_framed_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndFramedConstruction.exists_compact_core_with_framed_data
