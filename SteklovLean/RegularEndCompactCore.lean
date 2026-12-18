module

public import SteklovLean.RegularEndCartesianRestriction
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Enlarging the compact core after restricting regular ends

The regular expansion bounds the actual ambient position on each discarded
finite radial annulus. Properness of the original immersion gives a compact
preimage of a containing ball. The construction allows independently chosen
Euclidean isometries for the graph coordinates on different ends.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndCompactCore

open ImmersionCoordinates HuberOssermanGraphCarrier RegularEndGraph
open RegularEndCoordinateGrowth RegularEndGraphTransportConstructor
open RegularEndSmoothParametrization RegularEndCartesianRestriction

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

private theorem graph_eq_cylinder {R : ℝ} (hR : 0 < R)
    (f : GraphBase → ℝ) (x : positiveExteriorBase R) :
    positiveExteriorGraphAmbient3 f x = exteriorGraphCylinderAmbient3 hR f
      ((positiveExteriorBaseHomeomorph hR).symm x).1 := by
  unfold positiveExteriorGraphAmbient3 exteriorGraphCylinderAmbient3
  unfold exteriorGraphCylinderMap exteriorGraphMapToAmbient exteriorGraphMap
  congr 2
  exact (congrArg Subtype.val (positiveExteriorBaseMap_mapInv hR x)).symm

/-- The regular value estimate bounds the whole ambient position by a
linear function of the Cartesian radius, without global height regularity. -/
theorem norm_positiveGraph_le_radius
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (f : GraphBase → ℝ)
    (hres : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤ A / ‖(x : GraphBase)‖ ^ 2)
    (x : positiveExteriorBase R) :
    ‖positiveExteriorGraphAmbient3 f x‖ ≤
      3 * coordinateValueGrowthConstant a b A C * ‖(x : GraphBase)‖ := by
  let p := (positiveExteriorBaseHomeomorph hR).symm x
  have hr : Real.exp (p.1.1 : ℝ) = ‖(x : GraphBase)‖ := by
    rw [← norm_exteriorBaseCylinderMap hR p.1]
    have hx := congrArg Subtype.val (positiveExteriorBaseMap_mapInv hR x)
    change exteriorBaseCylinderMap hR p.1 = (x : GraphBase) at hx
    exact congrArg norm hx
  have hc (i : Fin 3) : |ambientCoordinate i (positiveExteriorGraphAmbient3 f x)| ≤
      coordinateValueGrowthConstant a b A C * ‖(x : GraphBase)‖ := by
    rw [graph_eq_cylinder hR f x]
    simpa only [hr] using
      abs_exteriorGraphCylinderAmbient3_coordinate_le_exp_of_cartesianRegularResidual hR hA f hres p i
  let z := positiveExteriorGraphAmbient3 f x
  let B := coordinateValueGrowthConstant a b A C * ‖(x : GraphBase)‖
  have hB : 0 ≤ B := mul_nonneg (coordinateValueGrowthConstant_nonneg hA) (norm_nonneg _)
  have hsq (i : Fin 3) : (ambientCoordinate i z) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ambientCoordinate i z)) (hc i) 2
  have hn : ‖z‖ ^ 2 = (ambientCoordinate 0 z) ^ 2 +
      (ambientCoordinate 1 z) ^ 2 + (ambientCoordinate 2 z) ^ 2 := by
    simpa [ambientCoordinate, Fin.sum_univ_succ, add_assoc] using EuclideanSpace.real_norm_sq_eq z
  have hbound : ‖z‖ ≤ 3 * B := by
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg z]
  simpa only [z, B, mul_assoc] using hbound

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)

/-- Source geometric data for one regular end. Its height is only exterior
C², and its Euclidean frame may be chosen independently of the other ends.
There are no volume, tensor-transport or weighted-integrability fields. -/
structure ExteriorRegularGraphEnd where
  R : ℝ
  hR : 0 < R
  f : GraphBase → ℝ
  hf : ContDiffOn ℝ 2 f {x | R < ‖x‖}
  endSet : Set M
  endSet_open : IsOpen endSet
  chart : positiveExteriorBase R ≃ₜ endSet
  frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3
  immersion_chart : ∀ x, frame (F.toFun (chart x : M)) = positiveExteriorGraphAmbient3 f x
  chart_contMDiff_two : letI := positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (chart x : M))
  chart_isLocalDiffeomorph : letI := positiveExteriorBaseChartedSpace R
    IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (chart x : M))
  a : ℝ
  b : ℝ
  C : ℝ × ℝ
  A₀ : ℝ
  A₂ : ℝ
  Cslope : ℝ
  hA₀ : 0 ≤ A₀
  hA₂ : 0 ≤ A₂
  hCslope : 0 ≤ Cslope
  residual_value : ∀ x : exteriorBase R,
    |cartesianRegularResidual f a b C x.1| ≤ A₀ / ‖(x : GraphBase)‖ ^ 2
  residual_second : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b C) x.1 m| ≤
      A₂ * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4
  slope : ∀ x : exteriorBase R, ‖fderiv ℝ f x.1‖ ≤ Cslope

variable {F}

/-- An explicit containing-ball radius for the removed annulus in the
original ambient coordinates; the frame's translation is accounted for. -/
def ExteriorRegularGraphEnd.annulusBound (D : ExteriorRegularGraphEnd F) (S : ℝ) : ℝ :=
  3 * coordinateValueGrowthConstant D.a D.b D.A₀ D.C * S + ‖D.frame (0 : Ambient3)‖

theorem ExteriorRegularGraphEnd.norm_immersion_on_removed
    (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R ≤ S) {p : M}
    (hp : p ∈ D.endSet) (hremoved : p ∉ restrictedEnd hRS D.chart) :
    ‖F.toFun p‖ ≤ D.annulusBound S := by
  let x := D.chart.symm ⟨p, hp⟩
  have hx : (D.chart x : M) = p := by simp [x]
  have hrad : ‖(x : GraphBase)‖ ≤ S := by
    apply le_of_not_gt
    intro h
    exact hremoved (hx ▸ (mem_restrictedEnd_iff hRS D.chart x).mpr h)
  have hframe : D.frame (F.toFun p) = positiveExteriorGraphAmbient3 D.f x := by
    rw [← hx]
    exact D.immersion_chart x
  have hc : 0 ≤ coordinateValueGrowthConstant D.a D.b D.A₀ D.C :=
    coordinateValueGrowthConstant_nonneg D.hA₀
  calc
    ‖F.toFun p‖ = dist (D.frame (F.toFun p)) (D.frame (0 : Ambient3)) := by
      rw [D.frame.dist_map, dist_zero_right]
    _ ≤ ‖D.frame (F.toFun p)‖ + ‖D.frame (0 : Ambient3)‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le _ _
    _ = ‖positiveExteriorGraphAmbient3 D.f x‖ + ‖D.frame (0 : Ambient3)‖ := by rw [hframe]
    _ ≤ 3 * coordinateValueGrowthConstant D.a D.b D.A₀ D.C * ‖(x : GraphBase)‖ +
        ‖D.frame (0 : Ambient3)‖ :=
      add_le_add (norm_positiveGraph_le_radius D.hR D.hA₀ D.f D.residual_value x) le_rfl
    _ ≤ D.annulusBound S := by
      unfold ExteriorRegularGraphEnd.annulusBound
      exact add_le_add
        (mul_le_mul_of_nonneg_left hrad (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc)) le_rfl

/-- The original core together with compact preimages of balls containing
all discarded annuli. The original immersion is used for properness. -/
def enlargedCore {κ : Type*} (D : κ → ExteriorRegularGraphEnd F)
    (S : κ → ℝ) (K : Set M) : Set M :=
  K ∪ ⋃ e, F.toFun ⁻¹' Metric.closedBall (0 : Ambient3) ((D e).annulusBound (S e))

theorem isCompact_enlargedCore {κ : Type*} [Finite κ]
    (D : κ → ExteriorRegularGraphEnd F) (S : κ → ℝ)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K) :
    IsCompact (enlargedCore D S K) :=
  hK.union (isCompact_iUnion fun _e ↦ hproper.isCompact_preimage (isCompact_closedBall _ _))

/-- A finite-end cover survives restriction to arbitrary larger radii,
with the constructed enlarged core. Compactness is proved separately from
properness; it is not an input to this cover identity. -/
theorem enlargedCore_cover {κ : Type*}
    (D : κ → ExteriorRegularGraphEnd F) (S : κ → ℝ) (hRS : ∀ e, (D e).R ≤ S e)
    {K : Set M} (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) :
    enlargedCore D S K ∪ ⋃ e, restrictedEnd (hRS e) (D e).chart = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro p
  have hp : p ∈ K ∪ ⋃ e, (D e).endSet := by rw [hcover]; trivial
  rcases hp with hp | hp
  · exact Or.inl (Or.inl hp)
  · rcases Set.mem_iUnion.mp hp with ⟨e, he⟩
    by_cases hnew : p ∈ restrictedEnd (hRS e) (D e).chart
    · exact Or.inr (Set.mem_iUnion.mpr ⟨e, hnew⟩)
    · apply Or.inl
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨e, ?_⟩
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using
        (D e).norm_immersion_on_removed (hRS e) he hnew

/-- Properness constructs the replacement compact core for any finite
family of independently framed ends and any choice of larger radii. -/
theorem construct_compact_core_after_restricting_regular_ends {κ : Type*} [Finite κ]
    (D : κ → ExteriorRegularGraphEnd F) (S : κ → ℝ) (hRS : ∀ e, (D e).R ≤ S e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧
      K' ∪ ⋃ e, restrictedEnd (hRS e) (D e).chart = Set.univ := by
  refine ⟨enlargedCore D S K, isCompact_enlargedCore D S hproper hK, ?_,
    enlargedCore_cover D S hRS hcover⟩
  exact Set.subset_union_left

end SteklovLean.RegularEndCompactCore

/-- info: 'SteklovLean.RegularEndCompactCore.norm_positiveGraph_le_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.norm_positiveGraph_le_radius

/-- info: 'SteklovLean.RegularEndCompactCore.ExteriorRegularGraphEnd.annulusBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.ExteriorRegularGraphEnd.annulusBound

/-- info: 'SteklovLean.RegularEndCompactCore.ExteriorRegularGraphEnd.norm_immersion_on_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.ExteriorRegularGraphEnd.norm_immersion_on_removed

/-- info: 'SteklovLean.RegularEndCompactCore.enlargedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.enlargedCore

/-- info: 'SteklovLean.RegularEndCompactCore.isCompact_enlargedCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.isCompact_enlargedCore

/-- info: 'SteklovLean.RegularEndCompactCore.enlargedCore_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.enlargedCore_cover

/-- info: 'SteklovLean.RegularEndCompactCore.construct_compact_core_after_restricting_regular_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCompactCore.construct_compact_core_after_restricting_regular_ends
