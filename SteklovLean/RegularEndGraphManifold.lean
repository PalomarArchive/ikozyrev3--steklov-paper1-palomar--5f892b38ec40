module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import SteklovLean.RegularEndGraph

@[expose] public section

/-!
# The open manifold carrier of an exterior graph domain

The paper's regular end is parametrized on the open exterior base `R < ‖X‖`.  This file gives that
actual subtype the standard open-subset smooth-manifold structure inherited from the Euclidean
base.  It does not put a manifold structure on the ambient graph image, construct an induced
Riemannian metric, prove an area formula, or identify the carrier with a paper end.
-/

noncomputable section

open scoped Manifold ContDiff

namespace SteklovLean.RegularEndGraph

abbrev exteriorGraphBaseModel := WithLp 2 (ℝ × ℝ)

abbrev exteriorGraphAmbientModel := WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)

theorem isOpen_exteriorBase_set (R : ℝ) :
    IsOpen {x : exteriorGraphBaseModel | R < ‖x‖} := by
  exact isOpen_lt continuous_const continuous_norm

instance exteriorBase_nonempty (R : ℝ) : Nonempty (exteriorBase R) := by
  let r : ℝ := max R 1 + 1
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hR : R < r := by
    dsimp [r]
    linarith [le_max_left R 1]
  refine ⟨⟨polarBase r 0, ?_⟩⟩
  rw [norm_polarBase r 0 hr]
  exact hR

theorem isOpen_exteriorAmbient_set (R : ℝ) :
    IsOpen {z : exteriorGraphAmbientModel | R < ‖graphBaseProjection z‖} := by
  exact isOpen_lt continuous_const
    (continuous_norm.comp continuous_graphBaseProjection)

instance exteriorAmbient_nonempty (R : ℝ) : Nonempty (exteriorAmbientBase R) := by
  let r : ℝ := max R 1 + 1
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hR : R < r := by
    dsimp [r]
    linarith [le_max_left R 1]
  let x : exteriorBase R := ⟨polarBase r 0, by
    rw [norm_polarBase r 0 hr]
    exact hR⟩
  exact ⟨exteriorGraphMapToAmbient (fun _ ↦ 0) x⟩

def exteriorGraphModel : ModelWithCorners ℝ exteriorGraphBaseModel exteriorGraphBaseModel :=
  modelWithCornersSelf ℝ exteriorGraphBaseModel

def exteriorAmbientChartedSpace (R : ℝ) :
    ChartedSpace exteriorGraphAmbientModel (exteriorAmbientBase R) :=
  letI : Nonempty {z : exteriorGraphAmbientModel //
      z ∈ {z | R < ‖graphBaseProjection z‖}} := by
    exact exteriorAmbient_nonempty R
  (isOpen_exteriorAmbient_set R).isOpenEmbedding_subtypeVal.singletonChartedSpace

/-- The standard charted-space structure on the open exterior base subtype. -/
@[instance_reducible] noncomputable def exteriorBaseChartedSpace (R : ℝ) :
    ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
  letI : Nonempty {x : exteriorGraphBaseModel // x ∈ {x | R < ‖x‖}} := by
    exact exteriorBase_nonempty R
  (isOpen_exteriorBase_set R).isOpenEmbedding_subtypeVal.singletonChartedSpace

/-- The exterior base subtype is a smooth manifold with boundaryless Euclidean model. -/
theorem exteriorBase_isManifold (R : ℝ) :
    letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
      exteriorBaseChartedSpace R
    IsManifold exteriorGraphModel (↑(⊤ : ℕ∞) : WithTop ℕ∞) (exteriorBase R) := by
  letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
    exteriorBaseChartedSpace R
  letI : Nonempty {x : exteriorGraphBaseModel // x ∈ {x | R < ‖x‖}} := by
    exact exteriorBase_nonempty R
  exact (isOpen_exteriorBase_set R).isOpenEmbedding_subtypeVal.isManifold_singleton

/-- Smoothness of the graph parametrization is inherited from smoothness of its supplied height.
This remains a parametrized Euclidean graph statement; it does not construct an intrinsic graph
surface or an induced Riemannian metric. -/
theorem contMDiff_exteriorGraphMap {R : ℝ} {n : WithTop ℕ∞}
    {f : exteriorBase R → ℝ}
    : letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
        exteriorBaseChartedSpace R
      ContMDiff exteriorGraphModel (modelWithCornersSelf ℝ ℝ) n f →
        ContMDiff exteriorGraphModel
          (modelWithCornersSelf ℝ (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) n
          (exteriorGraphMap f) := by
  letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
    exteriorBaseChartedSpace R
  letI : Nonempty {x : exteriorGraphBaseModel // x ∈ {x | R < ‖x‖}} := by
    exact exteriorBase_nonempty R
  intro hf
  have hval : ContMDiff exteriorGraphModel (modelWithCornersSelf ℝ exteriorGraphBaseModel) n
      (fun x : exteriorBase R ↦ (x : exteriorGraphBaseModel)) := by
    exact contMDiff_isOpenEmbedding
      (I := exteriorGraphModel) (n := n)
      (isOpen_exteriorBase_set R).isOpenEmbedding_subtypeVal
  have hpair : ContMDiff exteriorGraphModel
      (modelWithCornersSelf ℝ (exteriorGraphBaseModel × ℝ)) n
      (fun x : exteriorBase R ↦ ((x : exteriorGraphBaseModel), f x)) :=
    hval.prodMk_space hf
  have he : ContMDiff (modelWithCornersSelf ℝ (exteriorGraphBaseModel × ℝ))
      (modelWithCornersSelf ℝ (WithLp 2 (exteriorGraphBaseModel × ℝ))) n
      (WithLp.prodContinuousLinearEquiv 2 ℝ exteriorGraphBaseModel ℝ).symm :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ exteriorGraphBaseModel ℝ).symm.toContinuousLinearMap.contMDiff
  change ContMDiff exteriorGraphModel
    (modelWithCornersSelf ℝ (WithLp 2 (exteriorGraphBaseModel × ℝ))) n
    ((WithLp.prodContinuousLinearEquiv 2 ℝ exteriorGraphBaseModel ℝ).symm ∘
      fun x : exteriorBase R ↦ ((x : exteriorGraphBaseModel), f x))
  exact he.comp hpair

/-- The smooth graph map takes values smoothly in the relative ambient exterior subtype. -/
theorem contMDiff_exteriorGraphMapToAmbient {R : ℝ} {n : WithTop ℕ∞}
    {f : exteriorBase R → ℝ} :
    letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
        exteriorBaseChartedSpace R
    letI : ChartedSpace exteriorGraphAmbientModel (exteriorAmbientBase R) :=
        exteriorAmbientChartedSpace R
    ∀ (_hf : ContMDiff exteriorGraphModel (modelWithCornersSelf ℝ ℝ) n f),
        ContMDiff exteriorGraphModel (modelWithCornersSelf ℝ exteriorGraphAmbientModel) n
          (exteriorGraphMapToAmbient f) := by
  letI : ChartedSpace exteriorGraphBaseModel (exteriorBase R) :=
    exteriorBaseChartedSpace R
  letI : ChartedSpace exteriorGraphAmbientModel (exteriorAmbientBase R) :=
    exteriorAmbientChartedSpace R
  letI : Nonempty {z : exteriorGraphAmbientModel //
      z ∈ {z | R < ‖graphBaseProjection z‖}} := by
    exact exteriorAmbient_nonempty R
  intro hf
  apply ContMDiff.of_comp_isOpenEmbedding
    (I := exteriorGraphModel) (I' := modelWithCornersSelf ℝ exteriorGraphAmbientModel)
    (n := n) (h' := (isOpen_exteriorAmbient_set R).isOpenEmbedding_subtypeVal)
  change ContMDiff exteriorGraphModel
    (modelWithCornersSelf ℝ exteriorGraphAmbientModel) n
    ((Subtype.val : exteriorAmbientBase R → exteriorGraphAmbientModel) ∘
      exteriorGraphMapToAmbient f)
  simpa [Function.comp_def, exteriorGraphMapToAmbient] using contMDiff_exteriorGraphMap hf

end SteklovLean.RegularEndGraph

section AxiomCheck

/-- info: 'SteklovLean.RegularEndGraph.isOpen_exteriorBase_set' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.isOpen_exteriorBase_set

/-- info: 'SteklovLean.RegularEndGraph.exteriorBase_nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.exteriorBase_nonempty

/-- info: 'SteklovLean.RegularEndGraph.exteriorBase_isManifold' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.exteriorBase_isManifold

/-- info: 'SteklovLean.RegularEndGraph.contMDiff_exteriorGraphMap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.contMDiff_exteriorGraphMap

/-- info: 'SteklovLean.RegularEndGraph.isOpen_exteriorAmbient_set' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.isOpen_exteriorAmbient_set

/-- info: 'SteklovLean.RegularEndGraph.exteriorAmbient_nonempty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.exteriorAmbient_nonempty

/-- info: 'SteklovLean.RegularEndGraph.exteriorAmbientChartedSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.exteriorAmbientChartedSpace

/-- info: 'SteklovLean.RegularEndGraph.contMDiff_exteriorGraphMapToAmbient' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraph.contMDiff_exteriorGraphMapToAmbient

end AxiomCheck
