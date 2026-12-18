module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndSmoothParametrization
public import Mathlib.Geometry.Manifold.Immersion

@[expose] public section

/-!
# A concrete `C2Immersion`: the exterior graph over the punctured plane

The entire coordinate-Hessian / semantic-triple chain of this repository is parameterized over an
abstract `C2Immersion` that, prior to this file, was **never instantiated**.  This file supplies a
genuine, non-degenerate witness: for any `C²` height function `f : ℝ² → ℝ` and any radius `R`, the
graph parametrization

  `positiveExteriorGraphAmbient3 f : positiveExteriorBase R → Ambient3`,  `x ↦ (x, f x)`,

of the open exterior base `{ R < ‖x‖, 1 < ‖x‖ } ⊆ ℝ²` is a genuine Mathlib `IsImmersion` into
Euclidean three-space, and hence assembles into a concrete `C2Immersion`.

The witness is honest and non-degenerate:
* the domain is a genuine open 2-manifold (the punctured/exterior plane), never empty;
* the map is a genuine embedding of a graph, never a constant map or a degenerate carrier;
* `f` is an *arbitrary* `C²` function, so this is the general exterior graph, not a special
  collapsed case (the flat plane `f = 0`, the catenoid graph, etc. are all instances).

The immersion proof uses the standard normal form: the ambient "straightening" diffeomorphism
`(x, z) ↦ (x, z - f x)` carries the graph onto the coordinate plane `{z = 0}`, and reading `f` in
the two charts (the open-subtype chart on the base, the straightening chart on `ℝ³`) exhibits it as
the inclusion `u ↦ (u, 0)`.  No Sobolev membership, minimality, or regular-end estimate is used or
claimed here; those are the separate obligations of the downstream graph-datum machinery.
-/

open Bundle MeasureTheory Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SteklovLean.ExteriorGraphImmersionWitness

set_option linter.style.haveILetI false

open SteklovLean.ImmersionCoordinates
open SteklovLean.RegularEndGraph
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndFirstDerivativeCompatibility
open SteklovLean.RegularEndSmoothParametrization

/-- The planar model space `ℝ²` with its `L²` (Euclidean) product norm, as used by the graph
machinery. -/
abbrev Base := WithLp 2 (ℝ × ℝ)

/-- The coordinate-preserving linear equivalence `ℝ² × ℝ ≃L ℝ³` under which the graph map is
literally `x ↦ (x, f x)`.  It is the composite of the `L²` product splitting of the nested graph
ambient space with the isometric reading `GraphAmbient ≃ Ambient3`. -/
def Lce : (Base × ℝ) ≃L[ℝ] Ambient3 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Base ℝ).symm.trans
    graphAmbientAmbient3LinearIsometryEquiv.toContinuousLinearEquiv

theorem Lce_apply (p : Base × ℝ) :
    Lce p = graphAmbientToAmbient3 ((WithLp.prodContinuousLinearEquiv 2 ℝ Base ℝ).symm p) :=
  rfl

/-- The graph parametrization is exactly `Lce` applied to `(x, f x)`. -/
theorem positiveExteriorGraphAmbient3_eq_Lce {R : ℝ} (f : Base → ℝ) (x : positiveExteriorBase R) :
    positiveExteriorGraphAmbient3 f x = Lce (x.1, f x.1) :=
  rfl

/-! ### The ambient straightening diffeomorphism -/

/-- The linear-side shear `(u, t) ↦ (u, t - f u)`. -/
def shearFun (f : Base → ℝ) : Base × ℝ → Base × ℝ := fun p => (p.1, p.2 - f p.1)

/-- The inverse shear `(u, t) ↦ (u, t + f u)`. -/
def unshearFun (f : Base → ℝ) : Base × ℝ → Base × ℝ := fun p => (p.1, p.2 + f p.1)

@[simp] theorem unshearFun_shearFun (f : Base → ℝ) (p : Base × ℝ) :
    unshearFun f (shearFun f p) = p := by
  simp [unshearFun, shearFun]

@[simp] theorem shearFun_unshearFun (f : Base → ℝ) (p : Base × ℝ) :
    shearFun f (unshearFun f p) = p := by
  simp [unshearFun, shearFun]

theorem contDiff_shearFun {f : Base → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (shearFun f) :=
  contDiff_fst.prodMk (contDiff_snd.sub (hf.comp contDiff_fst))

theorem contDiff_unshearFun {f : Base → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (unshearFun f) :=
  contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))

/-- The ambient straightening map `z ↦ Lce (shear (Lce⁻¹ z))`: in coordinates `(x, z) ↦ (x, z - f x)`.
It carries the graph of `f` onto the plane `{third coordinate = 0}`. -/
def straightenFun (f : Base → ℝ) : Ambient3 → Ambient3 := fun z => Lce (shearFun f (Lce.symm z))

/-- Its inverse. -/
def unstraightenFun (f : Base → ℝ) : Ambient3 → Ambient3 :=
  fun z => Lce (unshearFun f (Lce.symm z))

theorem contDiff_straightenFun {f : Base → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (straightenFun f) :=
  Lce.contDiff.comp ((contDiff_shearFun hf).comp Lce.symm.contDiff)

theorem contDiff_unstraightenFun {f : Base → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (unstraightenFun f) :=
  Lce.contDiff.comp ((contDiff_unshearFun hf).comp Lce.symm.contDiff)

@[simp] theorem unstraightenFun_straightenFun (f : Base → ℝ) (z : Ambient3) :
    unstraightenFun f (straightenFun f z) = z := by
  simp [unstraightenFun, straightenFun]

@[simp] theorem straightenFun_unstraightenFun (f : Base → ℝ) (z : Ambient3) :
    straightenFun f (unstraightenFun f z) = z := by
  simp [unstraightenFun, straightenFun]

/-- The straightening map on the graph: `straighten (Lce (u, f u)) = Lce (u, 0)`. -/
theorem straightenFun_Lce (f : Base → ℝ) (u : Base) :
    straightenFun f (Lce (u, f u)) = Lce (u, 0) := by
  simp [straightenFun, shearFun]

/-- The ambient straightening diffeomorphism as an open partial homeomorphism defined on all of
`ℝ³`. -/
def straightenChart (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    OpenPartialHomeomorph Ambient3 Ambient3 where
  toFun := straightenFun f
  invFun := unstraightenFun f
  source := univ
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun z _ => unstraightenFun_straightenFun f z
  right_inv' := fun z _ => straightenFun_unstraightenFun f z
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (contDiff_straightenFun hf).continuous.continuousOn
  continuousOn_invFun := (contDiff_unstraightenFun hf).continuous.continuousOn

@[simp] theorem straightenChart_coe (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    ⇑(straightenChart f hf) = straightenFun f := rfl

@[simp] theorem straightenChart_symm_coe (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    ⇑(straightenChart f hf).symm = unstraightenFun f := rfl

@[simp] theorem straightenChart_source (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    (straightenChart f hf).source = univ := rfl

@[simp] theorem straightenChart_target (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    (straightenChart f hf).target = univ := rfl

theorem straightenChart_mem_maximalAtlas (f : Base → ℝ) (hf : ContDiff ℝ 2 f) :
    straightenChart f hf ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient3) 2 Ambient3 := by
  rw [IsManifold.mem_maximalAtlas_iff]
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · -- forward direction is `C²`
    have : ContDiffOn ℝ 2 (straightenFun f) univ := (contDiff_straightenFun hf).contDiffOn
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      straightenChart_coe, Function.comp] using this
  · -- inverse direction is `C²`
    have : ContDiffOn ℝ 2 (unstraightenFun f) univ := (contDiff_unstraightenFun hf).contDiffOn
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      straightenChart_symm_coe, Function.comp] using this

/-! ### The graph parametrization is a genuine immersion -/

/-- The exterior graph parametrization is continuous. -/
theorem continuous_positiveExteriorGraphAmbient3 {R : ℝ} {f : Base → ℝ} (hf : Continuous f) :
    Continuous (positiveExteriorGraphAmbient3 f : positiveExteriorBase R → Ambient3) :=
  continuous_graphAmbientToAmbient3.comp ((continuous_graphMap hf).comp continuous_subtype_val)

/-- **The concrete immersion.** For any `C²` height `f` and radius `R`, the graph parametrization
`x ↦ (x, f x)` of the open exterior base is a genuine `IsImmersion` into Euclidean three-space. -/
theorem positiveExteriorGraphAmbient3_isImmersion {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    IsImmersion positiveExteriorGraphModel 𝓘(ℝ, Ambient3) 2
      (positiveExteriorGraphAmbient3 (R := R) f) := by
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  haveI : IsManifold positiveExteriorGraphModel 2 (positiveExteriorBase R) :=
    (positiveExteriorBase_isManifold R).of_le (by norm_num)
  refine IsImmersionOfComplement.isImmersion (F := ℝ) (fun x => ?_)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((continuous_positiveExteriorGraphAmbient3 hf.continuous).continuousAt) Lce
    (chartAt Base x) (straightenChart f hf) (mem_chart_source _ x) (mem_univ _)
    (IsManifold.chart_mem_maximalAtlas x) (straightenChart_mem_maximalAtlas f hf) ?_
  intro u hu
  have hchart : ⇑(chartAt Base x) = (Subtype.val : positiveExteriorBase R → Base) :=
    Topology.IsOpenEmbedding.singletonChartedSpace_chartAt_eq
      (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  have hu' : u ∈ (chartAt Base x).target := by
    simpa only [positiveExteriorGraphModel, OpenPartialHomeomorph.extend_target',
      modelWithCornersSelf_coe, Set.image_id] using hu
  have hval : ((chartAt Base x).symm u : Base) = u := by
    have := (chartAt Base x).right_inv hu'
    rwa [hchart] at this
  simp only [positiveExteriorGraphModel, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_eq, straightenChart_coe]
  rw [positiveExteriorGraphAmbient3_eq_Lce]
  show straightenFun f (Lce (((chartAt Base x).symm u : Base), f ((chartAt Base x).symm u : Base)))
    = Lce (u, 0)
  rw [hval, straightenFun_Lce]

/-- **A concrete `C2Immersion`.** The exterior graph of any `C²` height function assembles into a
genuine `C2Immersion` of the open exterior base into Euclidean three-space. -/
def exteriorGraphC2Immersion {R : ℝ} {f : Base → ℝ} (hf : ContDiff ℝ 2 f) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    C2Immersion (M := positiveExteriorBase R) positiveExteriorGraphModel :=
  letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  { toFun := positiveExteriorGraphAmbient3 (R := R) f
    isImmersion := positiveExteriorGraphAmbient3_isImmersion hf }

/-- The concrete `C2Immersion` is genuinely inhabited: e.g. the flat exterior plane `f = 0` and,
more interestingly, any `C²` graph over the exterior of a disc.  In particular the `C2Immersion`
interface — abstract and never instantiated in the rest of the repository — is not vacuous. -/
theorem nonempty_C2Immersion (R : ℝ) :
    letI : ChartedSpace Base (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
    Nonempty (C2Immersion (M := positiveExteriorBase R) positiveExteriorGraphModel) :=
  ⟨exteriorGraphC2Immersion (R := R) (f := fun _ => 0) contDiff_const⟩

end SteklovLean.ExteriorGraphImmersionWitness

section AxiomCheck

/-- info: 'SteklovLean.ExteriorGraphImmersionWitness.positiveExteriorGraphAmbient3_isImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphImmersionWitness.positiveExteriorGraphAmbient3_isImmersion

/-- info: 'SteklovLean.ExteriorGraphImmersionWitness.exteriorGraphC2Immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphImmersionWitness.exteriorGraphC2Immersion

/-- info: 'SteklovLean.ExteriorGraphImmersionWitness.nonempty_C2Immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorGraphImmersionWitness.nonempty_C2Immersion

end AxiomCheck
