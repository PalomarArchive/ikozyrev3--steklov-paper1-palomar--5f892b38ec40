module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section

/-! Exact affine normalization and smooth pullback of an actual local chart. -/
noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.AffineNormalizedChartPullback
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def affine (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0) : E ≃ₜ F where
  toFun y := t⁻¹ • L (y-x)
  invFun z := x+L.symm (t • z)
  left_inv y := by simp [← map_smul,ht]
  right_inv z := by simp [ht]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem affine_apply (L : E ≃L[ℝ] F) (x y : E) (t : ℝ) (ht : t ≠ 0) :
    affine L x t ht y = t⁻¹ • L (y-x) := rfl

theorem affine_symm_apply (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0) (z : F) :
    (affine L x t ht).symm z = x+L.symm (t • z) := rfl

theorem affine_contDiff (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0) :
    ContDiff ℝ ∞ (affine L x t ht) := by
  change ContDiff ℝ ∞ (fun y ↦ t⁻¹ • L (y-x))
  fun_prop

theorem affine_symm_contDiff (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0) :
    ContDiff ℝ ∞ (affine L x t ht).symm := by
  change ContDiff ℝ ∞ (fun z ↦ x+L.symm (t • z))
  fun_prop

theorem affine_hasFDerivAt (L : E ≃L[ℝ] F) (x y : E) (t : ℝ) (ht : t ≠ 0) :
    HasFDerivAt (affine L x t ht) (t⁻¹ • (L : E →L[ℝ] F)) y := by
  change HasFDerivAt (fun z ↦ t⁻¹ • L (z-x)) _ y
  convert (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_smul t⁻¹ using 1 <;> simp [Function.comp_def,Pi.smul_apply]
  rfl

def pullback (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) : OpenPartialHomeomorph E G :=
  (affine L x t ht).toOpenPartialHomeomorph.trans e

theorem source_eq (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) :
    (pullback L x t ht e).source = (affine L x t ht) ⁻¹' e.source := by
  simp [pullback,OpenPartialHomeomorph.trans_source]

theorem target_eq (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) : (pullback L x t ht e).target = e.target := by
  simp [pullback,OpenPartialHomeomorph.trans_target]

theorem smooth (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (pullback L x t ht e) (pullback L x t ht e).source ∧
    ContDiffOn ℝ ∞ (pullback L x t ht e).symm (pullback L x t ht e).target := by
  constructor
  · change ContDiffOn ℝ ∞ (e ∘ affine L x t ht) _
    apply he.comp (affine_contDiff L x t ht).contDiffOn
    intro y hy
    rwa [source_eq] at hy
  · rw [target_eq]
    change ContDiffOn ℝ ∞ ((affine L x t ht).symm ∘ e.symm) e.target
    exact (affine_symm_contDiff L x t ht).comp_contDiffOn hi

theorem pullback_apply (L : E ≃L[ℝ] F) (x y : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) :
    pullback L x t ht e y = e (t⁻¹ • L (y-x)) := rfl

theorem pullback_symm_apply (L : E ≃L[ℝ] F) (x : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) (z : G) :
    (pullback L x t ht e).symm z = x+L.symm (t • e.symm z) := rfl

theorem pullback_hasFDerivAt (L : E ≃L[ℝ] F) (x y : E) (t : ℝ) (ht : t ≠ 0)
    (e : OpenPartialHomeomorph F G) (D : F →L[ℝ] G)
    (he : HasFDerivAt e D (t⁻¹ • L (y-x))) :
    HasFDerivAt (pullback L x t ht e) (D.comp (t⁻¹ • (L : E →L[ℝ] F))) y :=
  he.comp y (affine_hasFDerivAt L x y t ht)

end SteklovLean.AffineNormalizedChartPullback
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine_apply
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine_symm_apply
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine_contDiff
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine_symm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine_symm_contDiff
/-- info: 'SteklovLean.AffineNormalizedChartPullback.affine_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.affine_hasFDerivAt
/-- info: 'SteklovLean.AffineNormalizedChartPullback.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.source_eq
/-- info: 'SteklovLean.AffineNormalizedChartPullback.target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.target_eq
/-- info: 'SteklovLean.AffineNormalizedChartPullback.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.smooth
/-- info: 'SteklovLean.AffineNormalizedChartPullback.pullback_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.pullback_apply
/-- info: 'SteklovLean.AffineNormalizedChartPullback.pullback_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.pullback_symm_apply
/-- info: 'SteklovLean.AffineNormalizedChartPullback.pullback_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineNormalizedChartPullback.pullback_hasFDerivAt
