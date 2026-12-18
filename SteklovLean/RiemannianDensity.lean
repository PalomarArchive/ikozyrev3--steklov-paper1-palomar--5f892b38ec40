module

public import SteklovLean.GramDeterminant
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

open Matrix Module MeasureTheory MeasureTheory.Measure Bundle

noncomputable section

/-! ## 1. The square root of the Gram determinant is a density -/

namespace LinearMap.BilinForm

variable {M n : Type*} [AddCommGroup M] [Module ℝ M] [Fintype n] [DecidableEq n]

theorem sqrt_det_toMatrix_basis_change (b c : Module.Basis n ℝ M)
    (B : _root_.LinearMap.BilinForm ℝ M) :
    Real.sqrt (_root_.LinearMap.BilinForm.toMatrix c B).det
      = |(b.toMatrix c).det| * Real.sqrt (_root_.LinearMap.BilinForm.toMatrix b B).det := by
  rw [det_toMatrix_basis_change b c B, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end LinearMap.BilinForm

/-! ## 2. The matrix of the metric in a basis is the Gram matrix -/

namespace LinearMap.BilinForm

variable {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype n] [DecidableEq n]

theorem toMatrix_toBilinForm_eq_gram (v : Module.Basis n ℝ E) (f : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ x y, inner ℝ x y = f x y) :
    _root_.LinearMap.BilinForm.toMatrix v f.toBilinForm = Matrix.gram ℝ (⇑v) := by
  ext i j
  rw [_root_.LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
    Matrix.gram_apply, hf]

theorem posDef_toMatrix_toBilinForm (v : Module.Basis n ℝ E) (f : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ x y, inner ℝ x y = f x y) :
    (_root_.LinearMap.BilinForm.toMatrix v f.toBilinForm).PosDef := by
  rw [toMatrix_toBilinForm_eq_gram v f hf]
  exact Matrix.posDef_gram_of_linearIndependent v.linearIndependent

theorem det_toMatrix_toBilinForm_pos (v : Module.Basis n ℝ E) (f : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ x y, inner ℝ x y = f x y) :
    0 < (_root_.LinearMap.BilinForm.toMatrix v f.toBilinForm).det :=
  (posDef_toMatrix_toBilinForm v f hf).det_pos

end LinearMap.BilinForm

/-! ## 3. `√det g` is the volume of the unit cell -/

theorem volume_parallelepiped_eq_sqrt_det_gram {E n : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype n] [DecidableEq n] (v : Module.Basis n ℝ E) :
    volume (parallelepiped ⇑v) = ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ (⇑v)).det) := by
  classical
  have hcard : Fintype.card n = Module.finrank ℝ E := (Module.finrank_eq_card_basis v).symm
  let e : Fin (Module.finrank ℝ E) ≃ n := (Fintype.equivFinOfCardEq hcard).symm
  let b : OrthonormalBasis n ℝ E := (stdOrthonormalBasis ℝ E).reindex e
  let f : E →ₗ[ℝ] E := b.toBasis.constr ℝ (⇑v)
  have hfb : ∀ i, f (b i) = v i := by
    intro i
    have h := b.toBasis.constr_basis ℝ (⇑v) i
    rw [OrthonormalBasis.coe_toBasis] at h
    exact h
  have himg : f '' parallelepiped (⇑b) = parallelepiped (⇑v) := by
    rw [image_parallelepiped]; congr 1; ext i; exact hfb i
  have hdet : (Matrix.gram ℝ (⇑v)).det = f.normDet ^ 2 := by
    have h := f.normDet_sq_eq_det_gram b
    have h2 : (Matrix.gram ℝ (f <| b ·)) = Matrix.gram ℝ (⇑v) := by congr 1; ext i; exact hfb i
    rw [h2] at h
    exact_mod_cast h.symm
  rw [← himg, addHaar_image_linearMap volume f, b.volume_parallelepiped, mul_one, hdet,
    Real.sqrt_sq f.normDet_nonneg, LinearMap.normDet_eq_abs_det]

/-! ## 4. The Riemannian density of a frame -/

namespace Bundle.RiemannianMetric

variable {B : Type*} {E : B → Type*}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]

/-- The fibrewise bilinear form of a Riemannian metric. -/
def bilinForm (g : RiemannianMetric E) (b : B) : LinearMap.BilinForm ℝ (E b) :=
  (g.inner b).toBilinForm

@[simp] theorem bilinForm_apply (g : RiemannianMetric E) (b : B) (v w : E b) :
    g.bilinForm b v w = g.inner b v w := rfl

variable [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [h : RiemannianBundle E] {n : Type*} [Fintype n] [DecidableEq n] {b : B}

theorem toMatrix_bilinForm_eq_gram (v : Module.Basis n ℝ (E b)) :
    LinearMap.BilinForm.toMatrix v (h.g.bilinForm b) = Matrix.gram ℝ (⇑v) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Matrix.gram_apply]
  rfl

theorem posDef_toMatrix_bilinForm (v : Module.Basis n ℝ (E b)) :
    (LinearMap.BilinForm.toMatrix v (h.g.bilinForm b)).PosDef := by
  rw [toMatrix_bilinForm_eq_gram v]
  exact Matrix.posDef_gram_of_linearIndependent v.linearIndependent

theorem det_toMatrix_bilinForm_pos (v : Module.Basis n ℝ (E b)) :
    0 < (LinearMap.BilinForm.toMatrix v (h.g.bilinForm b)).det :=
  (posDef_toMatrix_bilinForm v).det_pos

/-- `√det g` read in the frame `v`. -/
def density (v : Module.Basis n ℝ (E b)) : ℝ :=
  Real.sqrt (LinearMap.BilinForm.toMatrix v (h.g.bilinForm b)).det

theorem density_pos (v : Module.Basis n ℝ (E b)) : 0 < density v :=
  Real.sqrt_pos.mpr (det_toMatrix_bilinForm_pos v)

omit [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)] in
theorem density_basis_change (v w : Module.Basis n ℝ (E b)) :
    density w = |(v.toMatrix w).det| * density v :=
  LinearMap.BilinForm.sqrt_det_toMatrix_basis_change v w _

theorem density_eq_one_of_orthonormal (v : Module.Basis n ℝ (E b))
    (hv : Orthonormal ℝ (⇑v)) : density v = 1 := by
  rw [density, toMatrix_bilinForm_eq_gram, Matrix.gram_eq_one_iff_orthonormal.mpr hv,
    Matrix.det_one, Real.sqrt_one]

theorem volume_parallelepiped_eq_density [FiniteDimensional ℝ (E b)] [MeasurableSpace (E b)]
    [BorelSpace (E b)] (v : Module.Basis n ℝ (E b)) :
    volume (parallelepiped ⇑v) = ENNReal.ofReal (density v) := by
  rw [density, toMatrix_bilinForm_eq_gram, volume_parallelepiped_eq_sqrt_det_gram]

end Bundle.RiemannianMetric

section AxiomCheck
/-- info: 'LinearMap.BilinForm.sqrt_det_toMatrix_basis_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.sqrt_det_toMatrix_basis_change
/-- info: 'LinearMap.BilinForm.toMatrix_toBilinForm_eq_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.toMatrix_toBilinForm_eq_gram
/-- info: 'LinearMap.BilinForm.det_toMatrix_toBilinForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.BilinForm.det_toMatrix_toBilinForm_pos
/-- info: 'volume_parallelepiped_eq_sqrt_det_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms volume_parallelepiped_eq_sqrt_det_gram
/-- info: 'Bundle.RiemannianMetric.toMatrix_bilinForm_eq_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bundle.RiemannianMetric.toMatrix_bilinForm_eq_gram
/-- info: 'Bundle.RiemannianMetric.density_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bundle.RiemannianMetric.density_pos
/-- info: 'Bundle.RiemannianMetric.density_basis_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bundle.RiemannianMetric.density_basis_change
/-- info: 'Bundle.RiemannianMetric.volume_parallelepiped_eq_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bundle.RiemannianMetric.volume_parallelepiped_eq_density
end AxiomCheck
