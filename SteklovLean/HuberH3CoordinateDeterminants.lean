module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

/-! H3: determinant signs for chart maps between differently presented
two-dimensional real vector spaces. -/

noncomputable section
set_option autoImplicit false
open Module
open scoped Topology

namespace SteklovLean.HuberH3CoordinateDeterminants

variable {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The determinant of a linear map computed in specified source and target
bases. This keeps the orientation convention explicit when the carriers
differ, as they do for an isothermal chart from model coordinates to `ℝ²`. -/
def coordinateDeterminant {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (L : V →ₗ[ℝ] W) : ℝ :=
  (LinearMap.toMatrix bV bW L).det

/-- Coordinate determinants multiply under composition, with each intermediate
basis visible in the statement. -/
theorem coordinateDeterminant_comp
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (bX : Basis (Fin 2) ℝ X) (L : W →ₗ[ℝ] X) (K : V →ₗ[ℝ] W) :
    coordinateDeterminant bV bX (L.comp K) =
      coordinateDeterminant bW bX L * coordinateDeterminant bV bW K := by
  simp [coordinateDeterminant, LinearMap.toMatrix_comp bV bW bX L K,
    Matrix.det_mul]

/-- The coordinate determinant of the actual derivative of a composition
is the product of the two coordinate determinants. -/
theorem coordinateDeterminant_fderiv_comp_pos_of_pos
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (bX : Basis (Fin 2) ℝ X) {f : W → X} {g : V → W} {x : V}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (hdf : 0 < coordinateDeterminant bW bX
      (fderiv ℝ f (g x)).toLinearMap)
    (hdg : 0 < coordinateDeterminant bV bW
      (fderiv ℝ g x).toLinearMap) :
    0 < coordinateDeterminant bV bX
      (fderiv ℝ (f ∘ g) x).toLinearMap := by
  rw [fderiv_comp x hf hg, ContinuousLinearMap.toLinearMap_comp,
    coordinateDeterminant_comp bV bW bX]
  exact mul_pos hdf hdg

/-- A local inverse between two-dimensional coordinate spaces inherits the
positive orientation of the forward map. The determinant on each side is
computed in the stated source and target bases. -/
theorem coordinateDeterminant_fderiv_localInverse_pos_of_pos
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    {f : V → W} {g : W → V} {x : W}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (hfg : (f ∘ g) =ᶠ[𝓝 x] fun y => y)
    (hdf : 0 < coordinateDeterminant bV bW
      (fderiv ℝ f (g x)).toLinearMap) :
    0 < coordinateDeterminant bW bV (fderiv ℝ g x).toLinearMap := by
  have hchain := fderiv_comp x hf hg
  have hid : fderiv ℝ (f ∘ g) x = ContinuousLinearMap.id ℝ W := by
    rw [hfg.fderiv_eq]
    simp
  rw [hid] at hchain
  have hdet := congrArg
    (fun L : W →L[ℝ] W =>
      coordinateDeterminant bW bW L.toLinearMap) hchain
  rw [ContinuousLinearMap.toLinearMap_comp,
    coordinateDeterminant_comp bW bV bW
      (fderiv ℝ f (g x)).toLinearMap
      (fderiv ℝ g x).toLinearMap] at hdet
  have hidet : coordinateDeterminant bW bW
      (ContinuousLinearMap.id ℝ W).toLinearMap = 1 := by
    simp [coordinateDeterminant, LinearMap.toMatrix_id]
  rw [hidet] at hdet
  have hprod : coordinateDeterminant bV bW
      (fderiv ℝ f (g x)).toLinearMap *
      coordinateDeterminant bW bV (fderiv ℝ g x).toLinearMap = 1 := hdet.symm
  by_contra hnot
  have hnonpos : coordinateDeterminant bW bV
      (fderiv ℝ g x).toLinearMap ≤ 0 := le_of_not_gt hnot
  have hmul := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdf) hnonpos
  rw [hprod] at hmul
  norm_num at hmul

/-- A differentiable local left inverse forces the forward coordinate
determinant to be nonzero, without making any orientation claim. -/
theorem coordinateDeterminant_fderiv_localInverse_ne_zero
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    {f : V → W} {g : W → V} {x : W}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (hfg : (f ∘ g) =ᶠ[𝓝 x] fun y => y) :
    coordinateDeterminant bV bW
      (fderiv ℝ f (g x)).toLinearMap ≠ 0 := by
  have hchain := fderiv_comp x hf hg
  have hid : fderiv ℝ (f ∘ g) x = ContinuousLinearMap.id ℝ W := by
    rw [hfg.fderiv_eq]
    simp
  rw [hid] at hchain
  have hdet := congrArg
    (fun L : W →L[ℝ] W =>
      coordinateDeterminant bW bW L.toLinearMap) hchain
  rw [ContinuousLinearMap.toLinearMap_comp,
    coordinateDeterminant_comp bW bV bW
      (fderiv ℝ f (g x)).toLinearMap
      (fderiv ℝ g x).toLinearMap] at hdet
  have hidet : coordinateDeterminant bW bW
      (ContinuousLinearMap.id ℝ W).toLinearMap = 1 := by
    simp [coordinateDeterminant, LinearMap.toMatrix_id]
  rw [hidet] at hdet
  have hprod : coordinateDeterminant bV bW
      (fderiv ℝ f (g x)).toLinearMap *
      coordinateDeterminant bW bV
        (fderiv ℝ g x).toLinearMap = 1 := hdet.symm
  intro hzero
  rw [hzero, zero_mul] at hprod
  norm_num at hprod

/-- A differentiable local left inverse also forces the forward determinant
to be nonzero. This is the form used when an explicit inverse is known on an
open source patch. -/
theorem coordinateDeterminant_fderiv_ne_zero_of_local_leftInverse
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    {f : V → W} {g : W → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hgf : (g ∘ f) =ᶠ[𝓝 x] fun y => y) :
    coordinateDeterminant bV bW (fderiv ℝ f x).toLinearMap ≠ 0 := by
  have hchain := fderiv_comp x hg hf
  have hid : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ V := by
    rw [hgf.fderiv_eq]
    simp
  rw [hid] at hchain
  have hdet := congrArg
    (fun L : V →L[ℝ] V =>
      coordinateDeterminant bV bV L.toLinearMap) hchain
  rw [ContinuousLinearMap.toLinearMap_comp,
    coordinateDeterminant_comp bV bW bV
      (fderiv ℝ g (f x)).toLinearMap
      (fderiv ℝ f x).toLinearMap] at hdet
  have hidet : coordinateDeterminant bV bV
      (ContinuousLinearMap.id ℝ V).toLinearMap = 1 := by
    simp [coordinateDeterminant, LinearMap.toMatrix_id]
  rw [hidet] at hdet
  have hprod : coordinateDeterminant bW bV
      (fderiv ℝ g (f x)).toLinearMap *
      coordinateDeterminant bV bW
        (fderiv ℝ f x).toLinearMap = 1 := hdet.symm
  intro hzero
  rw [hzero, mul_zero] at hprod
  norm_num at hprod

/-- The inverse of a smooth open partial chart has positive coordinate
determinant whenever the forward chart does. Both determinants use explicitly
specified bases, so this applies to the isothermal maps from model coordinates
to the standard real plane. -/
theorem coordinateDeterminant_fderiv_symm_pos_of_pos
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (f : OpenPartialHomeomorph V W)
    (hf : ContDiffOn ℝ 1 f f.source)
    (hfi : ContDiffOn ℝ 1 f.symm f.target)
    {z : W} (hz : z ∈ f.target)
    (hdet : 0 < coordinateDeterminant bV bW
      (fderiv ℝ f (f.symm z)).toLinearMap) :
    0 < coordinateDeterminant bW bV
      (fderiv ℝ f.symm z).toLinearMap := by
  have hforward : DifferentiableAt ℝ f (f.symm z) :=
    (hf.contDiffAt (f.open_source.mem_nhds (f.map_target hz))).differentiableAt (by norm_num)
  have hinverse : DifferentiableAt ℝ f.symm z :=
    (hfi.contDiffAt (f.open_target.mem_nhds hz)).differentiableAt (by norm_num)
  exact coordinateDeterminant_fderiv_localInverse_pos_of_pos bV bW
    hforward hinverse (f.eventually_right_inverse hz) hdet

/-- A coordinate transition between two smooth charts on the same model
space preserves orientation when both forward charts have positive
coordinate determinant. -/
theorem coordinateDeterminant_fderiv_transition_pos_of_pos
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (f g : OpenPartialHomeomorph V W)
    (hf : ContDiffOn ℝ 1 f f.source)
    (hg : ContDiffOn ℝ 1 g g.source)
    (hgi : ContDiffOn ℝ 1 g.symm g.target)
    {z : W} (hz : z ∈ g.target) (hzin : g.symm z ∈ f.source)
    (hdf : 0 < coordinateDeterminant bV bW
      (fderiv ℝ f (g.symm z)).toLinearMap)
    (hdg : 0 < coordinateDeterminant bV bW
      (fderiv ℝ g (g.symm z)).toLinearMap) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ (f ∘ g.symm) z).toLinearMap := by
  have hforward : DifferentiableAt ℝ f (g.symm z) :=
    (hf.contDiffAt (f.open_source.mem_nhds hzin)).differentiableAt (by norm_num)
  have hinverse : DifferentiableAt ℝ g.symm z :=
    (hgi.contDiffAt (g.open_target.mem_nhds hz)).differentiableAt (by norm_num)
  have hinverseDet := coordinateDeterminant_fderiv_symm_pos_of_pos
    bV bW g hg hgi hz hdg
  exact coordinateDeterminant_fderiv_comp_pos_of_pos bW bV bW
    hforward hinverse hdf hinverseDet

/-- The exact three-factor transition used to compare isothermal charts based
on different source-coordinate charts. Its middle map is the actual source
transition; its positive determinant is an explicit orientation hypothesis. -/
theorem coordinateDeterminant_fderiv_threeFactorTransition_pos_of_pos
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (bV : Basis (Fin 2) ℝ V) (bW : Basis (Fin 2) ℝ W)
    (f g : OpenPartialHomeomorph V W) (τ : V → V)
    (hf : ContDiffOn ℝ 1 f f.source)
    (hg : ContDiffOn ℝ 1 g g.source)
    (hgi : ContDiffOn ℝ 1 g.symm g.target)
    {z : W} (hz : z ∈ g.target)
    (hzin : τ (g.symm z) ∈ f.source)
    (hτ : DifferentiableAt ℝ τ (g.symm z))
    (hτdet : 0 < coordinateDeterminant bV bV
      (fderiv ℝ τ (g.symm z)).toLinearMap)
    (hdf : 0 < coordinateDeterminant bV bW
      (fderiv ℝ f (τ (g.symm z))).toLinearMap)
    (hdg : 0 < coordinateDeterminant bV bW
      (fderiv ℝ g (g.symm z)).toLinearMap) :
    0 < coordinateDeterminant bW bW
      (fderiv ℝ ((f ∘ τ) ∘ g.symm) z).toLinearMap := by
  have hginv : DifferentiableAt ℝ g.symm z :=
    (hgi.contDiffAt (g.open_target.mem_nhds hz)).differentiableAt (by norm_num)
  have hginvdet := coordinateDeterminant_fderiv_symm_pos_of_pos
    bV bW g hg hgi hz hdg
  have hfAt : DifferentiableAt ℝ f (τ (g.symm z)) :=
    (hf.contDiffAt (f.open_source.mem_nhds hzin)).differentiableAt (by norm_num)
  have hfirst : 0 < coordinateDeterminant bV bW
      (fderiv ℝ (f ∘ τ) (g.symm z)).toLinearMap := by
    exact coordinateDeterminant_fderiv_comp_pos_of_pos bV bV bW hfAt hτ hdf hτdet
  have hfirstDiff : DifferentiableAt ℝ (f ∘ τ) (g.symm z) := hfAt.comp _ hτ
  exact coordinateDeterminant_fderiv_comp_pos_of_pos bW bV bW
    hfirstDiff hginv hfirst hginvdet

end SteklovLean.HuberH3CoordinateDeterminants

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_comp

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_comp_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_comp_pos_of_pos

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_localInverse_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_localInverse_pos_of_pos

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_localInverse_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_localInverse_ne_zero

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_ne_zero_of_local_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_ne_zero_of_local_leftInverse

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_symm_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_symm_pos_of_pos

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_transition_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_transition_pos_of_pos

/-- info: 'SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_threeFactorTransition_pos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant_fderiv_threeFactorTransition_pos_of_pos
