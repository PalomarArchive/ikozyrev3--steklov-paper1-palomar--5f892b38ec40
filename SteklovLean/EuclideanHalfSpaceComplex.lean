module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.FlatOddReflection
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Complex InnerProductSpace Metric Set WithLp
open scoped Manifold

noncomputable section

namespace SteklovLean.EuclideanHalfSpaceComplex

/-!
# The Euclidean half-space model as the complex upper half-plane

This module fixes an explicit oriented coordinate convention for the two-dimensional
Euclidean half-space used by the manifold-with-boundary API.  Coordinate `0`, the inward normal
coordinate in `EuclideanHalfSpace 2`, is sent to the imaginary coordinate; coordinate `1` is sent
to the real coordinate.  Thus the inward unit normal is sent to `I` and the outward unit normal is
sent to `-I`.

The final theorem is a direct consumer of `FlatOddReflection` for a function written in this
explicit half-space model.  It does not identify a surface chart Laplacian, trace, or conormal with
the flat data below; those geometric and analytic transport statements remain separate bridges.
-/

/-- The oriented ambient linear isometry
`(normal coordinate, tangential coordinate) ↦ tangential + normal * I`. -/
def ambientToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)).trans
    Complex.orthonormalBasisOneI.repr.symm

/-- Exact coordinate formula for the chosen orientation. -/
theorem ambientToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ambientToComplex x = (x 1 : ℂ) + (x 0 : ℂ) * I := by
  simp [ambientToComplex, LinearIsometryEquiv.trans_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp] theorem ambientToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (ambientToComplex x).re = x 1 := by
  simp [ambientToComplex_apply]

@[simp] theorem ambientToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (ambientToComplex x).im = x 0 := by
  simp [ambientToComplex_apply]

/-- The closed complex upper half-plane. -/
abbrev UpperHalfPlane := {z : ℂ // 0 ≤ z.im}

/-- Restriction of the oriented ambient isometry to the two closed half-spaces. -/
def halfSpaceEquivUpperHalfPlane : EuclideanHalfSpace 2 ≃ UpperHalfPlane where
  toFun := fun x ↦ ⟨ambientToComplex x.1, by simpa using x.2⟩
  invFun := fun z ↦ ⟨ambientToComplex.symm z.1, by
    rw [← ambientToComplex_im]
    simpa using z.2⟩
  left_inv := fun x ↦ by ext; simp
  right_inv := fun z ↦ by ext; simp

@[simp] theorem halfSpaceEquivUpperHalfPlane_apply (x : EuclideanHalfSpace 2) :
    (halfSpaceEquivUpperHalfPlane x).1 = ambientToComplex x.1 := rfl

/-- The ambient model range is exactly the closed upper half-plane. -/
theorem mem_modelRange_iff_im_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ range (𝓡∂ 2) ↔ 0 ≤ (ambientToComplex x).im := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp

/-- The interior of the ambient model range is exactly the open upper half-plane. -/
theorem mem_modelInterior_iff_im_pos (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ interior (range (𝓡∂ 2)) ↔ 0 < (ambientToComplex x).im := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  simp

/-- The frontier of the ambient model range is exactly the real axis. -/
theorem mem_modelFrontier_iff_im_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ frontier (range (𝓡∂ 2)) ↔ (ambientToComplex x).im = 0 := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm]

/-- The inward unit normal of `EuclideanHalfSpace 2`. -/
def inwardUnitNormal : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The outward unit normal of `EuclideanHalfSpace 2`. -/
def outwardUnitNormal : EuclideanSpace ℝ (Fin 2) := -inwardUnitNormal

@[simp] theorem ambientToComplex_inwardUnitNormal :
    ambientToComplex inwardUnitNormal = I := by
  apply Complex.ext <;> simp [ambientToComplex_apply, inwardUnitNormal]

@[simp] theorem ambientToComplex_outwardUnitNormal :
    ambientToComplex outwardUnitNormal = -I := by
  simp [outwardUnitNormal]

theorem norm_inwardUnitNormal : ‖inwardUnitNormal‖ = 1 := by
  rw [← ambientToComplex.norm_map]
  simp

theorem norm_outwardUnitNormal : ‖outwardUnitNormal‖ = 1 := by
  simp [outwardUnitNormal, norm_inwardUnitNormal]

/-- Boundary point with tangential coordinate `t`, defined through the oriented equivalence. -/
def boundaryPoint (t : ℝ) : EuclideanHalfSpace 2 :=
  halfSpaceEquivUpperHalfPlane.symm ⟨(t : ℂ), by simp⟩

@[simp] theorem ambientToComplex_boundaryPoint (t : ℝ) :
    ambientToComplex (boundaryPoint t).1 = (t : ℂ) := by
  change (halfSpaceEquivUpperHalfPlane (boundaryPoint t)).1 = (t : ℂ)
  simp [boundaryPoint]

theorem boundaryPoint_mem_frontier (t : ℝ) :
    (boundaryPoint t).1 ∈ frontier (range (𝓡∂ 2)) := by
  rw [mem_modelFrontier_iff_im_eq_zero]
  simp

/-- The radius-`r` half-ball in intrinsic half-space notation. -/
def halfBall (r : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r}

/-- The open interior part of the radius-`r` half-ball. -/
def openHalfBall (r : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r ∩
    interior (range (𝓡∂ 2))}

/-- The half-ball is carried exactly to the closed complex upper half-ball. -/
theorem mem_halfBall_iff (x : EuclideanHalfSpace 2) (r : ℝ) :
    x ∈ halfBall r ↔
      ambientToComplex x.1 ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := by
  constructor
  · intro hx
    refine ⟨?_, by simpa using x.2⟩
    simpa [halfBall, mem_ball, dist_zero_right] using hx
  · intro hx
    simpa [halfBall, mem_ball, dist_zero_right] using hx.1

/-- The open interior half-ball is carried exactly to the open complex upper half-ball. -/
theorem mem_openHalfBall_iff (x : EuclideanHalfSpace 2) (r : ℝ) :
    x ∈ openHalfBall r ↔
      ambientToComplex x.1 ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.im} := by
  constructor
  · intro hx
    exact ⟨by simpa [openHalfBall, mem_ball, dist_zero_right] using hx.1,
      (mem_modelInterior_iff_im_pos x.1).1 hx.2⟩
  · intro hx
    exact ⟨by simpa [openHalfBall, mem_ball, dist_zero_right] using hx.1,
      (mem_modelInterior_iff_im_pos x.1).2 hx.2⟩

/-- The boundary parameter lies in the half-ball exactly on the expected real interval. -/
theorem boundaryPoint_mem_halfBall_iff (t r : ℝ) :
    boundaryPoint t ∈ halfBall r ↔ t ∈ Set.Ioo (-r) r := by
  rw [mem_halfBall_iff]
  simp [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]

/-- Pull a complex-coordinate function back to the explicit Euclidean half-space model. -/
def pullback (u : ℂ → ℝ) : EuclideanHalfSpace 2 → ℝ :=
  fun x ↦ u (ambientToComplex x.1)

@[simp] theorem pullback_boundaryPoint (u : ℂ → ℝ) (t : ℝ) :
    pullback u (boundaryPoint t) = u (t : ℂ) := by
  simp [pullback]

/-- Direct flat boundary-UCP consumer in the explicit `EuclideanHalfSpace 2` coordinates.

The boundary derivative is written using the half-space outward unit normal.  The preceding
coordinate lemmas, rather than an assumed sign conversion, turn it into the `-I` convention of
`FlatOddReflection`.  The conclusion is local vanishing on the smaller intrinsic half-ball. -/
theorem eqOn_zero_halfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy
    {u : ℂ → ℝ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (huC2 : ContDiffOn ℝ 2 u (ball 0 R))
    (huUpper : HarmonicOnNhd u (ball 0 R ∩ {z : ℂ | 0 < z.im}))
    (hdir : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → pullback u (boundaryPoint t) = 0)
    (houtward : ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      fderiv ℝ u (ambientToComplex (boundaryPoint t).1)
        (ambientToComplex outwardUnitNormal) = 0) :
    Set.EqOn (pullback u) 0 (halfBall r) := by
  have hflat :=
    FlatOddReflection.eqOn_zero_upperHalfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy
      hr hrR huC2 huUpper
      (fun t ht ↦ by simpa using hdir t ht)
      (fun t ht ↦ by simpa using houtward t ht)
  intro x hx
  exact hflat ((mem_halfBall_iff x r).1 hx)

end SteklovLean.EuclideanHalfSpaceComplex

section AxiomCheck

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.halfSpaceEquivUpperHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.halfSpaceEquivUpperHalfPlane

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.mem_modelInterior_iff_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.mem_modelInterior_iff_im_pos

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.mem_modelFrontier_iff_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.mem_modelFrontier_iff_im_eq_zero

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.ambientToComplex_outwardUnitNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.ambientToComplex_outwardUnitNormal

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.mem_halfBall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.mem_halfBall_iff

/-- info: 'SteklovLean.EuclideanHalfSpaceComplex.eqOn_zero_halfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EuclideanHalfSpaceComplex.eqOn_zero_halfBall_of_contDiffOn_two_of_harmonicOn_upper_of_zero_outward_cauchy

end AxiomCheck
