module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The Steklov problem of the unit interval, worked out

`SteklovLean.Basic` proves that the Steklov spectrum is discrete from the fields of
`SteklovSetup`, and its only witness so far was `trivialSetup`: the identity on `ℝ`, with `λ = 0`.
That is a degenerate witness — no geometry, no Dirichlet problem, and a resolvent that is the
identity.  This file replaces it with the smallest honest example, carried out end to end.

The manifold is `[0,1]`, whose boundary is the two points `{0, 1}`, so `L²(∂Σ) = ℝ²`.  Nothing is
posited: the Dirichlet-to-Neumann map is *computed*.

* `eq_ext_of_harmonic` — the harmonic extension of boundary data `(a,b)` is the affine function,
  and it is the only one: `u'' = 0` forces it.
* `dtnPair_eq` — the outward normal derivatives of that extension at the two endpoints are
  `(a - b, b - a)`.  That is the Dirichlet-to-Neumann map of the interval.
* `intervalSetup` — the resulting `SteklovSetup`, with `λ = 1` and the resolvent computed
  explicitly.
* `steklovEigenvalue_iff` — **the Steklov spectrum of the unit interval is `{0, 2}`**, which is
  the classical answer, obtained here through the machinery of `Basic.lean`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace SteklovLean.Interval

/-! ## 1. The harmonic extension -/

/-- the harmonic extension of the boundary data `(a, b)` to `[0,1]` -/
def ext (a b : ℝ) : ℝ → ℝ := fun t ↦ a + (b - a) * t

@[simp] theorem ext_zero (a b : ℝ) : ext a b 0 = a := by simp [ext]

@[simp] theorem ext_one (a b : ℝ) : ext a b 1 = b := by simp [ext]

theorem hasDerivAt_ext (a b : ℝ) (t : ℝ) : HasDerivAt (ext a b) (b - a) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (b - a) * s) (b - a) t := by
    have h := (hasDerivAt_id t).const_mul (b - a)
    rwa [mul_one] at h
  exact h1.const_add a

@[simp] theorem deriv_ext (a b : ℝ) : deriv (ext a b) = fun _ ↦ b - a :=
  funext fun t ↦ (hasDerivAt_ext a b t).deriv

/-- the extension is harmonic: `u'' = 0` -/
theorem harmonic_ext (a b : ℝ) : ∀ t, deriv (deriv (ext a b)) t = 0 := by
  intro t
  rw [deriv_ext]
  simp

/-- **Uniqueness of the harmonic extension.**  A function with vanishing second derivative and the
same boundary values IS the affine extension.  This is what makes the Dirichlet-to-Neumann map
well defined, and it is proved, not assumed. -/
theorem eq_ext_of_harmonic {u : ℝ → ℝ} {a b : ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hharm : ∀ t, deriv (deriv u) t = 0)
    (h0 : u 0 = a) (h1 : u 1 = b) : u = ext a b := by
  -- the derivative is constant
  have hconst : ∀ t, deriv u t = deriv u 0 := fun t ↦
    is_const_of_deriv_eq_zero hu' hharm t 0
  -- hence `u` is affine
  have hslope : ∀ t, HasDerivAt u (deriv u 0) t := fun t ↦ by
    have := (hu t).hasDerivAt
    rwa [hconst t] at this
  have haffine : ∀ t, u t = u 0 + deriv u 0 * t := by
    intro t
    have hzero : ∀ s : ℝ, deriv (fun r : ℝ ↦ u r - (u 0 + deriv u 0 * r)) s = 0 := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ ↦ u 0 + deriv u 0 * r) (deriv u 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (deriv u 0)).const_add (u 0)
      have h2 : HasDerivAt (fun r : ℝ ↦ u r - (u 0 + deriv u 0 * r))
          (deriv u 0 - deriv u 0) s := (hslope s).sub h1
      rw [sub_self] at h2
      exact h2.deriv
    have hdiff : Differentiable ℝ (fun r : ℝ ↦ u r - (u 0 + deriv u 0 * r)) := by
      intro s
      exact (hu s).sub (by fun_prop)
    have := is_const_of_deriv_eq_zero hdiff hzero t 0
    simp only [mul_zero, add_zero, sub_self] at this
    linarith [this]
  -- and the slope is `b - a`
  have hb : b = a + deriv u 0 := by
    rw [← h1, haffine 1, h0]
    ring
  funext t
  rw [haffine t, ext, h0]
  have : deriv u 0 = b - a := by linarith
  rw [this]

/-! ## 2. The Dirichlet-to-Neumann map of the interval -/

/-- the outward normal derivatives of the harmonic extension at the two endpoints: at `0` the
outward direction is `-d/dt`, at `1` it is `+d/dt` -/
def dtnPair (a b : ℝ) : ℝ × ℝ := (-(deriv (ext a b) 0), deriv (ext a b) 1)

/-- **The Dirichlet-to-Neumann map of `[0,1]`, computed.** -/
theorem dtnPair_eq (a b : ℝ) : dtnPair a b = (a - b, b - a) := by
  have h : deriv (ext a b) = fun _ ↦ b - a := deriv_ext a b
  simp only [dtnPair, h, Prod.mk.injEq]
  refine ⟨by ring, trivial⟩

/-! ## 3. The boundary space and the operators on it

The boundary of `[0,1]` is two points, so `L²(∂Σ)` is `ℝ²` and `H¹(∂Σ)` is the same space: on a
zero-dimensional boundary there is nothing to differentiate.  Every hypothesis of `SteklovSetup`
is therefore checkable by hand. -/

/-- the boundary space `L²(∂Σ) = ℝ²` -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- a point of the boundary space, from its two values -/
def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] theorem mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] theorem mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := rfl

theorem ext2 {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem inner2 (v w : E2) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- **the Dirichlet-to-Neumann map of the interval**, read off `dtnPair_eq` -/
def dtnLin : E2 →ₗ[ℝ] E2 where
  toFun v := mk2 (v 0 - v 1) (v 1 - v 0)
  map_add' u v := by
    refine ext2 ?_ ?_ <;> simp <;> ring
  map_smul' c v := by
    refine ext2 ?_ ?_ <;> simp <;> ring

/-- the Steklov operator of `[0,1]`, as a bounded operator -/
def dtn : E2 →L[ℝ] E2 := ⟨dtnLin, dtnLin.continuous_of_finiteDimensional⟩

@[simp] theorem dtn_apply (v : E2) : dtn v = mk2 (v 0 - v 1) (v 1 - v 0) := rfl

/-- it is the map the harmonic extension produces: the pair of outward normal derivatives -/
theorem dtn_eq_dtnPair (v : E2) :
    dtn v = mk2 (dtnPair (v 0) (v 1)).1 (dtnPair (v 0) (v 1)).2 := by
  rw [dtn_apply, dtnPair_eq]

/-- the resolvent `(S + 1)⁻¹`, computed -/
def resLin : E2 →ₗ[ℝ] E2 where
  toFun v := mk2 ((2 * v 0 + v 1) / 3) ((v 0 + 2 * v 1) / 3)
  map_add' u v := by
    refine ext2 ?_ ?_ <;> simp <;> ring
  map_smul' c v := by
    refine ext2 ?_ ?_ <;> simp <;> ring

/-- and as a bounded operator -/
def res : E2 →L[ℝ] E2 := ⟨resLin, resLin.continuous_of_finiteDimensional⟩

@[simp] theorem res_apply (v : E2) :
    res v = mk2 ((2 * v 0 + v 1) / 3) ((v 0 + 2 * v 1) / 3) := rfl

/-- **`res` really is the resolvent**: `(S + 1) ∘ res = id`. -/
theorem dtn_add_one_res (v : E2) : dtn (res v) + res v = v := by
  refine ext2 ?_ ?_ <;>
  · simp only [dtn_apply, res_apply, mk2_apply_zero, mk2_apply_one, PiLp.add_apply]
    ring

/-- and in the other order -/
theorem res_dtn_add_one (v : E2) : res (dtn v + v) = v := by
  refine ext2 ?_ ?_ <;>
  · simp only [dtn_apply, res_apply, mk2_apply_zero, mk2_apply_one, PiLp.add_apply]
    ring

/-- the resolvent is symmetric -/
theorem res_isSymmetric : (res : E2 →ₗ[ℝ] E2).IsSymmetric := by
  intro v w
  rw [inner2, inner2]
  simp only [ContinuousLinearMap.coe_coe, res_apply, mk2_apply_zero, mk2_apply_one]
  ring

/-! ## 4. The setup, and the spectrum -/

/-- **The Steklov setup of the unit interval.**  Unlike `trivialSetup`, every field here comes
from the geometry: `sol` is the resolvent of the Dirichlet-to-Neumann map computed above. -/
noncomputable def intervalSetup : SteklovSetup E2 E2 where
  emb := ContinuousLinearMap.id ℝ E2
  emb_compact := isCompactOperator_of_locallyCompactSpace_dom _
  sol := res
  lam := 1
  symm := by
    intro v w
    have h : ∀ u : E2, (LinearMap.comp ((ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2)
        ((res : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2)) u = res u := fun _ ↦ rfl
    rw [h, h]
    exact res_isSymmetric v w

@[simp] theorem intervalSetup_resolvent : intervalSetup.resolvent = res := rfl

/-- the eigenvalues of the resolvent are exactly `1` and `1/3` -/
theorem res_hasEigenvalue_iff (μ : ℝ) :
    Module.End.HasEigenvalue (res : Module.End ℝ E2) μ ↔ μ = 1 ∨ μ = 1 / 3 := by
  constructor
  · intro hμ
    obtain ⟨v, hmem, hne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hmem
    have h0 : (2 * v 0 + v 1) / 3 = μ * v 0 := by
      have h := congrArg (fun w : E2 ↦ w 0) hmem
      simpa using h
    have h1 : (v 0 + 2 * v 1) / 3 = μ * v 1 := by
      have h := congrArg (fun w : E2 ↦ w 1) hmem
      simpa using h
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (ext2 (by rw [hcon.1]; rfl) (by rw [hcon.2]; rfl))
    have hsum : (1 - μ) * (v 0 + v 1) = 0 := by linear_combination h0 + h1
    have hdiff : (1 / 3 - μ) * (v 0 - v 1) = 0 := by linear_combination h0 - h1
    rcases mul_eq_zero.1 hsum with hs | hs
    · exact Or.inl (by linarith)
    · rcases mul_eq_zero.1 hdiff with hd | hd
      · exact Or.inr (by linarith)
      · exfalso
        have hv0 : v 0 = 0 := by linarith
        have hv1 : v 1 = 0 := by linarith
        rcases hvne with h | h
        · exact h hv0
        · exact h hv1
  · rintro (rfl | rfl)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := mk2 1 1) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        refine ext2 ?_ ?_ <;>
        · simp only [ContinuousLinearMap.coe_coe, res_apply, mk2_apply_zero, mk2_apply_one,
            PiLp.smul_apply, smul_eq_mul]
          norm_num
      · intro hzero
        have := congrArg (fun w : E2 ↦ w 0) hzero
        simp at this
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := mk2 1 (-1)) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        refine ext2 ?_ ?_ <;>
        · simp only [ContinuousLinearMap.coe_coe, res_apply, mk2_apply_zero, mk2_apply_one,
            PiLp.smul_apply, smul_eq_mul]
          norm_num
      · intro hzero
        have := congrArg (fun w : E2 ↦ w 0) hzero
        simp at this

/-- **The Steklov spectrum of the unit interval is `{0, 2}`.**  This is the classical answer, and
it is obtained here through the machinery of `SteklovLean.Basic`: the resolvent of the
Dirichlet-to-Neumann map computed from the harmonic extension. -/
theorem steklovEigenvalue_iff (σ : ℝ) :
    intervalSetup.steklovEigenvalue σ ↔ σ = 0 ∨ σ = 2 := by
  have hres : Module.End.HasEigenvalue ((intervalSetup.resolvent : E2 →L[ℝ] E2) : Module.End ℝ E2)
      (σ + intervalSetup.lam)⁻¹ ↔ (σ + 1)⁻¹ = 1 ∨ (σ + 1)⁻¹ = 1 / 3 := by
    rw [intervalSetup_resolvent]
    exact res_hasEigenvalue_iff _
  rw [SteklovSetup.steklovEigenvalue, hres]
  constructor
  · rintro (h | h)
    · left
      have : σ + 1 = 1 := inv_eq_one.1 h
      linarith
    · right
      have : σ + 1 = (1 / 3 : ℝ)⁻¹ := inv_eq_iff_eq_inv.1 h
      rw [show ((1 / 3 : ℝ))⁻¹ = 3 by norm_num] at this
      linarith
  · rintro (rfl | rfl)
    · left
      norm_num
    · right
      norm_num

/-- **Zero is a Steklov eigenvalue**, with the constants as eigenfunction — the classical
`σ₀ = 0` of a compact manifold with boundary. -/
theorem steklovEigenvalue_zero : intervalSetup.steklovEigenvalue 0 :=
  (steklovEigenvalue_iff 0).2 (Or.inl rfl)

/-- and the machinery of `Basic.lean` fires on this example: only finitely many eigenvalues below
any bound. -/
theorem finite_eigenvalues (c : ℝ) :
    {σ : ℝ | intervalSetup.steklovEigenvalue σ ∧ σ ≤ c}.Finite := by
  have hfin : ({0, 2} : Set ℝ).Finite := (Set.finite_singleton (2:ℝ)).insert 0
  refine Set.Finite.subset hfin ?_
  intro σ hσ
  rcases (steklovEigenvalue_iff σ).1 hσ.1 with h | h
  · exact Set.mem_insert_iff.2 (Or.inl h)
  · exact Set.mem_insert_iff.2 (Or.inr (by rw [h]; rfl))

end SteklovLean.Interval

section AxiomCheck
/-- info: 'SteklovLean.Interval.eq_ext_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Interval.eq_ext_of_harmonic
/-- info: 'SteklovLean.Interval.dtnPair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Interval.dtnPair_eq
/-- info: 'SteklovLean.Interval.intervalSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Interval.intervalSetup
/-- info: 'SteklovLean.Interval.steklovEigenvalue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Interval.steklovEigenvalue_iff
/-- info: 'SteklovLean.Interval.steklovEigenvalue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Interval.steklovEigenvalue_zero
end AxiomCheck
