module

public import SteklovLean.Basic
public import SteklovLean.ConformalKreinMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Lagrangian complements in the conformal asymptotic-data space

The form is exactly `2π(⟪c,d'⟫ - ⟪d,c'⟫)`. For a symmetric map `Q`,
the graph `{(c,Qc)}` is Lagrangian, and its Lagrangian complements are
parametrized by symmetric `M` through `c = -2π M(d-Qc)`.

This module reuses `IsLagrangian` and `IsSymplectic` from `Basic`. It proves
the finite-dimensional dictionary, not the geometric extraction of `c,d,Q`
or the identification of the displayed form with a flux integral.
-/

noncomputable section

set_option autoImplicit false

namespace SteklovLean.ConformalLagrangianDictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual regular data after subtracting the Dirichlet-kernel graph. -/
def residual (Q : E →ₗ[ℝ] E) : (E × E) →ₗ[ℝ] E :=
  LinearMap.snd ℝ E E - Q.comp (LinearMap.fst ℝ E E)

@[simp] theorem residual_apply (Q : E →ₗ[ℝ] E) (x : E × E) :
    residual Q x = x.2 - Q x.1 := rfl

theorem residual_eq_zero_iff (Q : E →ₗ[ℝ] E) (x : E × E) :
    residual Q x = 0 ↔ x ∈ Q.graph := by
  simp only [residual_apply, sub_eq_zero, LinearMap.mem_graph_iff]

/-- The coordinate change `τ(c,d) = (c,d-Qc)` is a linear equivalence. -/
def shear (Q : E →ₗ[ℝ] E) : (E × E) ≃ₗ[ℝ] E × E where
  toFun x := (x.1, residual Q x)
  invFun x := (x.1, x.2 + Q x.1)
  map_add' x y := Prod.ext rfl (map_add (residual Q) x y)
  map_smul' r x := by simp
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shear_apply (Q : E →ₗ[ℝ] E) (x : E × E) :
    shear Q x = (x.1, x.2 - Q x.1) := rfl

@[simp] theorem shear_graph (Q : E →ₗ[ℝ] E) (c : E) :
    shear Q (c, Q c) = (c, 0) := by simp

/-- The complement determined by `c = Z(d-Qc)`. -/
def dataGraph (Q Z : E →ₗ[ℝ] E) : Submodule ℝ (E × E) :=
  LinearMap.ker (LinearMap.fst ℝ E E - Z.comp (residual Q))

@[simp] theorem mem_dataGraph (Q Z : E →ₗ[ℝ] E) (x : E × E) :
    x ∈ dataGraph Q Z ↔ x.1 = Z (residual Q x) := by
  change x.1 - Z (residual Q x) = 0 ↔ _
  exact sub_eq_zero

/-- Parametrization by the residual data. -/
def graphEmbedding (Q Z : E →ₗ[ℝ] E) : E →ₗ[ℝ] E × E :=
  Z.prod (LinearMap.id + Q.comp Z)

@[simp] theorem graphEmbedding_apply (Q Z : E →ₗ[ℝ] E) (v : E) :
    graphEmbedding Q Z v = (Z v, v + Q (Z v)) := rfl

@[simp] theorem residual_graphEmbedding (Q Z : E →ₗ[ℝ] E) (v : E) :
    residual Q (graphEmbedding Q Z v) = v := by
  simp only [residual_apply, graphEmbedding_apply, add_sub_cancel_right]

theorem graphEmbedding_mem (Q Z : E →ₗ[ℝ] E) (v : E) :
    graphEmbedding Q Z v ∈ dataGraph Q Z := by
  rw [mem_dataGraph, residual_graphEmbedding]
  rfl

theorem graphEmbedding_residual (Q Z : E →ₗ[ℝ] E) {x : E × E}
    (hx : x ∈ dataGraph Q Z) : graphEmbedding Q Z (residual Q x) = x := by
  have hx' := (mem_dataGraph Q Z x).mp hx
  apply Prod.ext
  · exact hx'.symm
  · change residual Q x + Q (Z (residual Q x)) = x.2
    rw [← hx', residual_apply, sub_add_cancel]

theorem pair_eq_of_fst_residual_eq (Q : E →ₗ[ℝ] E) {x y : E × E}
    (hf : x.1 = y.1) (hr : residual Q x = residual Q y) : x = y := by
  apply Prod.ext hf
  have hr' : x.2 - Q y.1 = y.2 - Q y.1 := by simpa only [residual_apply, hf] using hr
  exact sub_left_injective hr'

/-- Every graph in the parameter `Z` is a complement, with no symmetry assumption. -/
theorem dataGraph_isCompl (Q Z : E →ₗ[ℝ] E) : IsCompl Q.graph (dataGraph Q Z) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hL
    have hr := (residual_eq_zero_iff Q x).mpr hx
    have hc : x.1 = 0 := by simpa only [hr, map_zero] using (mem_dataGraph Q Z x).mp hL
    apply pair_eq_of_fst_residual_eq Q hc
    simpa only [map_zero] using hr
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    let y := graphEmbedding Q Z (residual Q x)
    apply Submodule.mem_sup.mpr
    refine ⟨x - y, ?_, y, graphEmbedding_mem Q Z _, sub_add_cancel _ _⟩
    apply (residual_eq_zero_iff Q (x - y)).mp
    simp only [map_sub, y, residual_graphEmbedding, sub_self]

/-- A complement makes the residual-data map bijective on that subspace. -/
theorem residual_restrict_bijective (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E))
    (hL : IsCompl Q.graph L) : Function.Bijective ((residual Q).comp L.subtype) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hL.disjoint
    · apply (residual_eq_zero_iff Q _).mp
      change residual Q ((x : E × E) - y) = 0
      rw [map_sub, show residual Q (x : E × E) = residual Q y from hxy, sub_self]
    · exact L.sub_mem x.property y.property
  · intro v
    obtain ⟨x, y, hxy, _⟩ := Q.graph.existsUnique_add_of_isCompl hL (0, v)
    refine ⟨y, ?_⟩
    have hx := (residual_eq_zero_iff Q (x : E × E)).mpr x.property
    have he := congrArg (residual Q) hxy
    change residual Q (y : E × E) = v
    simpa only [map_add, hx, residual_apply, map_zero, sub_zero, zero_add] using he

/-- Reconstruct a graph parameter from a bijective residual map. -/
theorem exists_dataGraph_of_residual_bijective
    (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E))
    (hL : Function.Bijective ((residual Q).comp L.subtype)) :
    ∃ Z : E →ₗ[ℝ] E, L = dataGraph Q Z := by
  let e : L ≃ₗ[ℝ] E := LinearEquiv.ofBijective ((residual Q).comp L.subtype) hL
  let q : E →ₗ[ℝ] E × E := L.subtype.comp e.symm.toLinearMap
  have hq (v : E) : residual Q (q v) = v := e.apply_symm_apply v
  let Z : E →ₗ[ℝ] E := (LinearMap.fst ℝ E E).comp q
  refine ⟨Z, ?_⟩
  ext x
  constructor
  · intro hx
    rw [mem_dataGraph]
    have he : q (residual Q x) = x := congrArg (fun z : L => (z : E × E))
      (e.symm_apply_apply ⟨x, hx⟩)
    exact (congrArg Prod.fst he).symm
  · intro hx
    have he : x = q (residual Q x) := pair_eq_of_fst_residual_eq Q
      ((mem_dataGraph Q Z x).mp hx) (hq _).symm
    rw [he]
    exact (e.symm (residual Q x)).property

theorem dataGraph_injective (Q : E →ₗ[ℝ] E) : Function.Injective (dataGraph Q) := by
  intro Z Z' h
  ext v
  have hm : graphEmbedding Q Z v ∈ dataGraph Q Z' := h ▸ graphEmbedding_mem Q Z v
  rw [mem_dataGraph, residual_graphEmbedding] at hm
  exact hm

/-- All complements arise, with a unique linear graph parameter. -/
theorem isCompl_iff_existsUnique_dataGraph (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E)) :
    IsCompl Q.graph L ↔ ∃! Z : E →ₗ[ℝ] E, L = dataGraph Q Z := by
  constructor
  · intro hL
    obtain ⟨Z, hZ⟩ := exists_dataGraph_of_residual_bijective Q L (residual_restrict_bijective Q L hL)
    exact ⟨Z, hZ, fun Z' hZ' => dataGraph_injective Q (hZ'.symm.trans hZ)⟩
  · rintro ⟨Z, rfl, _⟩
    exact dataGraph_isCompl Q Z

/-- The exact bilinear form of the conformal paper. -/
def omega : LinearMap.BilinForm ℝ (E × E) :=
  LinearMap.mk₂ ℝ
    (fun x y => 2 * Real.pi * (inner ℝ x.1 y.2 - inner ℝ x.2 y.1))
    (by intros; simp [inner_add_left]; ring)
    (by intros; simp [real_inner_smul_left]; ring)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [real_inner_smul_right]; ring)

@[simp] theorem omega_apply (x y : E × E) :
    omega x y = 2 * Real.pi * (inner ℝ x.1 y.2 - inner ℝ x.2 y.1) := rfl

theorem omega_isAlt : (omega (E := E)).IsAlt := by
  intro x
  rw [omega_apply, real_inner_comm x.1 x.2, sub_self, mul_zero]

theorem omega_isSymplectic : IsSymplectic (omega (E := E)) := by
  refine ⟨omega_isAlt, (omega_isAlt (E := E)).isRefl.nondegenerate_iff_separatingLeft.mpr ?_⟩
  intro x hx
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hf := hx (0, x.1)
  have hs := hx (x.2, 0)
  simp only [omega_apply, inner_zero_right, sub_zero, zero_sub,
    mul_eq_zero, hk, false_or, neg_eq_zero] at hf hs
  exact Prod.ext (inner_self_eq_zero.mp hf) (inner_self_eq_zero.mp hs)

/-- The paper's coordinate change is symplectic when `Q` is symmetric. -/
theorem omega_shear (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (x y : E × E) :
    omega (shear Q x) (shear Q y) = omega x y := by
  simp only [omega_apply, shear_apply, inner_sub_left, inner_sub_right]
  rw [hQ]
  ring

theorem omega_graphEmbedding_left (Q Z : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric)
    (v : E) (x : E × E) :
    omega (graphEmbedding Q Z v) x =
      2 * Real.pi * (inner ℝ (Z v) (residual Q x) - inner ℝ v x.1) := by
  simp only [omega_apply, graphEmbedding_apply, residual_apply,
    inner_add_left, inner_sub_right]
  rw [hQ]
  ring

theorem omega_graphEmbedding (Q Z : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (v w : E) :
    omega (graphEmbedding Q Z v) (graphEmbedding Q Z w) =
      2 * Real.pi * (inner ℝ (Z v) w - inner ℝ v (Z w)) := by
  rw [omega_graphEmbedding_left Q Z hQ, residual_graphEmbedding]
  rfl

/-- A graph complement is Lagrangian exactly when its parameter is symmetric. -/
theorem dataGraph_isLagrangian_iff (Q Z : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) :
    IsLagrangian omega (dataGraph Q Z) ↔ Z.IsSymmetric := by
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · intro hL v w
    have hz := hL.isIsotropic (graphEmbedding_mem Q Z w) _ (graphEmbedding_mem Q Z v)
    rw [omega_graphEmbedding Q Z hQ] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)
  · intro hZ
    apply le_antisymm
    · intro x hx
      rw [mem_dataGraph]
      apply ext_inner_left ℝ
      intro v
      have hz := hx (graphEmbedding Q Z v) (graphEmbedding_mem Q Z v)
      rw [omega_graphEmbedding_left Q Z hQ, hZ] at hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)).symm
    · intro x hx y hy
      rw [← graphEmbedding_residual Q Z hx, ← graphEmbedding_residual Q Z hy,
        omega_graphEmbedding Q Z hQ, hZ, sub_self, mul_zero]

/-- In particular the Dirichlet-kernel graph is Lagrangian. -/
theorem graph_isLagrangian_iff (Q : E →ₗ[ℝ] E) :
    IsLagrangian omega Q.graph ↔ Q.IsSymmetric := by
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · intro hQ v w
    have hz := hQ.isIsotropic (show (w, Q w) ∈ Q.graph from rfl) (v, Q v) rfl
    change 2 * Real.pi * (inner ℝ v (Q w) - inner ℝ (Q v) w) = 0 at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)).symm
  · intro hQ
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_graph_iff]
      apply ext_inner_left ℝ
      intro v
      have hz := hx (v, Q v) rfl
      change 2 * Real.pi * (inner ℝ v x.2 - inner ℝ (Q v) x.1) = 0 at hz
      rw [hQ] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)
    · intro x hx y hy
      change 2 * Real.pi * (inner ℝ y.1 x.2 - inner ℝ y.2 x.1) = 0
      rw [show x.2 = Q x.1 from hx, show y.2 = Q y.1 from hy, hQ, sub_self, mul_zero]

/-- A complement is exactly a rule selecting one coefficient vector in each residual fiber. -/
theorem isCompl_iff_unique_fiber (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E)) :
    IsCompl Q.graph L ↔ ∀ v : E, ∃! c : E, (c, v + Q c) ∈ L := by
  constructor
  · intro hL v
    obtain ⟨Z, rfl, _⟩ := (isCompl_iff_existsUnique_dataGraph Q L).mp hL
    refine ⟨Z v, graphEmbedding_mem Q Z v, ?_⟩
    intro c hc
    simpa only [mem_dataGraph, residual_apply, add_sub_cancel_right] using hc
  · intro hL
    have hb : Function.Bijective ((residual Q).comp L.subtype) := by
      constructor
      · intro x y hxy
        have hr : residual Q (x : E × E) = residual Q y := hxy
        obtain ⟨c, _, hc⟩ := hL (residual Q (x : E × E))
        have hx : ((x : E × E).1, residual Q (x : E × E) + Q (x : E × E).1) ∈ L := by
          simpa only [residual_apply, sub_add_cancel] using x.property
        have hy : ((y : E × E).1, residual Q (x : E × E) + Q (y : E × E).1) ∈ L := by
          simpa only [hr, residual_apply, sub_add_cancel] using y.property
        exact Subtype.ext (pair_eq_of_fst_residual_eq Q ((hc _ hx).trans (hc _ hy).symm) hr)
      · intro v
        obtain ⟨c, hc, _⟩ := hL v
        exact ⟨⟨(c, v + Q c), hc⟩, by simp [residual]⟩
    obtain ⟨Z, rfl⟩ := exists_dataGraph_of_residual_bijective Q L hb
    exact dataGraph_isCompl Q Z

/-- The normalization in the article, including its sign and factor `2π`. -/
def normalization (Q M : E →ₗ[ℝ] E) : Submodule ℝ (E × E) :=
  dataGraph Q ((-(2 * Real.pi)) • M)

@[simp] theorem mem_normalization (Q M : E →ₗ[ℝ] E) (x : E × E) :
    x ∈ normalization Q M ↔ x.1 = (-(2 * Real.pi)) • M (x.2 - Q x.1) :=
  mem_dataGraph Q _ x

theorem normalization_isCompl (Q M : E →ₗ[ℝ] E) : IsCompl Q.graph (normalization Q M) :=
  dataGraph_isCompl Q _

theorem normalization_injective (Q : E →ₗ[ℝ] E) : Function.Injective (normalization Q) := by
  intro M M' h
  have he := dataGraph_injective Q h
  have hk : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hc := congrArg (fun Z : E →ₗ[ℝ] E => (-(2 * Real.pi))⁻¹ • Z) he
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using hc

theorem normalization_isLagrangian_iff (Q M : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) :
    IsLagrangian omega (normalization Q M) ↔ M.IsSymmetric := by
  rw [normalization, dataGraph_isLagrangian_iff Q _ hQ]
  have hk : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  constructor
  · intro hM v w
    have he := hM v w
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right] at he
    exact mul_left_cancel₀ hk he
  · intro hM v w
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hM]

/-- The normalization parameter describes all complements, uniquely. -/
theorem isCompl_iff_existsUnique_normalization (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E)) :
    IsCompl Q.graph L ↔ ∃! M : E →ₗ[ℝ] E, L = normalization Q M := by
  have hk : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  constructor
  · intro hL
    obtain ⟨Z, hZ, _⟩ := (isCompl_iff_existsUnique_dataGraph Q L).mp hL
    have he : L = normalization Q ((-(2 * Real.pi))⁻¹ • Z) := by
      simpa only [normalization, smul_smul, mul_inv_cancel₀ hk, one_smul] using hZ
    exact ⟨_, he, fun M hM => normalization_injective Q (hM.symm.trans he)⟩
  · rintro ⟨M, rfl, _⟩
    exact normalization_isCompl Q M

/-- The full algebraic Lagrangian dictionary. All complements are covered; the
existence or uniqueness of the matrix parameter is not an input. -/
theorem lagrangian_dictionary (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric)
    (L : Submodule ℝ (E × E)) :
    (IsCompl Q.graph L ∧ IsLagrangian omega L) ↔
      ∃! M : E →ₗ[ℝ] E, M.IsSymmetric ∧ L = normalization Q M := by
  constructor
  · rintro ⟨hc, hl⟩
    obtain ⟨M, hM, huniq⟩ := (isCompl_iff_existsUnique_normalization Q L).mp hc
    refine ⟨M, ⟨?_, hM⟩, fun M' hM' => huniq M' hM'.2⟩
    exact (normalization_isLagrangian_iff Q M hQ).mp (hM ▸ hl)
  · rintro ⟨M, ⟨hM, rfl⟩, _⟩
    exact ⟨normalization_isCompl Q M, (normalization_isLagrangian_iff Q M hQ).mpr hM⟩

/-- Substituting the actual coefficient formula from Green's identity recovers
the same `M` as the Krein classification, with no change of sign or scalar. -/
theorem extension_data_mem_normalization (Q M : E →ₗ[ℝ] E) (c t : E) :
    (c, -(2 * Real.pi)⁻¹ • t + Q c) ∈ normalization Q M ↔ c = M t := by
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [mem_normalization, add_sub_cancel_right, map_smul, smul_smul,
    neg_mul_neg, mul_inv_cancel₀ hk, one_smul]

/-- Surjectivity of the transpose turns unique selection on all boundary data
into the complement condition; no analytic solver is assumed in this algebra. -/
theorem unique_selection_iff_isCompl
    {B : Type*} [AddCommGroup B] [Module ℝ B]
    (Q : E →ₗ[ℝ] E) (L : Submodule ℝ (E × E)) (t : B →ₗ[ℝ] E)
    (ht : Function.Surjective t) :
    (∀ f : B, ∃! c : E, (c, -(2 * Real.pi)⁻¹ • t f + Q c) ∈ L) ↔ IsCompl Q.graph L := by
  rw [isCompl_iff_unique_fiber]
  have hk : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · intro h v
    obtain ⟨f, hf⟩ := ht (-(2 * Real.pi) • v)
    simpa only [hf, smul_smul, neg_mul_neg, inv_mul_cancel₀ hk, one_smul] using h f
  · intro h f
    exact h _

/-- Matrix formulation of the bijection on any finite set of modes. -/
theorem matrix_lagrangian_dictionary
    {I : Type*} [Fintype I] [DecidableEq I]
    (Q : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hQ : Q.IsSymmetric)
    (L : Submodule ℝ (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) :
    (IsCompl Q.graph L ∧ IsLagrangian omega L) ↔
      ∃! M : Matrix I I ℝ, M.IsSymm ∧ L = normalization Q M.toEuclideanLin := by
  constructor
  · intro hL
    obtain ⟨T, ⟨hT, he⟩, huniq⟩ := (lagrangian_dictionary Q hQ L).mp hL
    refine ⟨Matrix.toEuclideanLin.symm T, ⟨?_, ?_⟩, ?_⟩
    · rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
      simpa only [LinearEquiv.apply_symm_apply] using hT
    · simpa only [LinearEquiv.apply_symm_apply] using he
    · intro M hM
      apply Matrix.toEuclideanLin.injective
      rw [LinearEquiv.apply_symm_apply]
      exact huniq _ ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hM.1), hM.2⟩
  · rintro ⟨M, ⟨hM, rfl⟩, _⟩
    exact ⟨normalization_isCompl Q M.toEuclideanLin,
      (normalization_isLagrangian_iff Q M.toEuclideanLin hQ).mpr
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM))⟩

section Krein

open ConformalKreinClassification

variable {B H : Type*} [AddCommGroup B] [Module ℝ B]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [FiniteDimensional ℝ E]

/-- The normalization selects precisely the coefficients in the Krein formula. -/
theorem selection_coefficients_eq_factor
    (Q M : E →ₗ[ℝ] E) (a : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H) (G : B →ₗ[ℝ] E)
    (hdata : ∀ f, (G f, -(2 * Real.pi)⁻¹ • coreTranspose a Ψ f + Q (G f)) ∈
      normalization Q M) : G = M.comp (coreTranspose a Ψ) := by
  ext f
  exact (extension_data_mem_normalization Q M _ _).mp (hdata f)

/-- On every complement, symmetry of the selected core operator is equivalent
to Lagrangianity. The coefficient rule, its normalization and the Krein formula
use the same maps, so this is an actual compatibility theorem between the two descriptions. -/
theorem symmetric_selection_iff_lagrangian
    (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (L : Submodule ℝ (E × E))
    (hL : IsCompl Q.graph L)
    (a S₀ : B →ₗ[ℝ] H) (Ψ : E →L[ℝ] H)
    (hΨ : Function.Injective Ψ)
    (hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a)
    (hS₀ : ∀ f g, inner ℝ (S₀ f) (a g) = inner ℝ (a f) (S₀ g))
    (G : B →ₗ[ℝ] E)
    (hdata : ∀ f, (G f, -(2 * Real.pi)⁻¹ • coreTranspose a Ψ f + Q (G f)) ∈ L) :
    (∀ f g, inner ℝ (S₀ f + Ψ (G f)) (a g) = inner ℝ (a f) (S₀ g + Ψ (G g))) ↔
      IsLagrangian omega L := by
  obtain ⟨M, rfl, _⟩ := (isCompl_iff_existsUnique_normalization Q L).mp hL
  have hG := selection_coefficients_eq_factor Q M a Ψ G hdata
  have huniq (M' : E →ₗ[ℝ] E) (hG' : G = M'.comp (coreTranspose a Ψ)) : M' = M := by
    ext v
    obtain ⟨f, rfl⟩ := coreTranspose_surjective a Ψ hΨ hcore v
    exact congrArg (fun T : B →ₗ[ℝ] E => T f) (hG'.symm.trans hG)
  rw [affine_symmetric_iff_existsUnique_factor a S₀ Ψ hΨ hcore hS₀ G,
    normalization_isLagrangian_iff Q M hQ]
  constructor
  · rintro ⟨M', ⟨hM', he⟩, _⟩
    exact huniq M' he ▸ hM'
  · intro hM
    exact ⟨M, ⟨hM, hG⟩, fun M' hM' => huniq M' hM'.2⟩

end Krein

end SteklovLean.ConformalLagrangianDictionary

/-- info: 'SteklovLean.ConformalLagrangianDictionary.omega_isSymplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLagrangianDictionary.omega_isSymplectic

/-- info: 'SteklovLean.ConformalLagrangianDictionary.omega_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLagrangianDictionary.omega_shear

/-- info: 'SteklovLean.ConformalLagrangianDictionary.matrix_lagrangian_dictionary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLagrangianDictionary.matrix_lagrangian_dictionary

/-- info: 'SteklovLean.ConformalLagrangianDictionary.unique_selection_iff_isCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLagrangianDictionary.unique_selection_iff_isCompl

/-- info: 'SteklovLean.ConformalLagrangianDictionary.symmetric_selection_iff_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLagrangianDictionary.symmetric_selection_iff_lagrangian
