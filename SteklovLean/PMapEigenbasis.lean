module

public import SteklovLean.PMapSpectral
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! A complete Hilbert basis of eigenfunctions for the existing unbounded
operator, indexed by genuine eigenvalues and their finite multiplicities. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped LinearPMap
namespace SteklovLean.PMapEigenbasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (D : PMapSpectral.SteklovOperator H)

/-- The eigenvalue index refers to the actual partial operator. -/
abbrev Eigenvalues := {σ : ℝ // D.IsEigenvalue σ}

/-- Finite multiplicity was already proved for this same operator. -/
instance eigenspaceFinite (σ : Eigenvalues D) : FiniteDimensional ℝ (D.eigenspace σ) :=
  D.finiteDimensional_eigenspace (D.add_lam_ne_zero σ.property)

/-- Each eigenvalue contributes exactly the dimension of its own eigenspace. -/
abbrev Index := Σ σ : Eigenvalues D, Fin (Module.finrank ℝ (D.eigenspace σ))

/-- Choose an orthonormal basis inside each genuine finite-dimensional eigenspace. -/
def localBasis (σ : Eigenvalues D) :
    OrthonormalBasis (Fin (Module.finrank ℝ (D.eigenspace σ))) ℝ (D.eigenspace σ) :=
  stdOrthonormalBasis ℝ (D.eigenspace σ)

/-- The assembled vectors are actual L2 functions, not abstract coefficients. -/
def vectors (i : Index D) : H := (localBasis D i.1 i.2 : H)

/-- Distinct eigenspaces of the original symmetric partial operator are orthogonal. -/
theorem orthogonal : OrthogonalFamily ℝ
    (fun σ : Eigenvalues D ↦ D.eigenspace σ) (fun σ ↦ (D.eigenspace σ).subtypeₗᵢ) := by
  intro σ τ hστ x y
  obtain ⟨hx, heX⟩ := x.property
  obtain ⟨hy, heY⟩ := y.property
  have h := D.symm ⟨(x : H), hx⟩ ⟨(y : H), hy⟩
  rw [heX, heY, real_inner_smul_left, real_inner_smul_right] at h
  have hne : (σ : ℝ) - (τ : ℝ) ≠ 0 := sub_ne_zero.mpr
    (fun he ↦ hστ (Subtype.ext he))
  change inner ℝ (x : H) (y : H) = 0
  apply (mul_eq_zero.mp (show ((σ : ℝ) - (τ : ℝ)) * inner ℝ (x : H) (y : H) = 0 by
    nlinarith)).resolve_left hne

/-- The disjoint union of the finite bases is orthonormal in the original L2. -/
theorem orthonormal_vectors : Orthonormal ℝ (vectors D) :=
  (orthogonal D).orthonormal_sigma_orthonormal (fun σ ↦ (localBasis D σ).orthonormal)

/-- The original unbounded eigenspaces are complete. Zero contributes no
resolvent eigenspace, because the actual two-sided resolvent is injective. -/
theorem eigenspaces_orthogonal_eq_bot :
    (⨆ σ : Eigenvalues D, D.eigenspace σ)ᗮ = ⊥ := by
  have hle : (⨆ μ : ℝ, Module.End.eigenspace D.R.toLinearMap μ) ≤
      ⨆ σ : Eigenvalues D, D.eigenspace σ := by
    apply iSup_le
    intro μ
    by_cases hμ : μ = 0
    · subst μ
      rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot.mpr D.R_injective]
      exact bot_le
    by_cases he : Module.End.HasEigenvalue D.R.toLinearMap μ
    · have hne : μ⁻¹ - D.lam + D.lam ≠ 0 := by simpa using inv_ne_zero hμ
      have hS : D.IsEigenvalue (μ⁻¹ - D.lam) := by
        apply (D.isEigenvalue_iff hne).mpr
        simpa only [sub_add_cancel, inv_inv] using he
      have heq := D.eigenspace_eq_resolvent_eigenspace hne
      simp only [sub_add_cancel, inv_inv] at heq
      rw [← heq]
      exact le_iSup (fun σ : Eigenvalues D ↦ D.eigenspace σ) ⟨_, hS⟩
    · have hz : Module.End.eigenspace D.R.toLinearMap μ = ⊥ := by
        simpa only [Module.End.hasEigenvalue_iff, not_not] using he
      rw [hz]
      exact bot_le
  exact le_antisymm ((Submodule.orthogonal_le hle).trans_eq
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot D.R_compact D.R_isSymmetric))
    bot_le

/-- The finite bases span exactly the algebraic sum of the actual eigenspaces. -/
theorem span_vectors : Submodule.span ℝ (range (vectors D)) =
    ⨆ σ : Eigenvalues D, D.eigenspace σ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i.1 (localBasis D i.1 i.2).property
  · apply iSup_le
    intro σ
    have h : (Submodule.span ℝ (range (localBasis D σ))).map (D.eigenspace σ).subtype ≤
        Submodule.span ℝ (range (vectors D)) := by
      apply (Submodule.map_span_le _ _ _).mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨σ, i⟩, rfl⟩
    have hb : Submodule.span ℝ (range (localBasis D σ)) = ⊤ :=
      (localBasis D σ).toBasis.span_eq
    rwa [hb, Submodule.map_subtype_top] at h

/-- A Hilbert basis consisting of original operator eigenfunctions, with
one index for each of the finite-dimensional multiplicity slots. -/
def basis : HilbertBasis (Index D) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_vectors D)
    (by rw [span_vectors]; exact eigenspaces_orthogonal_eq_bot D)

/-- The Hilbert basis retains the actual eigenspace basis vectors. -/
theorem basis_apply (i : Index D) : basis D i = vectors D i := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Each basis function lies in the ORIGINAL unbounded domain and has the
index eigenvalue. No new operator extension is introduced. -/
theorem basis_eigenfunction (i : Index D) :
    ∃ hi : basis D i ∈ D.S.domain, D.S ⟨basis D i, hi⟩ = (i.1 : ℝ) • basis D i := by
  rw [basis_apply]
  exact (localBasis D i.1 i.2).property

/-- Every physical Hilbert-space vector has its complete eigenfunction expansion. -/
theorem hasSum_eigenfunctions (x : H) :
    HasSum (fun i : Index D ↦ inner ℝ (basis D i) x • basis D i) x := by
  simpa only [HilbertBasis.repr_apply_apply] using (basis D).hasSum_repr x

/-- An infinite-dimensional original space requires infinitely many multiplicity slots. -/
theorem index_infinite (hH : ¬ FiniteDimensional ℝ H) : Infinite (Index D) := by
  by_contra h
  have : Finite (Index D) := not_infinite_iff_finite.mp h
  let : Fintype (Index D) := Fintype.ofFinite _
  exact hH (Module.Finite.of_basis (basis D).toOrthonormalBasis.toBasis)

end SteklovLean.PMapEigenbasis

/-- info: 'SteklovLean.PMapEigenbasis.Eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.Eigenvalues

/-- info: 'SteklovLean.PMapEigenbasis.eigenspaceFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.eigenspaceFinite

/-- info: 'SteklovLean.PMapEigenbasis.Index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.Index

/-- info: 'SteklovLean.PMapEigenbasis.localBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.localBasis

/-- info: 'SteklovLean.PMapEigenbasis.vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.vectors

/-- info: 'SteklovLean.PMapEigenbasis.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.orthogonal

/-- info: 'SteklovLean.PMapEigenbasis.orthonormal_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.orthonormal_vectors

/-- info: 'SteklovLean.PMapEigenbasis.eigenspaces_orthogonal_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.eigenspaces_orthogonal_eq_bot

/-- info: 'SteklovLean.PMapEigenbasis.span_vectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.span_vectors

/-- info: 'SteklovLean.PMapEigenbasis.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.basis

/-- info: 'SteklovLean.PMapEigenbasis.basis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.basis_apply

/-- info: 'SteklovLean.PMapEigenbasis.basis_eigenfunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.basis_eigenfunction

/-- info: 'SteklovLean.PMapEigenbasis.hasSum_eigenfunctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.hasSum_eigenfunctions

/-- info: 'SteklovLean.PMapEigenbasis.index_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PMapEigenbasis.index_infinite
