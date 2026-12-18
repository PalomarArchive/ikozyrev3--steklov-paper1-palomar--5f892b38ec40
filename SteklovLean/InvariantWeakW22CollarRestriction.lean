module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InvariantWeakW22
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-!
# Restriction of invariant weak W²,² data to a compact boundary collar

This module isolates the part of the boundary trace construction that follows directly from the
global invariant graph seminorm.  A compact boundary collar is represented by an actual compact
neighbourhood of the manifold boundary.  The localized carrier has the same weak representative,
but its three finite slots are measured only on that collar.  Restriction is therefore a genuine
linear map into a different seminormed space, and its operator bound is one.

No boundary trace theorem is used here.  In particular this file does not identify the localized
carrier with a Euclidean `H²` collar, construct an `H² → H^(3/2)` trace, or identify an intrinsic
boundary Sobolev space with the Fourier carrier.
-/

open Bundle Manifold MeasureTheory Set
open scoped Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.InvariantWeakW22CollarRestriction

set_option maxHeartbeats 1000000

open SteklovLean.GenuineWeakW22
open SteklovLean.InvariantWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A compact neighbourhood of the actual manifold boundary.  Product collar coordinates are not
part of this structure; they belong to the still-missing local trace theorem. -/
structure CompactBoundaryCollar where
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  boundary_subset_interior : I.boundary M ⊆ interior carrier

/-- Restricting an `L²` slot to a measurable subset never increases its real `L²` size. -/
theorem weakLpTerm_restrict_le {V : Type*} [NormedAddCommGroup V]
    {f : M → V} {ν : Measure M} (hf : MemLp f 2 ν) (K : Set M) :
    weakLpTerm f (ν.restrict K) ≤ weakLpTerm f ν := by
  unfold weakLpTerm
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_restrict_le f 2 ν K)

/-- A separate carrier for the collar-local topology.  Its underlying representative remains the
global weak representative, while the seminorm below forgets all three slots off the collar. -/
@[ext]
structure InvariantCompactCollarT (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) where
  global : InvariantWeakW22T I μ b rho δ hE A

namespace InvariantCompactCollarT

variable {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {A : WeakW22Atlas (M := M) I} {C : CompactBoundaryCollar (M := M) I}

instance : Zero (InvariantCompactCollarT I μ b rho δ hE A C) := ⟨⟨0⟩⟩
instance : Add (InvariantCompactCollarT I μ b rho δ hE A C) :=
  ⟨fun u v ↦ ⟨u.global + v.global⟩⟩
instance : Neg (InvariantCompactCollarT I μ b rho δ hE A C) := ⟨fun u ↦ ⟨-u.global⟩⟩
instance : SMul ℝ (InvariantCompactCollarT I μ b rho δ hE A C) :=
  ⟨fun c u ↦ ⟨c • u.global⟩⟩

@[simp] theorem global_zero :
    (0 : InvariantCompactCollarT I μ b rho δ hE A C).global = 0 := rfl
@[simp] theorem global_add (u v : InvariantCompactCollarT I μ b rho δ hE A C) :
    (u + v).global = u.global + v.global := rfl
@[simp] theorem global_neg (u : InvariantCompactCollarT I μ b rho δ hE A C) :
    (-u).global = -u.global := rfl
@[simp] theorem global_smul (c : ℝ) (u : InvariantCompactCollarT I μ b rho δ hE A C) :
    (c • u).global = c • u.global := rfl

instance instAddCommGroupInvariantCompactCollarT :
    AddCommGroup (InvariantCompactCollarT I μ b rho δ hE A C) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleInvariantCompactCollarT :
    Module ℝ (InvariantCompactCollarT I μ b rho δ hE A C) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp
  smul_zero _ := by ext; simp

end InvariantCompactCollarT

/-- The invariant three-slot graph functional localized to the compact collar. -/
def invariantCompactCollarGraphNorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (u : InvariantCompactCollarT I μ b rho δ hE A C) : ℝ :=
  let r := InvariantWeakW22T.raw I μ b u.global
  weakLpTerm r.fn ((MS.mu0 I μ b rho δ).restrict C.carrier) +
    weakLpTerm (invariantGradientNorm I r) ((MS.mu1 I μ b rho δ).restrict C.carrier) +
    weakLpTerm (invariantHessianNorm I hE r) ((MS.mu2 I μ b rho δ).restrict C.carrier)

/-- The collar-local graph functional is an additive-group seminorm. -/
def invariantCompactCollarSeminorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :
    AddGroupSeminorm (InvariantCompactCollarT I μ b rho δ hE A C) where
  toFun := invariantCompactCollarGraphNorm I μ b rho δ hE A C
  map_zero' := by
    simp [invariantCompactCollarGraphNorm, invariantGradientNorm_zero I hE A,
      invariantHessianNorm_zero I hE A, weakLpTerm]
  add_le' u v := by
    have hv0 := weakLpTerm_add_le
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b u.global).value_mem)
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b v.global).value_mem)
    have hv1 := weakLpTerm_le_add_of_pointwise
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b u.global).gradient_mem)
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b v.global).gradient_mem)
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b u.global))
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b v.global))
      (invariantGradientNorm_nonneg I
        (InvariantWeakW22T.raw I μ b u.global + InvariantWeakW22T.raw I μ b v.global))
      (invariantGradientNorm_add_le I hE A (InvariantWeakW22T.raw I μ b u.global)
        (InvariantWeakW22T.raw I μ b v.global))
      ((InvariantWeakW22T.data I μ b (u.global + v.global)).gradient_mem.aestronglyMeasurable.restrict)
    have hv2 := weakLpTerm_le_add_of_pointwise
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b u.global).hessian_mem)
      (MemLp.restrict C.carrier (InvariantWeakW22T.data I μ b v.global).hessian_mem)
      (invariantHessianNorm_nonneg I hE (InvariantWeakW22T.raw I μ b u.global))
      (invariantHessianNorm_nonneg I hE (InvariantWeakW22T.raw I μ b v.global))
      (invariantHessianNorm_nonneg I hE
        (InvariantWeakW22T.raw I μ b u.global + InvariantWeakW22T.raw I μ b v.global))
      (invariantHessianNorm_add_le I hE A (InvariantWeakW22T.raw I μ b u.global)
        (InvariantWeakW22T.raw I μ b v.global))
      ((InvariantWeakW22T.data I μ b (u.global + v.global)).hessian_mem.aestronglyMeasurable.restrict)
    simp only [invariantCompactCollarGraphNorm, InvariantCompactCollarT.global_add,
      InvariantWeakW22T.raw_add, WeakW22Raw.fn_add]
    linarith
  neg' u := by
    rw [invariantCompactCollarGraphNorm, invariantCompactCollarGraphNorm]
    simp [InvariantWeakW22T.raw_neg, invariantGradientNorm_neg I hE A,
      invariantHessianNorm_neg I hE A, weakLpTerm_neg]

instance instSeminormedInvariantCompactCollarT (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :
    SeminormedAddCommGroup (InvariantCompactCollarT I μ b rho δ hE A C) :=
  (invariantCompactCollarSeminorm I μ b rho δ hE A C).toSeminormedAddCommGroup

theorem norm_invariantCompactCollarT (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (u : InvariantCompactCollarT I μ b rho δ hE A C) :
    ‖u‖ = invariantCompactCollarGraphNorm I μ b rho δ hE A C u := rfl

instance instNormedSpaceInvariantCompactCollarT (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :
    NormedSpace ℝ (InvariantCompactCollarT I μ b rho δ hE A C) := {
  InvariantCompactCollarT.instModuleInvariantCompactCollarT
    (I := I) (μ := μ) (b := b) with
  norm_smul_le c u := by
    rw [norm_invariantCompactCollarT, norm_invariantCompactCollarT]
    apply le_of_eq
    rw [invariantCompactCollarGraphNorm, invariantCompactCollarGraphNorm,
      InvariantCompactCollarT.global_smul, InvariantWeakW22T.raw_smul,
      WeakW22Raw.fn_smul, invariantGradientNorm_smul I hE A,
      invariantHessianNorm_smul I hE A]
    simp only [weakLpTerm_smul, Real.norm_eq_abs]
    change |c| * weakLpTerm (InvariantWeakW22T.raw I μ b u.global).fn _ +
        weakLpTerm (|c| • invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.global)) _ +
        weakLpTerm (|c| • invariantHessianNorm I hE
          (InvariantWeakW22T.raw I μ b u.global)) _ = _
    rw [weakLpTerm_smul, weakLpTerm_smul]
    simp only [abs_of_nonneg (abs_nonneg c)]
    ring
}

/-- The localized collar graph seminorm is bounded by the global invariant graph seminorm with
sharp constant one. -/
theorem invariantCompactCollarGraphNorm_le_global (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    invariantCompactCollarGraphNorm I μ b rho δ hE A C ⟨u⟩ ≤ ‖u‖ := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm,
    invariantCompactCollarGraphNorm]
  have h0 := weakLpTerm_restrict_le
    (InvariantWeakW22T.data I μ b u).value_mem C.carrier
  have h1 := weakLpTerm_restrict_le
    (InvariantWeakW22T.data I μ b u).gradient_mem C.carrier
  have h2 := weakLpTerm_restrict_le
    (InvariantWeakW22T.data I μ b u).hessian_mem C.carrier
  linarith

/-- Algebraic restriction from the global weak carrier to the compact-collar seminormed carrier. -/
def invariantCompactCollarRestrictionLinear (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ]
      InvariantCompactCollarT I μ b rho δ hE A C where
  toFun u := ⟨u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual compact-collar restriction is continuous with operator bound one. -/
noncomputable def invariantCompactCollarRestriction (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ]
      InvariantCompactCollarT I μ b rho δ hE A C :=
  (invariantCompactCollarRestrictionLinear I μ b rho δ hE A C).mkContinuous 1 (fun u ↦ by
    change invariantCompactCollarGraphNorm I μ b rho δ hE A C ⟨u⟩ ≤ 1 * ‖u‖
    simpa only [one_mul] using
      invariantCompactCollarGraphNorm_le_global I μ b rho δ hE A C u)

@[simp] theorem invariantCompactCollarRestriction_global (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    (invariantCompactCollarRestriction I μ b rho δ hE A C u).global = u := rfl

theorem norm_invariantCompactCollarRestriction_le (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (C : CompactBoundaryCollar (M := M) I)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    ‖invariantCompactCollarRestriction I μ b rho δ hE A C u‖ ≤ ‖u‖ := by
  rw [norm_invariantCompactCollarT]
  exact invariantCompactCollarGraphNorm_le_global I μ b rho δ hE A C u

end SteklovLean.InvariantWeakW22CollarRestriction

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le

/-- info: 'SteklovLean.InvariantWeakW22CollarRestriction.invariantCompactCollarGraphNorm_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CollarRestriction.invariantCompactCollarGraphNorm_le_global

/-- info: 'SteklovLean.InvariantWeakW22CollarRestriction.invariantCompactCollarRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CollarRestriction.invariantCompactCollarRestriction

end AxiomCheck
