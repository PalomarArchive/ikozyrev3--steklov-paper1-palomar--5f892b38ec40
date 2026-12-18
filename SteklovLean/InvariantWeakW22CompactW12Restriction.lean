module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CompatibleQuadraticHilbert
public import SteklovLean.InvariantWeakW22CollarRestriction

@[expose] public section

/-!
# Compact-region W¹,² restriction of invariant weak W²,² data

This file defines the lower-order operator required by the interior Rellich step.  On a compact
region it retains exactly the value and covariant-gradient slots and forgets the Hessian.  The
restriction has norm at most one for the auxiliary graph norm and therefore extends to the exact
quadratic Hilbert space used by the original compatible Laplacian.

Compactness is deliberately not asserted here: that is precisely the remaining local
Rellich--Kondrachov theorem.
-/

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.InvariantWeakW22CompactW12Restriction

set_option maxHeartbeats 1000000

open SteklovLean.GenuineWeakW22
open SteklovLean.InvariantWeakW22
open SteklovLean.InvariantWeakNormComparison
open SteklovLean.LeviCompatibleWeakW22
open SteklovLean.ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

private theorem compact_pi {ι W : Type*} [Finite ι] [Zero W] [TopologicalSpace W]
    {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (f : ∀ i, W → Z i) (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun w i ↦ f i w) := by
  choose K hK hF using hf
  refine ⟨Set.pi Set.univ K, isCompact_univ_pi hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hF] with w hw
  exact fun i _ ↦ hw i

/-- A compact region on which the lower-order Sobolev norm is measured. -/
structure CompactRegion where
  carrier : Set M
  isCompact_carrier : IsCompact carrier

namespace CompactRegion

/-- The union of two compact lower-order regions. -/
def union (K L : CompactRegion (M := M)) : CompactRegion (M := M) where
  carrier := K.carrier ∪ L.carrier
  isCompact_carrier := K.isCompact_carrier.union L.isCompact_carrier

@[simp] theorem union_carrier (K L : CompactRegion (M := M)) :
    (K.union L).carrier = K.carrier ∪ L.carrier := rfl

/-- A finite family of compact lower-order regions has a compact union. -/
def finiteUnion {κ : Type*} [Finite κ] (K : κ → CompactRegion (M := M)) :
    CompactRegion (M := M) where
  carrier := ⋃ i, (K i).carrier
  isCompact_carrier := isCompact_iUnion (fun i ↦ (K i).isCompact_carrier)

@[simp] theorem finiteUnion_carrier {κ : Type*} [Finite κ]
    (K : κ → CompactRegion (M := M)) :
    (finiteUnion K).carrier = ⋃ i, (K i).carrier := rfl

theorem subset_finiteUnion {κ : Type*} [Finite κ] (K : κ → CompactRegion (M := M))
    (i : κ) : (K i).carrier ⊆ (finiteUnion K).carrier := by
  exact subset_iUnion (fun j ↦ (K j).carrier) i

end CompactRegion

/-- The localized lower-order carrier.  The global representative is retained so that its weak
value and differential have their original, already verified meaning. -/
@[ext]
structure CompactW12T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) where
  global : InvariantWeakW22T I μ b rho δ hE A

namespace CompactW12T

variable {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
  {A : WeakW22Atlas (M := M) I} {K : CompactRegion (M := M)}

instance : Zero (CompactW12T I μ b rho δ hE A K) := ⟨⟨0⟩⟩
instance : Add (CompactW12T I μ b rho δ hE A K) :=
  ⟨fun u v ↦ ⟨u.global + v.global⟩⟩
instance : Neg (CompactW12T I μ b rho δ hE A K) := ⟨fun u ↦ ⟨-u.global⟩⟩
instance : SMul ℝ (CompactW12T I μ b rho δ hE A K) :=
  ⟨fun c u ↦ ⟨c • u.global⟩⟩

@[simp] theorem global_zero : (0 : CompactW12T I μ b rho δ hE A K).global = 0 := rfl
@[simp] theorem global_add (u v : CompactW12T I μ b rho δ hE A K) :
    (u + v).global = u.global + v.global := rfl
@[simp] theorem global_neg (u : CompactW12T I μ b rho δ hE A K) :
    (-u).global = -u.global := rfl
@[simp] theorem global_smul (c : ℝ) (u : CompactW12T I μ b rho δ hE A K) :
    (c • u).global = c • u.global := rfl

instance : AddCommGroup (CompactW12T I μ b rho δ hE A K) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ (CompactW12T I μ b rho δ hE A K) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp
  smul_zero _ := by ext; simp

end CompactW12T

/-- The compact-region W¹,² graph functional: value plus covariant gradient, with no Hessian
slot. -/
def compactW12GraphNorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) (u : CompactW12T I μ b rho δ hE A K) : ℝ :=
  let r := InvariantWeakW22T.raw I μ b u.global
  weakLpTerm r.fn ((MS.mu0 I μ b rho δ).restrict K.carrier) +
    weakLpTerm (invariantGradientNorm I r) ((MS.mu1 I μ b rho δ).restrict K.carrier)

def compactW12Seminorm (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) :
    AddGroupSeminorm (CompactW12T I μ b rho δ hE A K) where
  toFun := compactW12GraphNorm I μ b rho δ hE A K
  map_zero' := by
    simp [compactW12GraphNorm, invariantGradientNorm_zero I hE A, weakLpTerm]
  add_le' u v := by
    have hv0 := weakLpTerm_add_le
      (MemLp.restrict K.carrier (InvariantWeakW22T.data I μ b u.global).value_mem)
      (MemLp.restrict K.carrier (InvariantWeakW22T.data I μ b v.global).value_mem)
    have hv1 := weakLpTerm_le_add_of_pointwise
      (MemLp.restrict K.carrier (InvariantWeakW22T.data I μ b u.global).gradient_mem)
      (MemLp.restrict K.carrier (InvariantWeakW22T.data I μ b v.global).gradient_mem)
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b u.global))
      (invariantGradientNorm_nonneg I (InvariantWeakW22T.raw I μ b v.global))
      (invariantGradientNorm_nonneg I
        (InvariantWeakW22T.raw I μ b u.global + InvariantWeakW22T.raw I μ b v.global))
      (invariantGradientNorm_add_le I hE A (InvariantWeakW22T.raw I μ b u.global)
        (InvariantWeakW22T.raw I μ b v.global))
      ((InvariantWeakW22T.data I μ b (u.global + v.global)).gradient_mem.restrict K.carrier).aestronglyMeasurable
    simp only [compactW12GraphNorm, CompactW12T.global_add,
      InvariantWeakW22T.raw_add, WeakW22Raw.fn_add]
    linarith
  neg' u := by
    rw [compactW12GraphNorm, compactW12GraphNorm]
    simp [InvariantWeakW22T.raw_neg, invariantGradientNorm_neg I hE A, weakLpTerm_neg]

instance (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (K : CompactRegion (M := M)) :
    SeminormedAddCommGroup (CompactW12T I μ b rho δ hE A K) :=
  (compactW12Seminorm I μ b rho δ hE A K).toSeminormedAddCommGroup

theorem norm_compactW12T (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) (u : CompactW12T I μ b rho δ hE A K) :
    ‖u‖ = compactW12GraphNorm I μ b rho δ hE A K u := rfl

instance (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (K : CompactRegion (M := M)) :
    NormedSpace ℝ (CompactW12T I μ b rho δ hE A K) := {
  CompactW12T.instModule (I := I) (μ := μ) (b := b) with
  norm_smul_le c u := by
    rw [norm_compactW12T, norm_compactW12T]
    apply le_of_eq
    rw [compactW12GraphNorm, compactW12GraphNorm, CompactW12T.global_smul,
      InvariantWeakW22T.raw_smul, WeakW22Raw.fn_smul,
      invariantGradientNorm_smul I hE A]
    simp only [weakLpTerm_smul, Real.norm_eq_abs]
    change |c| * weakLpTerm (InvariantWeakW22T.raw I μ b u.global).fn _ +
        weakLpTerm (|c| • invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.global)) _ = _
    rw [weakLpTerm_smul]
    simp only [abs_of_nonneg (abs_nonneg c)]
    ring
}

/-- Restriction to the two lower-order slots never increases the global three-slot norm. -/
theorem compactW12GraphNorm_le_global (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) (u : InvariantWeakW22T I μ b rho δ hE A) :
    compactW12GraphNorm I μ b rho δ hE A K ⟨u⟩ ≤ ‖u‖ := by
  rw [norm_invariantWeakW22T, invariantWeakW22GraphNorm, compactW12GraphNorm]
  have h0 := SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le
    (InvariantWeakW22T.data I μ b u).value_mem K.carrier
  have h1 := SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le
    (InvariantWeakW22T.data I μ b u).gradient_mem K.carrier
  have h2 := weakLpTerm_nonneg (invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u))
    (MS.mu2 I μ b rho δ)
  linarith

/-- Enlarging the compact region can only increase its localized W12 graph norm. -/
theorem compactW12GraphNorm_mono (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    {K L : CompactRegion (M := M)} (hKL : K.carrier ⊆ L.carrier)
    (u : InvariantWeakW22T I μ b rho δ hE A) :
    compactW12GraphNorm I μ b rho δ hE A K ⟨u⟩ ≤
      compactW12GraphNorm I μ b rho δ hE A L ⟨u⟩ := by
  let f0 := (InvariantWeakW22T.raw I μ b u).fn
  let f1 := invariantGradientNorm I (InvariantWeakW22T.raw I μ b u)
  have hm0 := SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le
    ((InvariantWeakW22T.data I μ b u).value_mem.restrict L.carrier) K.carrier
  have hm1 := SteklovLean.InvariantWeakW22CollarRestriction.weakLpTerm_restrict_le
    ((InvariantWeakW22T.data I μ b u).gradient_mem.restrict L.carrier) K.carrier
  rw [Measure.restrict_restrict_of_subset hKL] at hm0 hm1
  simp only [compactW12GraphNorm]
  exact add_le_add hm0 hm1

def compactW12RestrictionLinear (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) :
    InvariantWeakW22T I μ b rho δ hE A →ₗ[ℝ] CompactW12T I μ b rho δ hE A K where
  toFun u := ⟨u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual bounded lower-order restriction on invariant representatives. -/
def compactW12Restriction (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) :
    InvariantWeakW22T I μ b rho δ hE A →L[ℝ] CompactW12T I μ b rho δ hE A K :=
  (compactW12RestrictionLinear I μ b rho δ hE A K).mkContinuous 1 (fun u ↦ by
    change compactW12GraphNorm I μ b rho δ hE A K ⟨u⟩ ≤ 1 * ‖u‖
    simpa only [one_mul] using compactW12GraphNorm_le_global I μ b rho δ hE A K u)

@[simp] theorem compactW12Restriction_global (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) (u : InvariantWeakW22T I μ b rho δ hE A) :
    (compactW12Restriction I μ b rho δ hE A K u).global = u := rfl

section Compatible

variable (F : C2Immersion (M := M) I)

/-- Restriction of original Levi-compatible representatives to compact W¹,² data. -/
def compatibleCompactW12Restriction (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) :
    CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ] CompactW12T I μ b rho δ hE A K :=
  (compactW12Restriction I μ b rho δ hE A K).comp
    (compatibleSubmodule I b F A μ rho δ hE).subtypeL

/-- The compact-region restriction on the exact quadratic Hilbert space of the article.  Its
codomain is the separated completion of the localized W¹,² carrier. -/
def quadraticCompactW12Restriction (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) :
  CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
      UniformSpace.Completion (CompactW12T I μ b rho δ hE A K) :=
  (compatibleCompactW12Restriction I μ b F rho δ hE A K).completion.comp
    (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A).toContinuousLinearMap

theorem quadraticCompactW12Restriction_ofRaw (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    quadraticCompactW12Restriction I μ b F rho δ hE A K
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u) =
      (compatibleCompactW12Restriction I μ b F rho δ hE A K u :
        UniformSpace.Completion (CompactW12T I μ b rho δ hE A K)) := by
  rw [quadraticCompactW12Restriction, ContinuousLinearMap.comp_apply]
  change (compatibleCompactW12Restriction I μ b F rho δ hE A K).completion
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u)) = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw,
    ContinuousLinearMap.completion_apply_coe]

/-- The completed compact-restriction norm is monotone under inclusion of
compact regions. -/
theorem norm_quadraticCompactW12Restriction_mono (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {K L : CompactRegion (M := M)} (hKL : K.carrier ⊆ L.carrier)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖quadraticCompactW12Restriction I μ b F rho δ hE A K x‖ ≤
      ‖quadraticCompactW12Restriction I μ b F rho δ hE A L x‖ := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [quadraticCompactW12Restriction_ofRaw, quadraticCompactW12Restriction_ofRaw,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact compactW12GraphNorm_mono I μ b rho δ hE A hKL u.1

/-- A finite sum of localized restriction energies is controlled by the one
restriction on their compact union. -/
theorem sum_norm_quadraticCompactW12Restriction_sq_le_finiteUnion {r : ℕ}
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (K : Fin r → CompactRegion (M := M))
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    (∑ i, ‖quadraticCompactW12Restriction I μ b F rho δ hE A (K i) x‖ ^ 2) ≤
      r * ‖quadraticCompactW12Restriction I μ b F rho δ hE A
        (CompactRegion.finiteUnion K) x‖ ^ 2 := by
  have hi (i : Fin r) :
      ‖quadraticCompactW12Restriction I μ b F rho δ hE A (K i) x‖ ^ 2 ≤
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A
          (CompactRegion.finiteUnion K) x‖ ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_quadraticCompactW12Restriction_mono
      I μ b F rho δ hE A hrho hpos (CompactRegion.subset_finiteUnion K i) x) 2
  calc
    _ ≤ ∑ _i : Fin r, ‖quadraticCompactW12Restriction I μ b F rho δ hE A
        (CompactRegion.finiteUnion K) x‖ ^ 2 := Finset.sum_le_sum (fun i _ ↦ hi i)
    _ = r * ‖quadraticCompactW12Restriction I μ b F rho δ hE A
        (CompactRegion.finiteUnion K) x‖ ^ 2 := by simp

theorem norm_quadraticCompactW12Restriction_le (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M))
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖quadraticCompactW12Restriction I μ b F rho δ hE A K x‖ ≤
      Real.sqrt 3 * ‖x‖ := by
  have hcompletion
      (y : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :
      ‖(compatibleCompactW12Restriction I μ b F rho δ hE A K).completion y‖ ≤ ‖y‖ := by
    induction y using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u =>
      rw [ContinuousLinearMap.completion_apply_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        norm_compactW12T]
      exact compactW12GraphNorm_le_global I μ b rho δ hE A K u.1
  calc
    ‖quadraticCompactW12Restriction I μ b F rho δ hE A K x‖ ≤
        ‖CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A x‖ := by
      exact hcompletion _
    _ ≤ Real.sqrt 3 * ‖x‖ := CompatibleQuadraticHilbert.norm_equiv_le I μ b F rho δ hE A x

/-- The exact remaining interior Rellich statement for the compact region `K`.  Unlike an
existential compact-error interface, this names the concrete restriction operator whose value and
gradient slots occur in the local estimate. -/
def InteriorRellich (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : CompactRegion (M := M)) : Prop :=
  IsCompactOperator
    ((quadraticCompactW12Restriction I μ b F rho δ hE A K :
      CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
        UniformSpace.Completion (CompactW12T I μ b rho δ hE A K)) :
      CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →
        UniformSpace.Completion (CompactW12T I μ b rho δ hE A K))

/-- Simultaneous restriction to a finite compact family, on the same exact quadratic source. -/
def finiteQuadraticCompactW12Restriction {r : ℕ} (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : Fin r → CompactRegion (M := M)) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
      (∀ i, UniformSpace.Completion (CompactW12T I μ b rho δ hE A (K i))) :=
  ContinuousLinearMap.pi (fun i ↦ quadraticCompactW12Restriction I μ b F rho δ hE A (K i))

/-- Once local Rellich is proved in every member of a finite compact atlas, no further
compactness theorem is needed for their simultaneous restriction. -/
theorem finiteInteriorRellich {r : ℕ} (rho : M → ℝ) (δ : ℝ)
    (hE : Module.finrank ℝ E = 2) (A : WeakW22Atlas (M := M) I)
    (K : Fin r → CompactRegion (M := M))
    (hK : ∀ i, InteriorRellich I μ b F rho δ hE A (K i)) :
    IsCompactOperator
      ((finiteQuadraticCompactW12Restriction I μ b F rho δ hE A K :
        CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
          (∀ i, UniformSpace.Completion (CompactW12T I μ b rho δ hE A (K i)))) :
        CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →
          (∀ i, UniformSpace.Completion (CompactW12T I μ b rho δ hE A (K i)))) := by
  exact compact_pi _ hK

end Compatible

end SteklovLean.InvariantWeakW22CompactW12Restriction

section AxiomCheck

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.compactW12Restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.compactW12Restriction

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.quadraticCompactW12Restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.quadraticCompactW12Restriction

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.finiteInteriorRellich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.finiteInteriorRellich

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.union

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.union_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.union_carrier

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.finiteUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.finiteUnion

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.finiteUnion_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.finiteUnion_carrier

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.subset_finiteUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.CompactRegion.subset_finiteUnion

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.compactW12GraphNorm_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.compactW12GraphNorm_mono

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.norm_quadraticCompactW12Restriction_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.norm_quadraticCompactW12Restriction_mono

/-- info: 'SteklovLean.InvariantWeakW22CompactW12Restriction.sum_norm_quadraticCompactW12Restriction_sq_le_finiteUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InvariantWeakW22CompactW12Restriction.sum_norm_quadraticCompactW12Restriction_sq_le_finiteUnion

end AxiomCheck
