module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section

/-!
# Locally finite affine combinations of local covariant derivatives

This file proves the algebraic connection law and its generic `C^n` locally finite regularity
upgrade.  It does not establish regularity for a particular chart-local connection, or make any
metric, torsion, Levi-Civita, Hessian, or Paper 1 claim.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SteklovLean.LocallyFiniteConnection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]

/-- A locally finite affine combination of covariant derivatives which are valid only on the
sets containing the support of their coefficients is a covariant derivative on all of `M`.

This is algebraic only.  In particular, it does not say that the resulting derivative is of any
`C^k` class. -/
theorem isCovariantDerivativeOn_finsum_affineCombination
    {ι : Type*} {s : ι → Set M}
    {cov : ι → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
    {f : ι → M → 𝕜}
    (hlf : LocallyFinite (fun i ↦ Function.support (f i)))
    (hsupport : ∀ i, Function.support (f i) ⊆ s i)
    (hcov : ∀ i, IsCovariantDerivativeOn F (cov i) (s i))
    (hsum : ∀ x, ∑ᶠ i, f i x = 1) :
    IsCovariantDerivativeOn F (fun σ x ↦ ∑ᶠ i, f i x • cov i σ x) Set.univ := by
  classical
  constructor
  · intro σ τ x hσ hτ _hx
    have hfin : {i | f i x ≠ 0}.Finite := by
      simpa [Function.support] using hlf.point_finite x
    let t : Finset ι := hfin.toFinset
    have hterm (u : Π x : M, V x) :
        Function.support (fun i ↦ f i x • cov i u x) ⊆ (t : Set ι) := by
      intro i hi
      apply hfin.mem_toFinset.mpr
      intro hzero
      apply hi
      simp [hzero]
    have hreduce (u : Π x : M, V x) :
        (∑ᶠ i, f i x • cov i u x) = ∑ i ∈ t, f i x • cov i u x :=
      finsum_eq_sum_of_support_subset _ (hterm u)
    rw [hreduce (σ + τ), hreduce σ, hreduce τ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hfx : f i x ≠ 0 := hfin.mem_toFinset.mp hi
    have hxi : x ∈ s i := hsupport i hfx
    rw [← smul_add, (hcov i).add hσ hτ hxi]
  · intro σ g x hσ hg _hx
    have hfin : {i | f i x ≠ 0}.Finite := by
      simpa [Function.support] using hlf.point_finite x
    let t : Finset ι := hfin.toFinset
    have hterm (u : Π x : M, V x) :
        Function.support (fun i ↦ f i x • cov i u x) ⊆ (t : Set ι) := by
      intro i hi
      apply hfin.mem_toFinset.mpr
      intro hzero
      apply hi
      simp [hzero]
    have hreduce (u : Π x : M, V x) :
        (∑ᶠ i, f i x • cov i u x) = ∑ i ∈ t, f i x • cov i u x :=
      finsum_eq_sum_of_support_subset _ (hterm u)
    have hcoeff : Function.support (fun i ↦ f i x) ⊆ (t : Set ι) := by
      intro i hi
      exact hfin.mem_toFinset.mpr hi
    have hsum_t : ∑ i ∈ t, f i x = 1 := by
      rw [← hsum x]
      exact (finsum_eq_sum_of_support_subset _ hcoeff).symm
    rw [hreduce (g • σ), hreduce σ]
    calc
      ∑ i ∈ t, f i x • cov i (g • σ) x
          = ∑ i ∈ t,
              (g x • f i x • cov i σ x + f i x • (d% g x).smulRight (σ x)) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hfx : f i x ≠ 0 := hfin.mem_toFinset.mp hi
            have hxi : x ∈ s i := hsupport i hfx
            rw [(hcov i).leibniz hσ hg hxi]
            simp [mvfderiv]
            module
      _ = g x • ∑ i ∈ t, f i x • cov i σ x
            + (∑ i ∈ t, f i x) • (d% g x).smulRight (σ x) := by
            rw [Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_smul]
      _ = g x • ∑ i ∈ t, f i x • cov i σ x + (d% g x).smulRight (σ x) := by
            rw [hsum_t]
            simp

set_option linter.style.haveILetI false in
/-- A locally finite affine combination of locally `C^n` covariant derivatives is a bundled
`C^n` covariant derivative when each coefficient is smooth and its topological support is
contained in the local regularity set.

The output sections have the bundled-Hom fibre
`TangentSpace I x →L[𝕜] V x`, with model fibre `E →L[𝕜] F`.  The `tsupport` condition extends
each weighted local section by zero across the complement of its regularity set; then local
finiteness permits Mathlib's section-valued `finsum` theorem.  This is generic infrastructure:
it neither proves the needed local regularity for any particular connection nor changes a Paper 1
field.  The `n ≠ ω` condition is necessary because `C^∞` coefficients need not be analytic. -/
theorem contMDiffCovariantDerivative_finsum_affineCombination
    [IsManifold I 1 M] [VectorBundle 𝕜 F V]
    {ι : Type*} {u : ι → Set M}
    {cov : ι → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
    {f : ι → M → 𝕜} {n : ℕ∞ω}
    (hf : ∀ i, ContMDiff I 𝓘(𝕜, 𝕜) ∞ (f i))
    (hn : n ≠ ω)
    (hlf : LocallyFinite (fun i ↦ Function.support (f i)))
    (hu : ∀ i, IsOpen (u i))
    (htsupport : ∀ i, tsupport (f i) ⊆ u i)
    (hisCov : ∀ i, IsCovariantDerivativeOn F (cov i) (u i))
    (hcov : ∀ i, ContMDiffCovariantDerivativeOn F n (cov i) (u i))
    (hsum : ∀ x, ∑ᶠ i, f i x = 1) :
    CovariantDerivative.ContMDiffCovariantDerivative
      ({ toFun := fun σ x ↦ ∑ᶠ i, f i x • cov i σ x
         isCovariantDerivativeOnUniv :=
           isCovariantDerivativeOn_finsum_affineCombination F hlf
             (fun i ↦ (subset_tsupport (f i)).trans (htsupport i)) hisCov hsum }) n := by
  constructor
  constructor
  intro σ hσ
  letI : (x : M) → TopologicalSpace (TangentSpace I x →L[𝕜] V x) := fun _ ↦ inferInstance
  letI : (x : M) → AddCommGroup (TangentSpace I x →L[𝕜] V x) := fun _ ↦ inferInstance
  letI : (x : M) → Module 𝕜 (TangentSpace I x →L[𝕜] V x) := fun _ ↦ inferInstance
  letI : (x : M) → IsTopologicalAddGroup (TangentSpace I x →L[𝕜] V x) := fun _ ↦ inferInstance
  letI : (x : M) → ContinuousSMul 𝕜 (TangentSpace I x →L[𝕜] V x) := fun _ ↦ inferInstance
  have hn_infty : n ≤ ∞ := by
    obtain ⟨n', rfl⟩ := WithTop.ne_top_iff_exists.mp hn
    exact WithTop.coe_le_coe.mpr le_top
  change ContMDiffOn I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
    (fun x ↦ (⟨x, ∑ᶠ i, f i x • cov i σ x⟩ :
      TotalSpace (E →L[𝕜] F) fun x ↦ TangentSpace I x →L[𝕜] V x)) Set.univ
  apply ContMDiff.contMDiffOn
  apply ContMDiff.finsum_section_of_locallyFinite
    (t := fun i x ↦ f i x • cov i σ x)
  · apply hlf.subset
    intro i x hx
    change f i x ≠ 0
    intro hzero
    apply hx
    simp [hzero]
  · intro i
    apply ContMDiffOn.smul_section_of_tsupport
      ((hf i).of_le hn_infty).contMDiffOn (hu i) (htsupport i)
    exact (hcov i).contMDiff (hσ.mono (Set.subset_univ _))

/-- A locally finite affine combination of local tangent covariant derivatives is torsion-free
when each summand satisfies the torsion identity on the support of its coefficient.  This glues a
separately supplied local torsion proof; it does not prove that a chart-coordinate derivative has
that identity. -/
theorem torsion_eq_zero_finsum_affineCombination
    [IsManifold I 2 M] [CompleteSpace 𝕜] [CompleteSpace E] [FiniteDimensional 𝕜 E]
    {ι : Type*} {s : ι → Set M}
    {cov : ι → (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}
    {f : ι → M → 𝕜}
    (hlf : LocallyFinite (fun i ↦ Function.support (f i)))
    (hsupport : ∀ i, Function.support (f i) ⊆ s i)
    (hcov : ∀ i, IsCovariantDerivativeOn E (cov i) (s i))
    (htorsion : ∀ i {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x → x ∈ s i →
        cov i Y x (X x) - cov i X x (Y x) = VectorField.mlieBracket I X Y x)
    (hsum : ∀ x, ∑ᶠ i, f i x = 1) :
    ({ toFun := fun σ x ↦ ∑ᶠ i, f i x • cov i σ x
       isCovariantDerivativeOnUniv :=
         isCovariantDerivativeOn_finsum_affineCombination E hlf hsupport hcov hsum } :
      CovariantDerivative I E (fun x : M ↦ TangentSpace I x)).torsion = 0 := by
  classical
  let covsum : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
    { toFun := fun σ x ↦ ∑ᶠ i, f i x • cov i σ x
      isCovariantDerivativeOnUniv :=
        isCovariantDerivativeOn_finsum_affineCombination E hlf hsupport hcov hsum }
  change covsum.torsion = 0
  apply (CovariantDerivative.torsion_eq_zero_iff covsum).mpr
  intro X Y x hX hY
  have hfin : {i | f i x ≠ 0}.Finite := by
    simpa [Function.support] using hlf.point_finite x
  let t : Finset ι := hfin.toFinset
  have hterm (u : Π x : M, TangentSpace I x) :
      Function.support (fun i ↦ f i x • cov i u x) ⊆ (t : Set ι) := by
    intro i hi
    apply hfin.mem_toFinset.mpr
    intro hzero
    apply hi
    simp [hzero]
  have hreduce (u : Π x : M, TangentSpace I x) :
      (∑ᶠ i, f i x • cov i u x) = ∑ i ∈ t, f i x • cov i u x :=
    finsum_eq_sum_of_support_subset _ (hterm u)
  have hcoeff : Function.support (fun i ↦ f i x) ⊆ (t : Set ι) := by
    intro i hi
    exact hfin.mem_toFinset.mpr hi
  have hsum_t : ∑ i ∈ t, f i x = 1 := by
    rw [← hsum x]
    exact (finsum_eq_sum_of_support_subset _ hcoeff).symm
  dsimp only [covsum]
  rw [hreduce Y, hreduce X]
  rw [sum_apply, sum_apply]
  simp only [smul_apply]
  calc
    (∑ i ∈ t, f i x • cov i Y x (X x)) - ∑ i ∈ t, f i x • cov i X x (Y x) =
        ∑ i ∈ t, f i x • (cov i Y x (X x) - cov i X x (Y x)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_sub]
    _ = ∑ i ∈ t, f i x • VectorField.mlieBracket I X Y x := by
      apply Finset.sum_congr rfl
      intro i hi
      have hfx : f i x ≠ 0 := hfin.mem_toFinset.mp hi
      rw [htorsion i hX hY (hsupport i hfx)]
    _ = (∑ i ∈ t, f i x) • VectorField.mlieBracket I X Y x := by
      rw [Finset.sum_smul]
    _ = VectorField.mlieBracket I X Y x := by
      rw [hsum_t, one_smul]

section AxiomCheck

/-- info: 'SteklovLean.LocallyFiniteConnection.isCovariantDerivativeOn_finsum_affineCombination'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocallyFiniteConnection.isCovariantDerivativeOn_finsum_affineCombination

/-- info: 'SteklovLean.LocallyFiniteConnection.contMDiffCovariantDerivative_finsum_affineCombination'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocallyFiniteConnection.contMDiffCovariantDerivative_finsum_affineCombination

/-- info: 'SteklovLean.LocallyFiniteConnection.torsion_eq_zero_finsum_affineCombination'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocallyFiniteConnection.torsion_eq_zero_finsum_affineCombination

end AxiomCheck

end SteklovLean.LocallyFiniteConnection
