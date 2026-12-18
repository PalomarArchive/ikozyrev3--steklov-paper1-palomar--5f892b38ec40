module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Cutoff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Algebra.Monoid

@[expose] public section

/-!
# Partition-of-unity bookkeeping for the manifold gluing

Meyers–Serrin on a manifold cuts a Sobolev function into chart-sized pieces, approximates each in
its chart, and adds the approximants up.  This file is the adding-up: the partition of unity, the
extraction of a *finite* sub-family on a compact, and the subadditivity of the seminorm over a
`Finset` sum.

## The two hypotheses this costs, and the one it does not

A scouting round established, with control experiments, exactly what a partition of unity costs
here:

* `[IsManifold I ∞ M]` — `SmoothPartitionOfUnity` is hard-wired to `C^∞`; there is no
  `ContMDiffPartitionOfUnity n` in Mathlib.  The upgrade is **free**: an instance recovers
  `IsManifold I 1 M`, so every other statement in the package still typechecks verbatim.
* `[T2Space M]` — genuinely **not** derivable.  `ModelWithCorners` gives only `T1Space`, and its
  own docstring says "regardless of whether it is Hausdorff": the line with two origins is a second
  countable, locally Euclidean, T1, non-Hausdorff charted space.  This is no restriction for the
  thesis, whose manifolds are Riemannian and hence metric.
* `[SigmaCompactSpace M]` — **not** assumed.  It is derived from the block below
  (`sigmaCompact_of_block`): finite dimensionality makes the model locally compact, that transfers
  to the manifold, and second countability finishes.

A Lean note worth keeping: the instance-only lemmas here do not mention `I` in their conclusions,
so Lean's automatic variable inclusion drops `E`, `H`, `I` and the proofs fail with "unknown
identifier".  `include I in` before the theorem is what fixes it.
-/

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

open SteklovLean SteklovLean.Pointwise SteklovLean.MS

noncomputable section

namespace SteklovLean.PartGlue

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-! ## 1. sigma-compactness is FREE -/

set_option linter.unusedSectionVars false in
include I in
theorem sigmaCompact_of_block : SigmaCompactSpace M := by
  have hE : LocallyCompactSpace E := inferInstance
  have hH : LocallyCompactSpace H := I.locallyCompactSpace
  have hM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  infer_instance

/-! ## 2. A smooth partition of unity subordinate to the chart cover -/

set_option linter.unusedSectionVars false in
include I in
/-- **Chart partition of unity.**  Indexed by the points of `M` itself: `chi i` is supported in
the source of the chart AT `i`. -/
theorem exists_chartPartition [T2Space M] [IsManifold I ∞ M] :
    ∃ chi : M → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i)) ∧
      (∀ i x, 0 ≤ chi i x) ∧
      (∀ i x, chi i x ≤ 1) ∧
      (∀ i, tsupport (chi i) ⊆ (chartAt H i).source) ∧
      LocallyFinite (fun i ↦ Function.support (chi i)) ∧
      (∀ x, ∑ᶠ i, chi i x = 1) := by
  have : SigmaCompactSpace M := sigmaCompact_of_block I
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  refine ⟨fun i ↦ (f i : M → ℝ), fun i ↦ (f i).contMDiff, fun i x ↦ f.nonneg i x,
    fun i x ↦ f.le_one i x, hf, f.locallyFinite, fun x ↦ f.sum_eq_one (mem_univ x)⟩

/-! ## 3. On a compact set only finitely many members of a locally finite family survive -/

set_option linter.unusedSectionVars false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)] in
/-- **The key finiteness lemma.**  If the supports of `chi i` form a locally finite family and `S`
is compact, then ONE finite index set `t` works simultaneously at every point of `S`: on `S` the
`finsum` over the whole index type collapses to the `Finset` sum over `t`. -/
theorem exists_finset_finsum_eq_on_compact {κ : Type*} {chi : κ → M → ℝ}
    (hlf : LocallyFinite fun i ↦ Function.support (chi i))
    {S : Set M} (hS : IsCompact S) :
    ∃ t : Finset κ, (∀ i, i ∉ t → ∀ x ∈ S, chi i x = 0) ∧
      ∀ x ∈ S, ∑ᶠ i, chi i x = ∑ i ∈ t, chi i x := by
  classical
  have hfin : {i | (Function.support (chi i) ∩ S).Nonempty}.Finite :=
    hlf.finite_nonempty_inter_compact hS
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro i hi x hxS
    by_contra hne
    exact hi (hfin.mem_toFinset.2 ⟨x, hne, hxS⟩)
  · intro x hxS
    refine finsum_eq_sum_of_support_subset _ (fun i hi ↦ ?_)
    have : chi i x ≠ 0 := hi
    simpa using hfin.mem_toFinset.2 ⟨x, this, hxS⟩

/-! ## 4. The `W^{1,2}_delta` seminorm is subadditive over a `Finset` -/

set_option linter.unusedSectionVars false in
/-- the underlying-function map of the carrier, as an additive homomorphism -/
def fnHom : C1dT I μ b rho δ →+ (M → ℝ) where
  toFun := C1dT.fn I μ b rho δ
  map_zero' := rfl
  map_add' _ _ := rfl

set_option linter.unusedSectionVars false in
theorem fn_finset_sum {κ : Type*} (v : κ → C1dT I μ b rho δ) (t : Finset κ) :
    C1dT.fn I μ b rho δ (∑ i ∈ t, v i) = ∑ i ∈ t, C1dT.fn I μ b rho δ (v i) :=
  map_sum (fnHom I μ b rho δ) v t

set_option linter.unusedSectionVars false in
/-- the `Finset` triangle inequality on the carrier -/
theorem norm_C1dT_sum_le {κ : Type*} (v : κ → C1dT I μ b rho δ) (t : Finset κ) :
    ‖∑ i ∈ t, v i‖ ≤ ∑ i ∈ t, ‖v i‖ := norm_sum_le t v

set_option linter.unusedSectionVars false in
/-- **The seminorm arithmetic the gluing needs.**  `w12Norm` of a finite sum of carrier members is
at most the sum of their `w12Norm`s. -/
theorem w12Norm_finset_sum_le {κ : Type*} {f : κ → M → ℝ}
    (hf : ∀ i, f i ∈ C1d I μ b rho δ) (t : Finset κ) :
    w12Norm I μ b rho δ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, w12Norm I μ b rho δ (f i) := by
  set v : κ → C1dT I μ b rho δ := fun i ↦ (⟨f i, hf i⟩ : ↥(C1d I μ b rho δ)) with hv
  have hfn : ∀ i, C1dT.fn I μ b rho δ (v i) = f i := fun i ↦ rfl
  calc w12Norm I μ b rho δ (∑ i ∈ t, f i) = ‖∑ i ∈ t, v i‖ := by
        rw [norm_C1dT, fn_finset_sum]
        simp only [hfn]
    _ ≤ ∑ i ∈ t, ‖v i‖ := norm_C1dT_sum_le I μ b rho δ v t
    _ = ∑ i ∈ t, w12Norm I μ b rho δ (f i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_C1dT, hfn]

set_option linter.unusedSectionVars false in
/-- the finite sum stays in the carrier -/
theorem sum_mem_C1d {κ : Type*} {f : κ → M → ℝ} (hf : ∀ i, f i ∈ C1d I μ b rho δ) (t : Finset κ) :
    (∑ i ∈ t, f i) ∈ C1d I μ b rho δ :=
  Submodule.sum_mem _ fun i _ ↦ hf i

set_option linter.unusedSectionVars false in
/-- **No-vacuity certificate for the `.toReal` in `w12Norm`.**  Both `ENNReal` quantities that
`aTerm`/`bTerm` truncate are FINITE for every member of the carrier — including the finite sums
produced above — so the real-valued inequalities of this section are not satisfied by an infinite
norm silently collapsing to `0`. -/
theorem eLpNorm_ne_top_of_mem_C1d {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ) :
    eLpNorm f 2 (mu0 I μ b rho δ) ≠ ⊤ ∧
      eLpNorm (dfNorm I f) 2 (mu1 I μ b rho δ) ≠ ⊤ :=
  ⟨hf.2.1.eLpNorm_ne_top, hf.2.2.eLpNorm_ne_top⟩

set_option linter.unusedSectionVars false in
/-- the same, for the finite sums this file produces -/
theorem eLpNorm_sum_ne_top {κ : Type*} {f : κ → M → ℝ} (hf : ∀ i, f i ∈ C1d I μ b rho δ)
    (t : Finset κ) :
    eLpNorm (∑ i ∈ t, f i) 2 (mu0 I μ b rho δ) ≠ ⊤ ∧
      eLpNorm (dfNorm I (∑ i ∈ t, f i)) 2 (mu1 I μ b rho δ) ≠ ⊤ :=
  eLpNorm_ne_top_of_mem_C1d I μ b rho δ (sum_mem_C1d I μ b rho δ hf t)

/-! ## 5. A smooth compactly supported cutoff equal to `1` on a compact set -/

set_option linter.unusedSectionVars false in
include I in
theorem exists_smooth_cutoff_one_on_compact [T2Space M] [IsManifold I ∞ M]
    {K : Set M} (hK : IsCompact K) :
    ∃ psi : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ psi ∧ HasCompactSupport psi ∧ ∀ x ∈ K, psi x = 1 := by
  have hsc : SigmaCompactSpace M := sigmaCompact_of_block I
  have hH : LocallyCompactSpace H := I.locallyCompactSpace
  have hM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  obtain ⟨g, h1, h0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hK.isClosed hKK'
  exact ⟨g, g.contMDiff, HasCompactSupport.intro hK'c h0, fun x hx ↦ h1.self_of_nhdsSet x hx⟩

/-! ## 6. Capstone: the chart decomposition of a compactly supported carrier element -/

set_option linter.unusedSectionVars false in
/-- **The gluing decomposition.**  A compactly supported member of the carrier is a FINITE sum of
carrier members, each compactly supported inside a single chart source, and the `W^{1,2}_delta`
norm of the whole is at most the sum of the norms of the pieces. -/
theorem chartPartition_decomposition [T2Space M] [IsManifold I ∞ M]
    (hrhoc : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    {chi : M → M → ℝ}
    (hchi : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hlf : LocallyFinite fun i ↦ Function.support (chi i))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    {f : M → ℝ} (hf : f ∈ C1d I μ b rho δ) (hfc : HasCompactSupport f) :
    ∃ t : Finset M,
      (f = ∑ i ∈ t, fun x ↦ chi i x * f x) ∧
      (∀ i, (fun x ↦ chi i x * f x) ∈ C1d I μ b rho δ) ∧
      (∀ i, HasCompactSupport fun x ↦ chi i x * f x) ∧
      (∀ i, (tsupport fun x ↦ chi i x * f x) ⊆ (chartAt H i).source) ∧
      w12Norm I μ b rho δ f ≤ ∑ i ∈ t, w12Norm I μ b rho δ (fun x ↦ chi i x * f x) := by
  classical
  -- a cutoff that is `1` on the (compact) support of `f`
  obtain ⟨psi, hpsim, hpsic, hpsi1⟩ := exists_smooth_cutoff_one_on_compact I hfc
  have key : ∀ i, (fun x ↦ chi i x * psi x * f x) = fun x ↦ chi i x * f x := by
    intro i
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [hpsi1 x hx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  -- each piece is in the carrier
  have hmem : ∀ i, (fun x ↦ chi i x * f x) ∈ C1d I μ b rho δ := by
    intro i
    have hcm : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x ↦ chi i x * psi x) :=
      (((hchi i).mul hpsim)).of_le (by exact_mod_cast le_top)
    have hcs : HasCompactSupport (fun x ↦ chi i x * psi x) :=
      HasCompactSupport.mul_left hpsic
    have := SteklovLean.Cutoff.mem_C1d_mul I μ b rho δ hcm hcs hrhoc hrhop hf
    rwa [key i] at this
  -- each piece is compactly supported inside one chart
  have hcpt : ∀ i, HasCompactSupport fun x ↦ chi i x * f x := fun i ↦
    HasCompactSupport.mul_left hfc
  have hts : ∀ i, (tsupport fun x ↦ chi i x * f x) ⊆ (chartAt H i).source := fun i ↦
    tsupport_mul_subset_left.trans (hsub i)
  -- the finite index set
  obtain ⟨t, -, ht⟩ := exists_finset_finsum_eq_on_compact (chi := chi) hlf hfc
  have hdec : f = ∑ i ∈ t, fun x ↦ chi i x * f x := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ tsupport f
    · have h1 : ∑ i ∈ t, chi i x = 1 := by rw [← ht x hx]; exact hsum x
      rw [← Finset.sum_mul, h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  refine ⟨t, hdec, hmem, hcpt, hts, ?_⟩
  calc w12Norm I μ b rho δ f
      = w12Norm I μ b rho δ (∑ i ∈ t, fun x ↦ chi i x * f x) := by rw [← hdec]
    _ ≤ ∑ i ∈ t, w12Norm I μ b rho δ (fun x ↦ chi i x * f x) :=
        w12Norm_finset_sum_le I μ b rho δ hmem t

end Manifold

end SteklovLean.PartGlue

section AxiomCheck
open SteklovLean.PartGlue
/-- info: 'SteklovLean.PartGlue.sigmaCompact_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.sigmaCompact_of_block
/-- info: 'SteklovLean.PartGlue.exists_chartPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.exists_chartPartition
/-- info: 'SteklovLean.PartGlue.exists_finset_finsum_eq_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.exists_finset_finsum_eq_on_compact
/-- info: 'SteklovLean.PartGlue.fnHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.fnHom
/-- info: 'SteklovLean.PartGlue.fn_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.fn_finset_sum
/-- info: 'SteklovLean.PartGlue.norm_C1dT_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.norm_C1dT_sum_le
/-- info: 'SteklovLean.PartGlue.w12Norm_finset_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.w12Norm_finset_sum_le
/-- info: 'SteklovLean.PartGlue.sum_mem_C1d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.sum_mem_C1d
/-- info: 'SteklovLean.PartGlue.eLpNorm_ne_top_of_mem_C1d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.eLpNorm_ne_top_of_mem_C1d
/-- info: 'SteklovLean.PartGlue.eLpNorm_sum_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.eLpNorm_sum_ne_top
/-- info: 'SteklovLean.PartGlue.exists_smooth_cutoff_one_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.exists_smooth_cutoff_one_on_compact
/-- info: 'SteklovLean.PartGlue.chartPartition_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PartGlue.chartPartition_decomposition
#check @SteklovLean.PartGlue.sigmaCompact_of_block
#check @SteklovLean.PartGlue.exists_chartPartition
#check @SteklovLean.PartGlue.exists_finset_finsum_eq_on_compact
#check @SteklovLean.PartGlue.w12Norm_finset_sum_le
#check @SteklovLean.PartGlue.exists_smooth_cutoff_one_on_compact
#check @SteklovLean.PartGlue.chartPartition_decomposition
end AxiomCheck