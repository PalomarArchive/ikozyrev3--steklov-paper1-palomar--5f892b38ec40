module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import SteklovLean.WeakRepresentativeGluing
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace SteklovLean.CompactL2Gluing
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M]

/-- Compatible L2 classes on all compacts have a measurable representative agreeing
with every compact class, not only with the chosen countable covering. -/
theorem exists_representative (μ : Measure M)
    (f : ∀ K : {K : Set M // IsCompact K}, Lp ℝ 2 (μ.restrict K.val))
    (hf : ∀ K L, (f K : M → ℝ) =ᵐ[μ.restrict (K.val ∩ L.val)] (f L : M → ℝ)) :
    ∃ g : M → ℝ, Measurable g ∧
      ∀ K : {K : Set M // IsCompact K},
        g =ᵐ[μ.restrict K.val] (f K : M → ℝ) ∧ MemLp g 2 (μ.restrict K.val) := by
  let C (n : ℕ) : {K : Set M // IsCompact K} :=
    ⟨compactCovering M n, isCompact_compactCovering M n⟩
  have hcover : ∀ x : M, ∃ n, x ∈ (C n).val := by
    intro x
    have hx : x ∈ ⋃ n, compactCovering M n := by rw [iUnion_compactCovering]; trivial
    exact mem_iUnion.mp hx
  obtain ⟨g, hg, hglue⟩ := WeakRepresentativeGluing.exists_measurable_ae_glue_of_restrict
    μ (fun n ↦ (C n).val) (fun n ↦ (f (C n) : M → ℝ))
    (fun n ↦ (C n).property.measurableSet) (fun n ↦ (Lp.memLp (f (C n))).aestronglyMeasurable)
    hcover (fun n m ↦ hf (C n) (C m))
  refine ⟨g, hg, fun K ↦ ?_⟩
  have hlocal (n : ℕ) : g =ᵐ[μ.restrict (K.val ∩ (C n).val)] (f K : M → ℝ) := by
    have hn : g =ᵐ[μ.restrict (K.val ∩ (C n).val)] (f (C n) : M → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset
      (s := K.val ∩ (C n).val) (t := (C n).val) inter_subset_right (hglue n)
    exact hn.trans (hf K (C n)).symm
  have hUnion : (⋃ n, K.val ∩ (C n).val) = K.val := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨n, hx, _⟩ ↦ hx, fun hx ↦ (hcover x).imp (fun n hn ↦ ⟨hx, hn⟩)⟩
  have hK : g =ᵐ[μ.restrict K.val] (f K : M → ℝ) := by
    have h := (ae_eq_restrict_iUnion_iff (μ := μ) (fun n ↦ K.val ∩ (C n).val) g (f K : M → ℝ)).2 hlocal
    rwa [hUnion] at h
  exact ⟨hK, (Lp.memLp (f K)).ae_eq hK.symm⟩

end SteklovLean.CompactL2Gluing

/-- info: 'SteklovLean.CompactL2Gluing.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactL2Gluing.exists_representative
