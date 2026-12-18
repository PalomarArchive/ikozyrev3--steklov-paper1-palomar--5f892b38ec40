module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

/-! # Patching actual local C1 representatives of one measured scalar

Full support turns a.e. overlap agreement into pointwise agreement. A
countable subcover then proves a.e. equality of the patched representative.
-/

noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.PhysicalC1Patching

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  (μ : Measure M) [μ.IsOpenPosMeasure]

/-- Local C1 representatives of the same scalar glue on an open domain,
with actual a.e. equality; no compatibility family is assumed. -/
theorem exists_global {U : Set M} {s : M → ℝ}
    (Hlocal : ∀ p ∈ U, ∃ S : Set M, IsOpen S ∧ p ∈ S ∧ S ⊆ U ∧
      ∃ r : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 r S ∧ s =ᵐ[μ.restrict S] r) :
    ∃ r : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 r U ∧ s =ᵐ[μ.restrict U] r := by
  classical
  have H (p : U) := Hlocal p p.2
  choose S hSo hpS hSU r hr hae using H
  have hover (p q : U) : EqOn (r p) (r q) (S p ∩ S q) := by
    have h1 : s =ᵐ[μ.restrict (S p ∩ S q)] r p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae p)
    have h2 : s =ᵐ[μ.restrict (S p ∩ S q)] r q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae q)
    exact μ.eqOn_open_of_ae_eq (h1.symm.trans h2) ((hSo p).inter (hSo q))
      ((hr p).continuousOn.mono inter_subset_left) ((hr q).continuousOn.mono inter_subset_right)
  let R : M → ℝ := fun x ↦ if hx : x ∈ U then r ⟨x, hx⟩ x else 0
  have hagree (p : U) : EqOn R (r p) (S p) := by
    intro x hx
    have hxU : x ∈ U := hSU p hx
    simp only [R, dite_eq_left hxU]
    exact hover ⟨x, hxU⟩ p ⟨hpS ⟨x, hxU⟩, hx⟩
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    let p : U := ⟨x, hx⟩
    have hreg := (hr p x (hpS p)).contMDiffAt ((hSo p).mem_nhds (hpS p))
    have heq : R =ᶠ[𝓝 x] r p := by
      filter_upwards [(hSo p).mem_nhds (hpS p)] with y hy
      exact hagree p hy
    exact (hreg.congr_of_eventuallyEq heq).contMDiffWithinAt
  · have hcover : U ⊆ ⋃ p : U, S p := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpS ⟨x, hx⟩⟩
    obtain ⟨A, hAc, hAU⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover S hSo hcover
    have hR (p : U) : s =ᵐ[μ.restrict (S p)] R := by
      filter_upwards [hae p, ae_restrict_mem (hSo p).measurableSet] with x hx hxS
      exact hx.trans (hagree p hxS).symm
    have hRall : s =ᵐ[μ.restrict (⋃ p ∈ A, S p)] R :=
      (ae_restrict_biUnion_iff S hAc (fun x ↦ s x = R x)).mpr (fun p _ ↦ hR p)
    exact ae_restrict_of_ae_restrict_of_subset hAU hRall

/-- Continuous local representatives of the same measured scalar glue on an
open domain.  Full support upgrades their a.e. overlap agreement to literal
agreement, so the patched function is continuous without any chosen
compatibility data. -/
theorem exists_global_continuous {U : Set M} {s : M → ℝ}
    (Hlocal : ∀ p ∈ U, ∃ S : Set M, IsOpen S ∧ p ∈ S ∧ S ⊆ U ∧
      ∃ r : M → ℝ, ContinuousOn r S ∧ s =ᵐ[μ.restrict S] r) :
    ∃ r : M → ℝ, ContinuousOn r U ∧ s =ᵐ[μ.restrict U] r := by
  classical
  have H (p : U) := Hlocal p p.2
  choose S hSo hpS hSU r hr hae using H
  have hover (p q : U) : EqOn (r p) (r q) (S p ∩ S q) := by
    have h1 : s =ᵐ[μ.restrict (S p ∩ S q)] r p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae p)
    have h2 : s =ᵐ[μ.restrict (S p ∩ S q)] r q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae q)
    exact μ.eqOn_open_of_ae_eq (h1.symm.trans h2) ((hSo p).inter (hSo q))
      ((hr p).mono inter_subset_left) ((hr q).mono inter_subset_right)
  let R : M → ℝ := fun x ↦ if hx : x ∈ U then r ⟨x, hx⟩ x else 0
  have hagree (p : U) : EqOn R (r p) (S p) := by
    intro x hx
    have hxU : x ∈ U := hSU p hx
    simp only [R, dite_eq_left hxU]
    exact hover ⟨x, hxU⟩ p ⟨hpS ⟨x, hxU⟩, hx⟩
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    let p : U := ⟨x, hx⟩
    have hreg : ContinuousAt (r p) x :=
      (hr p x (hpS p)).continuousAt ((hSo p).mem_nhds (hpS p))
    have heq : R =ᶠ[𝓝 x] r p := by
      filter_upwards [(hSo p).mem_nhds (hpS p)] with y hy
      exact hagree p hy
    exact (hreg.congr_of_eventuallyEq heq).continuousWithinAt
  · have hcover : U ⊆ ⋃ p : U, S p := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpS ⟨x, hx⟩⟩
    obtain ⟨A, hAc, hAU⟩ :=
      (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover S hSo hcover
    have hR (p : U) : s =ᵐ[μ.restrict (S p)] R := by
      filter_upwards [hae p, ae_restrict_mem (hSo p).measurableSet] with x hx hxS
      exact hx.trans (hagree p hxS).symm
    have hRall : s =ᵐ[μ.restrict (⋃ p ∈ A, S p)] R :=
      (ae_restrict_biUnion_iff S hAc (fun x ↦ s x = R x)).mpr (fun p _ ↦ hR p)
    exact ae_restrict_of_ae_restrict_of_subset hAU hRall

end SteklovLean.PhysicalC1Patching

/-- info: 'SteklovLean.PhysicalC1Patching.exists_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalC1Patching.exists_global

/-- info: 'SteklovLean.PhysicalC1Patching.exists_global_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalC1Patching.exists_global_continuous
