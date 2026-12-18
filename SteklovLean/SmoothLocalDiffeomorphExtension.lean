module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.Support

@[expose] public section

/-! # Compactly supported zero extensions along smooth local diffeomorphisms -/
noncomputable section
set_option autoImplicit false
open Manifold Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.SmoothLocalDiffeomorphExtension
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [ChartedSpace H N]
  (f : M → N) (u : M → ℝ) (v : N → ℝ)
  (hon : ∀ x, v (f x) = u x) (hoff : ∀ y, y ∉ range f → v y = 0)

include hon hoff

omit [TopologicalSpace M] [TopologicalSpace N] [T2Space N] in
/-- Exact support, with no topological closure yet. -/
theorem support_eq : support v = f '' support u := by
  ext y
  constructor
  · intro hy
    by_cases h : y ∈ range f
    · obtain ⟨x, rfl⟩ := h
      exact ⟨x, by simpa only [mem_support, hon] using hy, rfl⟩
    · exact False.elim (hy (hoff y h))
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_support, hon] using hx

/-- Compact source support prevents new support at points outside the image. -/
theorem tsupport_eq (hf : Continuous f) (hu : HasCompactSupport u) :
    tsupport v = f '' tsupport u := by
  apply Subset.antisymm
  · apply closure_minimal _ (hu.image hf).isClosed
    rw [support_eq f u v hon hoff]
    exact image_mono subset_closure
  · have h := image_closure_subset_closure_image hf (s := support u)
    rw [← support_eq f u v hon hoff] at h
    exact h

/-- Smoothness on the open image plus compact support proves global smoothness
of the literal zero extension, including points omitted by the embedding. -/
theorem contMDiff (hf : IsLocalDiffeomorph I I ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
  have hclosed : IsClosed (f '' tsupport u) := (hc.image hf.contMDiff.continuous).isClosed
  intro y
  by_cases hy : y ∈ f '' tsupport u
  · obtain ⟨x, hx, rfl⟩ := hy
    have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (u ∘ (hf x).localInverse) (f x) :=
      (hu.contMDiffAt).comp _ (hf x).localInverse_contMDiffAt
    apply hs.congr_of_eventuallyEq
    filter_upwards [(hf x).localInverse_eventuallyEq_right] with z hz
    change v z = u ((hf x).localInverse z)
    exact (congrArg v hz).symm.trans (hon _)
  · apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with z hz
    apply image_eq_zero_of_notMem_tsupport
    rwa [tsupport_eq f u v hon hoff hf.contMDiff.continuous hc]

end SteklovLean.SmoothLocalDiffeomorphExtension

/-- info: 'SteklovLean.SmoothLocalDiffeomorphExtension.contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothLocalDiffeomorphExtension.contMDiff
