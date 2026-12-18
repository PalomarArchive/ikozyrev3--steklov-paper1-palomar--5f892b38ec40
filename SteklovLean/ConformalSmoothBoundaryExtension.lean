module

public import SteklovLean.FullChartBoundaryTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Extending genuinely smooth boundary data

Smoothness is tested on the actual one-dimensional physical boundary
parameters. Local extensions are constructed by making those readings
constant in the normal coordinate, then glued by a smooth partition of
unity. No global smooth extension is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Manifold Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.ConformalSmoothBoundaryExtension

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Literal smoothness of the boundary readings in charts centered at each
boundary point. Values of `f` away from the boundary are irrelevant. -/
def IsSmoothBoundaryData (f : X → ℝ) : Prop :=
  ∀ c ∈ (𝓙).boundary X, ContDiffOn ℝ ∞
    (fun t ↦ f (physicalPoint e (extChartAt 𝓙 c c) c t))
    (parameterDomain e (extChartAt 𝓙 c c) c)

/-- Changing values away from the boundary does not change boundary
smoothness. -/
theorem IsSmoothBoundaryData.congr {f g : X → ℝ}
    (hf : IsSmoothBoundaryData e f)
    (hfg : EqOn f g ((𝓙).boundary X)) : IsSmoothBoundaryData e g := by
  intro c hc
  have hz := coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  apply (hf c hc).congr
  intro t ht
  exact (hfg (physicalPoint_isBoundaryPoint e (extChartAt 𝓙 c c) c hz ht)).symm

/-- Restricting an ambient smooth function gives smooth physical boundary
readings. -/
theorem isSmoothBoundaryData_of_contMDiff {f : X → ℝ}
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f) : IsSmoothBoundaryData e f := by
  intro c hc t ht
  have hz := coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  exact (hf.contMDiffAt.comp t
    (contMDiffAt_physicalPoint_smooth e (extChartAt 𝓙 c c) c hz ht)).contDiffAt.contDiffWithinAt

/-- The tangential chart coordinate is smooth throughout the physical
chart source, also in the inward normal direction. -/
theorem contMDiffAt_boundaryCoordinate (z : EuclideanSpace ℝ (Fin 2))
    (c : X) {p : X} (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    ContMDiffAt 𝓙 𝓘(ℝ, ℝ) ∞ (boundaryCoordinate e z c) p := by
  have hchart := contMDiffAt_extChartAt' (I := 𝓙) (n := ∞) hp
  have hframe := (coordinateFrame e).contDiff.contMDiff.contMDiffAt.comp p hchart
  exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).contMDiff.contMDiffAt.comp p hframe).sub
    contMDiffAt_const

/-- Extend one actual smooth boundary reading by ignoring the normal
coordinate on an open neighborhood of its center. -/
theorem exists_local_extension {f : X → ℝ} (hf : IsSmoothBoundaryData e f)
    (c : X) (hc : c ∈ (𝓙).boundary X) :
    ∃ U : Set X, IsOpen U ∧ c ∈ U ∧ ∃ g : X → ℝ,
      ContMDiffOn 𝓙 𝓘(ℝ, ℝ) ∞ g U ∧ EqOn g f (U ∩ (𝓙).boundary X) := by
  let z := extChartAt 𝓙 c c
  have hz : z ∈ frontier (range 𝓙) :=
    coordinates_mem_model_boundary e c (mem_chart_source _ c) hc
  let V := parameterDomain e z c
  have hV : IsOpen V := isOpen_parameterDomain e z c hz
  let U := (chartAt (EuclideanHalfSpace 2) c).source ∩
    (boundaryCoordinate e z c) ⁻¹' V
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact inter_mem ((chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds hp.1)
      ((contMDiffAt_boundaryCoordinate e z c hp.1).continuousAt.preimage_mem_nhds
        (hV.mem_nhds hp.2))
  have hcU : c ∈ U := ⟨mem_chart_source _ c,
    boundaryCoordinate_mem_domain e z c hz (mem_chart_source _ c) hc⟩
  let g : X → ℝ := fun p ↦ f (physicalPoint e z c (boundaryCoordinate e z c p))
  have hg : ContMDiffOn 𝓙 𝓘(ℝ, ℝ) ∞ g U := by
    intro p hp
    have hreading := ((hf c hc) _ hp.2).contDiffAt (hV.mem_nhds hp.2)
    exact (hreading.contMDiffAt.comp p
      (contMDiffAt_boundaryCoordinate e z c hp.1)).contMDiffWithinAt
  refine ⟨U, hU, hcU, g, hg, ?_⟩
  intro p hp
  change f (physicalPoint e z c (boundaryCoordinate e z c p)) = f p
  rw [physicalPoint_boundaryCoordinate e z c hz hp.1.1 hp.2]

/-- Smooth boundary data admit a global smooth extension. The boundary
smoothness input only concerns its one-dimensional coordinate readings. -/
theorem exists_smooth_extension [SigmaCompactSpace X]
    {f : X → ℝ} (hf : IsSmoothBoundaryData e f) :
    ∃ F : X → ℝ, ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ F ∧ EqOn F f ((𝓙).boundary X) := by
  classical
  have hlocal (c : (𝓙).boundary X) := exists_local_extension e hf c.1 c.2
  choose U hU hc g hg heq using hlocal
  have hcover : (𝓙).boundary X ⊆ ⋃ c, U c := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hc ⟨p, hp⟩⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓙
    ((𝓙).isClosed_boundary (n := ∞) (by simp)) U hU hcover
  refine ⟨fun p ↦ ∑ᶠ c, φ c p • g c p, hφ.contMDiff_finsum_smul hU hg, ?_⟩
  intro p hp
  change (∑ᶠ c, φ c p * g c p) = f p
  calc
    (∑ᶠ c, φ c p * g c p) = ∑ᶠ c, φ c p * f p := by
      apply finsum_congr
      intro c
      by_cases hcp : φ c p = 0
      · simp [hcp]
      · rw [heq c ⟨hφ c (subset_tsupport (φ c) hcp), hp⟩]
    _ = (∑ᶠ c, φ c p) * f p := (finsum_mul _ _).symm
    _ = f p := by rw [φ.sum_eq_one hp, one_mul]

/-- Boundary smoothness is equivalent to admitting a global smooth
extension; the forward direction is the constructed partition-of-unity
extension, not the definition of the boundary data. -/
theorem isSmoothBoundaryData_iff_exists_extension [SigmaCompactSpace X]
    (f : X → ℝ) : IsSmoothBoundaryData e f ↔
      ∃ F : X → ℝ, ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ F ∧ EqOn F f ((𝓙).boundary X) := by
  constructor
  · exact exists_smooth_extension e
  · rintro ⟨F, hF, hb⟩
    exact (isSmoothBoundaryData_of_contMDiff e hF).congr e hb

end SteklovLean.ConformalSmoothBoundaryExtension

/-- info: 'SteklovLean.ConformalSmoothBoundaryExtension.exists_smooth_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryExtension.exists_smooth_extension

/-- info: 'SteklovLean.ConformalSmoothBoundaryExtension.isSmoothBoundaryData_iff_exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryExtension.isSmoothBoundaryData_iff_exists_extension
