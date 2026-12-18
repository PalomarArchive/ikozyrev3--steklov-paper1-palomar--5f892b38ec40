module

public import SteklovLean.ConformalPhysicalBoundaryRectangle
public import SteklovLean.NormalFlowSideEquivalence

@[expose] public section

/-! Relative coordinate neighborhoods give actual neighborhoods in the original manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology
namespace SteklovLean.ConformalPhysicalNeighborhood
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

def reflectedCoordinates (y : E) : Plane := (-(e.symm (y-z)) 0, (e.symm (y-z)) 1)

theorem reflectedCoordinates_continuous : Continuous (reflectedCoordinates e z) := by
  unfold reflectedCoordinates
  fun_prop

theorem reflectedPoint_coordinates (y : E) :
    reflectedPoint b z (reflectedCoordinates e z y) = y := by
  apply e.symm.injective
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [reflectedPoint, reflectedCoordinates, map_add, map_sub, map_smul,
      halfSpaceBasis_image, PiLp.single_apply]

theorem reflectedCoordinates_mem_left (hz : z ∈ frontier (range I))
    {y : E} (hy : y ∈ range I) : reflectedCoordinates e z y ∈ left := by
  have h0 := coordinate_zero_of_model_boundary e z hz
  rw [ModelWithCorners.transContinuousLinearEquiv_range, e.image_eq_preimage_symm,
    mem_preimage, range_modelWithCornersEuclideanHalfSpace] at hy
  constructor
  · change -(e.symm (y-z)) 0 ≤ 0
    simpa [map_sub, h0] using neg_nonpos.mpr (show 0 ≤ (e.symm y) 0 from hy)
  · trivial

theorem reflected_image_mem_nhdsWithin (hz : z ∈ frontier (range I))
    {S : Set Plane} (hS : S ∈ 𝓝[left] ((0,0) : Plane)) :
    reflectedPoint b z '' S ∈ 𝓝[range I] z := by
  have ht : Tendsto (reflectedCoordinates e z) (𝓝[range I] z) (𝓝[left] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [reflectedCoordinates] using
        ((reflectedCoordinates_continuous e z).tendsto z).mono_left
          (nhdsWithin_le_nhds (s := range I))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact reflectedCoordinates_mem_left e z hz hy
  have hpre : (reflectedCoordinates e z) ⁻¹' S ∈ 𝓝[range I] z := ht hS
  apply mem_of_superset hpre
  intro y hy
  exact ⟨reflectedCoordinates e z y, hy, reflectedPoint_coordinates e z y⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The actual inverse source chart takes every relative reflected neighborhood
onto a set containing a neighborhood in the original manifold. -/
theorem source_image_mem_nhds (c : M)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    {S : Set Plane} (hS : S ∈ 𝓝[left] ((0,0) : Plane)) :
    (fun p => (extChartAt I c).symm (reflectedPoint b z p)) '' S ∈
      𝓝 ((extChartAt I c).symm z) := by
  have h := Filter.image_mem_map (m := (extChartAt I c).symm)
    (reflected_image_mem_nhdsWithin e z hboundary hS)
  have hn := map_extChartAt_symm_nhdsWithin_range' ((extChartAt I c).map_target hz)
  rw [(extChartAt I c).right_inv hz] at hn
  rw [hn] at h
  simpa only [Set.image_image, Function.comp_def] using h

/-- Relative coverage of the normal chart is genuine neighborhood coverage in M. -/
theorem normal_source_image_mem_nhds (c : M)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (φ : OpenPartialHomeomorph Plane Plane)
    (hside : ∀ p ∈ φ.source, p.1 ≤ 0 ↔ (φ p).1 ≤ 0)
    (h0 : (0,0) ∈ φ.source) (hzero : φ (0,0) = (0,0)) :
    (fun p => (extChartAt I c).symm (reflectedPoint b z (φ p))) ''
      (φ.source ∩ left) ∈ 𝓝 ((extChartAt I c).symm z) := by
  have h := source_image_mem_nhds e z c hz hboundary
    (NormalFlowSideEquivalence.image_old_side_mem_nhdsWithin φ hside h0 hzero)
  simpa only [Set.image_image, Function.comp_def] using h

/-- Coverage is retained on an arbitrarily small open half-rectangle on which
side equivalence holds; this matches the domain of the metric pullback theorem. -/
theorem normal_rectangle_image_mem_nhds (c : M)
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (φ : OpenPartialHomeomorph Plane Plane) {r : ℝ} (hr : 0 < r)
    (hsrc : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ φ.source)
    (hside : ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, p.1 ≤ 0 ↔ (φ p).1 ≤ 0)
    (hzero : φ (0,0) = (0,0)) :
    (fun p => (extChartAt I c).symm (reflectedPoint b z (φ p))) ''
      (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∈ 𝓝 ((extChartAt I c).symm z) := by
  let ψ := φ.restrOpen (Ioo (-r) r ×ˢ Ioo (-r) r) (isOpen_Ioo.prod isOpen_Ioo)
  have h0 : ((0,0) : Plane) ∈ Ioo (-r) r ×ˢ Ioo (-r) r :=
    ⟨⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩
  have hdomain : ψ.source ∩ left = Ioc (-r) 0 ×ˢ Ioo (-r) r := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1.2.1.1, hp.2.1⟩, hp.1.2.2⟩
    · intro hp
      have hh : p ∈ Ioo (-r) r ×ˢ Ioo (-r) r :=
        ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hr⟩, hp.2⟩
      exact ⟨⟨hsrc hh, hh⟩, hp.1.2, trivial⟩
  have h := normal_source_image_mem_nhds e z c hz hboundary ψ
    (fun p hp => hside p hp.2) ⟨hsrc h0, h0⟩ hzero
  rw [hdomain] at h
  exact h

end SteklovLean.ConformalPhysicalNeighborhood

/-- info: 'SteklovLean.ConformalPhysicalNeighborhood.reflectedPoint_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNeighborhood.reflectedPoint_coordinates

/-- info: 'SteklovLean.ConformalPhysicalNeighborhood.reflected_image_mem_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNeighborhood.reflected_image_mem_nhdsWithin

/-- info: 'SteklovLean.ConformalPhysicalNeighborhood.source_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNeighborhood.source_image_mem_nhds

/-- info: 'SteklovLean.ConformalPhysicalNeighborhood.normal_source_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNeighborhood.normal_source_image_mem_nhds

/-- info: 'SteklovLean.ConformalPhysicalNeighborhood.normal_rectangle_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalNeighborhood.normal_rectangle_image_mem_nhds
