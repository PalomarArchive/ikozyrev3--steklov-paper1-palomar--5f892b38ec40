module

public import SteklovLean.SelectedBoundaryCircleCoverage
public import SteklovLean.ChartLinearCoordinates
public import SteklovLean.PhysicalCapInteriorCompatibility

@[expose] public section

/-! Joint coverage by the actual old, cap and selected seam chart families. -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.FiniteCapChartCoverage
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapInteriorEmbedding
open PhysicalCapInteriorCompatibility FiniteCapOpenDisks SelectedBoundaryCircleRims
open ChartLinearCoordinates
abbrev Plane := ℝ × ℝ
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))

/-- The actual Cartesian cap chart is now expressed in the common real-pair
model, with exactly the same source and literal normalized readings. -/
theorem exists_cap_chart (hi : Topology.IsClosedEmbedding i) (l : Fin L) (hR : 0 < R l) :
    ∃ k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane,
      k.source = range (diskMap R rim i l) ∧
      ∀ p : Metric.ball (0 : WithLp 2 Plane) (R l), k (diskMap R rim i l p) = capCoordinates p.val := by
  obtain ⟨a,hs,_,hr⟩ := exists_cartesian_chart R rim i hi l hR
  refine ⟨changeCoordinates a capCoordinates,?_,?_⟩
  · simpa only [changeCoordinates_source] using hs
  · intro p
    change capCoordinates (a (diskMap R rim i l p)) = capCoordinates p.val
    rw [hr]

/-- Actual family coverage, derived from the pushout cover, open-disk norm
criterion and the SAME selected component circles. -/
theorem cover
    (T : ConnectedComponents B → ℝ) (hT : ∀ d, 0 < T d)
    (H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d))
    (old : {x : M // x ∉ range i} → OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane)
    (hold : ∀ x, oldInclusion i (boundaryToCaps R rim) x.val ∈ (old x).source)
    (cap : Fin L → OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane)
    (hcap : ∀ l, (cap l).source = range (diskMap R rim i l))
    (seam : ConnectedComponents B → ℝ → OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane)
    (hseam : ∀ d θ, oldInclusion i (boundaryToCaps R rim)
      (i (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val) ∈ (seam d θ).source)
    (z : attached i (boundaryToCaps R rim)) :
    (∃ x, z ∈ (old x).source) ∨ (∃ l, z ∈ (cap l).source) ∨
      ∃ d θ, z ∈ (seam d θ).source := by
  rcases interiors_seam_cover i (boundaryToCaps R rim) z with
    ⟨m,hm,he⟩ | ⟨c,hc,he⟩ | ⟨b,he⟩
  · exact Or.inl ⟨⟨m,hm⟩,he ▸ hold ⟨m,hm⟩⟩
  · right; left
    refine ⟨c.1, ?_⟩
    rw [hcap]
    have hn := (not_mem_boundary_range_iff R rim c).mp hc
    let p : Metric.ball (0 : WithLp 2 Plane) (R c.1) :=
      ⟨c.2.val, by simpa only [Metric.mem_ball,dist_zero_right] using hn⟩
    exact ⟨p,he⟩
  · right; right
    obtain ⟨d,θ,hb⟩ := SelectedBoundaryCircleCoverage.exists_normalized_parameter T hT H b
    refine ⟨d,θ,?_⟩
    have hh := hseam d θ
    rw [hb,he] at hh
    exact hh
end SteklovLean.FiniteCapChartCoverage

/-- info: 'SteklovLean.FiniteCapChartCoverage.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCapChartCoverage.cover

/-- info: 'SteklovLean.FiniteCapChartCoverage.exists_cap_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCapChartCoverage.exists_cap_chart
