module

public import SteklovLean.SeamCapMetricOverlap

@[expose] public section

/-! Metric agreement on the actual physical cap/seam overlap. -/
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.PhysicalSeamCapMetricOverlap
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
open FiniteCapOpenDisks CartesianSeamInverse RegularEndGraph
open FlatCapFullWarping ChartLinearCoordinates
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → ∀ ht : q.val.1 ≤ 0,
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
  (k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Cartesian)
  (hks : k.source = range (fun p : Metric.ball (0 : Cartesian) (R l) =>
    capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩))
  (hkr : ∀ p : Metric.ball (0 : Cartesian) (R l),
    k (capInclusion i (boundaryToCaps R rim) ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val)


include hi hR hε heD C ho hc hks hkr in
/-- The physical gluing data imply tensor agreement; no coordinate or metric
agreement is assumed on the overlap. -/
theorem agree
    [ChartedSpace Plane (attached i (boundaryToCaps R rim))]
    [IsManifold 𝓘(ℝ,Plane) ∞ (attached i (boundaryToCaps R rim))]
    (δ c : ℝ) (hδ : 0 < δ) (hcpos : 0 < c) (hRc : R l = outerRadius c)
    (heU : e.source ⊆ FlatCapFullFermiMetric.strip δ c)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ _)
    (hkt : k.target = Metric.ball 0 (outerRadius c))
    (hk : changeCoordinates k capCoordinates ∈ atlas Plane _)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    (hold : ∀ u ∈ Icc (-δ) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    {z : attached i (boundaryToCaps R rim)}
    (hzE : z ∈ e.target) (hzk : z ∈ k.source) :
    TransferredSeamMetric.inner δ c hδ hcpos e φ hφ hold hnew z =
      TransferredCapMetric.inner c hcpos k φ hφ hper hnew z := by
  apply SeamCapMetricOverlap.agree δ c hδ hcpos e heU he k hkt hk
    (φ := φ) (hφ := hφ) (hper := hper) (hold := hold) (hnew := hnew)
    (hzE := hzE) (hzA := hzk)
  intro p hp
  have hr := (PhysicalCapCartesianTransition.overlap_reading R rim i hi l hR hε
    e heD C ho hc k hks hkr hp).2
  rw [hRc] at hr
  exact hr
end SteklovLean.PhysicalSeamCapMetricOverlap

/-- info: 'SteklovLean.PhysicalSeamCapMetricOverlap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalSeamCapMetricOverlap.agree
