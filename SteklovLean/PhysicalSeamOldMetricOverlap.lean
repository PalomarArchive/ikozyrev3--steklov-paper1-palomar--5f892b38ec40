module

public import SteklovLean.SeamOldMetricOverlap

@[expose] public section

/-! Physical old-branch data and the source Gauss identity give metric agreement. -/
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.PhysicalSeamOldMetricOverlap
open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps PhysicalCapSeamMap
variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M] {L : ℕ}
  (R : Fin L → ℝ) (rim : B ≃ₜ RimFamily R) (i : C(B,M))
  (hi : Function.Injective i) (l : Fin L) {r ε : ℝ}
  (hR : 0 < R l) (hε : ε < R l)
  (e : OpenPartialHomeomorph Plane (attached i (boundaryToCaps R rim)))
  (heD : e.source ⊆ Domain r ε) (C : Plane → M)
  (ho : ∀ q : Domain r ε, q.val ∈ e.source → q.val.1 ≤ 0 →
    e q.val = oldInclusion i (boundaryToCaps R rim) (C q.val))
  (hc : ∀ q : Domain r ε, q.val ∈ e.source → 0 ≤ q.val.1 →
    e q.val = capInclusion i (boundaryToCaps R rim) ⟨l,capPoint (R l) r ε hR hε q⟩)
  (h : OpenPartialHomeomorph M Plane) (hinterior : h.source ⊆ (range i)ᶜ)
  (k : OpenPartialHomeomorph (attached i (boundaryToCaps R rim)) Plane)
  (hks : k.source = oldInclusion i (boundaryToCaps R rim) '' h.source)
  (hkr : ∀ x ∈ h.source, k (oldInclusion i (boundaryToCaps R rim) x) = h x)
include hi hR hε heD C ho hc hinterior hks hkr in
/-- No attached overlap metric identity or strict old-side condition is assumed:
the physical gluing forces the old side, and the original Gauss formula
transfers through the exact old coordinate reading. -/
theorem agree {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [IsManifold I ∞ M]
    [ChartedSpace Plane (attached i (boundaryToCaps R rim))]
    [IsManifold 𝓘(ℝ,Plane) ∞ (attached i (boundaryToCaps R rim))]
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (δ c : ℝ) (hδ : 0 < δ) (hcpos : 0 < c)
    (heU : e.source ⊆ FlatCapFullFermiMetric.strip δ c)
    (he : e.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ _)
    (hC : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (e.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hold : ∀ u ∈ Icc (-δ) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    (hGauss : ∀ p ∈ e.source, p.1 ≤ 0 → ∀ v w : Plane,
      g.inner (C p)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ (univ : Set ℝ)) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ (univ : Set ℝ)) p w) =
      v.1*w.1 + φ p ^ 2 * v.2*w.2)
    {z : attached i (boundaryToCaps R rim)}
    (hzE : z ∈ e.target) (hzk : z ∈ k.source) :
    TransferredSeamMetric.inner δ c hδ hcpos e φ hφ hold hnew z =
      TransferredOriginalMetric.localInner I h k g z := by
  exact SeamOldMetricOverlap.agree I g δ c hδ hcpos e heU he h k C hC
    (fun _ hp => PhysicalCapOldOverlap.overlap_reading R rim i hi l hR hε
      e heD C ho hc h hinterior k hks hkr hp)
    φ hφ hold hnew hGauss hzE hzk
end SteklovLean.PhysicalSeamOldMetricOverlap

/-- info: 'SteklovLean.PhysicalSeamOldMetricOverlap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalSeamOldMetricOverlap.agree
