module

public import SteklovLean.ConformalAttachedMetric
public import SteklovLean.IntrinsicAtlasCoordinateMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle Module
open scoped ContDiff Topology
namespace SteklovLean.ConformalAttachedIntrinsicCharts

/-- Actual smooth conformal charts for an explicit smooth metric. The fibre
formula uses that very metric, not another installed representative. -/
theorem explicit_metric_charts
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H P] [IsManifold I ∞ P]
    [I.Boundaryless] (b : Basis (Fin 2) ℝ E)
    (G : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : P → Type _)) :
    ∃ (p : P → OpenPartialHomeomorph P ℂ) (κ : P → ℂ → ℝ),
      (∀ c : P, c ∈ (p c).source ∧
        ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (p c) (p c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (p c).symm (p c).target ∧
        ContDiffOn ℝ ∞ (κ c) (p c).target ∧
        ∀ z ∈ (p c).target, 0 < κ c z ∧ ∀ ξ η : ℂ,
          G.inner ((p c).symm z) (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I (p c).symm z η) = κ c z * inner ℝ ξ η) ∧
      (∀ c d : P, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
        V ⊆ ((p c).symm.trans (p d)).source →
        AnalyticOnNhd ℂ ((p d) ∘ (p c).symm) V ∨
          AnalyticOnNhd ℂ (((p d) ∘ (p c).symm) ∘ starRingEnd ℂ)
            ((starRingEnd ℂ) ⁻¹' V)) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : RiemannianBundle (TangentSpace I : P → Type _) := ⟨G.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : P → Type _) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : P → Type _) :=
    ⟨G.inner,G.contMDiff,fun _ _ _ ↦ rfl⟩
  obtain ⟨p,κ,cs,hdata,hchart,ha,hsm,hrest⟩ :=
    IntrinsicAtlasCoordinateMetric.exists_smooth_conformal_metric_atlas (M := P) I b
  refine ⟨p,κ,?_,ha⟩
  intro c
  refine ⟨(hdata c).1,(hdata c).2.1,(hdata c).2.2.1,hsm c,?_⟩
  intro z hz
  refine ⟨((hdata c).2.2.2 z hz).1,?_⟩
  exact ((hdata c).2.2.2 z hz).2

open PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) : X → Type _))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
set_option quotPrecheck false in
local notation "B" => (I).boundary X

/-- Smooth conformal charts on the ACTUAL finite physical-cap attachment,
constructed from the original arbitrary metric, retaining exact original
inclusion pullback. No chart family on the attachment is assumed. -/
theorem exists_capped_charts (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    ∃ L : ℕ,
      let R : Fin L → ℝ := fun _ ↦ FlatCapFullWarping.outerRadius c
      ∃ rim : B ≃ₜ RimFamily R,
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
        ∃ cs : ChartedSpace (ℝ × ℝ)
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := cs
          ∃ mi : IsManifold 𝓘(ℝ,ℝ × ℝ) ∞
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := mi
          SecondCountableTopology
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ × ℝ) ∞ (ℝ × ℝ)
            (TangentSpace 𝓘(ℝ,ℝ × ℝ) :
              attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) → Type),
          ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          (∀ x : X, SmoothRiemannianMetricPullback.metricPullbackInner G
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) x = g.inner x) ∧
          (let P := attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
           ∃ (p : P → OpenPartialHomeomorph P ℂ) (κ : P → ℂ → ℝ),
            (∀ y : P, y ∈ (p y).source ∧
              ContMDiffOn 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) ∞ (p y) (p y).source ∧
              ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) ∞ (p y).symm (p y).target ∧
              ContDiffOn ℝ ∞ (κ y) (p y).target ∧
              ∀ z ∈ (p y).target, 0 < κ y z ∧ ∀ ξ η : ℂ,
                G.inner ((p y).symm z)
                  (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) (p y).symm z ξ)
                  (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ × ℝ) (p y).symm z η) = κ y z * inner ℝ ξ η) ∧
            (∀ y v : P, ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
              V ⊆ ((p y).symm.trans (p v)).source →
              AnalyticOnNhd ℂ ((p v) ∘ (p y).symm) V ∨
                AnalyticOnNhd ℂ (((p v) ∘ (p y).symm) ∘ starRingEnd ℂ)
                  ((starRingEnd ℂ) ⁻¹' V))) := by
  obtain ⟨L,rim,hT,cs,mi,hsc,G,hs,hg,hlocal⟩ :=
    ConformalAttachedMetric.exists_metric e g hb a c hc
  letI := hT
  letI := cs
  letI := mi
  letI := hsc
  exact ⟨L,rim,hT,cs,mi,hsc,G,hs,hg,
    explicit_metric_charts 𝓘(ℝ,ℝ × ℝ) (Basis.finTwoProd ℝ) G⟩

end SteklovLean.ConformalAttachedIntrinsicCharts
/-- info: 'SteklovLean.ConformalAttachedIntrinsicCharts.explicit_metric_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedIntrinsicCharts.explicit_metric_charts
/-- info: 'SteklovLean.ConformalAttachedIntrinsicCharts.exists_capped_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedIntrinsicCharts.exists_capped_charts
