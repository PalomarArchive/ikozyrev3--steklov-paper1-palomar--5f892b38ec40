module

public import SteklovLean.ConformalFiniteSourceCaps

@[expose] public section

/-! Every point of the actual source-constructed attachment has a real-plane chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SteklovLean.ConformalAttachedLocalCharts
open CompactOneSidedCollar
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
set_option quotPrecheck false in
local notation "B" => (I).boundary X

open SelectedBoundaryCircleRims PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open PhysicalBoundaryCapHausdorff


include g

/-- Source-only local Euclidean coverage of the genuine finite attachment.
This is topological coverage, not yet an installed compatible smooth atlas. -/
theorem exists_local_charts (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    ∃ L : ℕ,
      let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
      ∃ rim : B ≃ₜ RimFamily R,
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
        ∀ z : attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim),
          ∃ chart : OpenPartialHomeomorph
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
            z ∈ chart.source := by
  letI : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r,F,hr,_,_,htrace,_,L,index,T,hT,H,_,_,_,rim,_,hT2,_,hOriginal,_,hCaps,_,hSeams⟩ :=
    ConformalFiniteSourceCaps.exists_finite_source_caps e g hb a c hc
  let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
  refine ⟨L,rim,hT2,?_⟩
  intro z
  rcases PhysicalCapInteriorEmbedding.interiors_seam_cover
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) z with
    ⟨m,hm,he⟩ | ⟨cap,hcap,he⟩ | ⟨b,he⟩
  · have hmI : (I).IsInteriorPoint m := by
      apply ((I).isInteriorPoint_iff_not_isBoundaryPoint m).mpr
      intro hmb
      exact hm ⟨⟨m,hmb⟩,rfl⟩
    obtain ⟨orig,_,_,_,_,chart,_,_,hx,_⟩ := hOriginal m hmI
    exact ⟨chart,he ▸ hx⟩
  · obtain ⟨chart,hs,_⟩ := hCaps cap.1
    refine ⟨chart,?_⟩
    rw [hs]
    have hn := (FiniteCapOpenDisks.not_mem_boundary_range_iff R rim cap).mp hcap
    let p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R cap.1) :=
      ⟨cap.2.val,by simpa only [Metric.mem_ball,dist_zero_right] using hn⟩
    exact ⟨p,he⟩
  · obtain ⟨d,θ,hbθ⟩ := SelectedBoundaryCircleCoverage.exists_normalized_parameter T hT H b
    obtain ⟨Φ,ho,_,_,_,_,_,hCharts⟩ := hSeams d
    obtain ⟨chart,hcenter,_,hread,_⟩ := hCharts θ
    refine ⟨chart.symm,?_⟩
    have hε : 0 < R (index d)/2 := by dsimp [R,FlatCapFullWarping.outerRadius]; linarith
    let q : PhysicalCapSeamMap.Domain r (R (index d)/2) :=
      ⟨(0,θ),⟨⟨by linarith,hε⟩,mem_univ _⟩⟩
    have htr : F ((H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val,
        ⟨0,by change (0 : ℝ) ≤ 0; exact le_rfl⟩) =
        (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val.val := by
      simpa only [zeroTime] using htrace (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val
    have hvalue := (hread q hcenter).trans (ho q le_rfl)
    change chart (0,θ) = oldInclusion _ _ (F (_,⟨0,_⟩)) at hvalue
    rw [htr,hbθ] at hvalue
    have hh := chart.mapsTo hcenter
    rw [hvalue] at hh
    change oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) b.val ∈ chart.target at hh
    change oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) b.val = z at he
    rw [he] at hh
    exact hh
end SteklovLean.ConformalAttachedLocalCharts

/-- info: 'SteklovLean.ConformalAttachedLocalCharts.exists_local_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedLocalCharts.exists_local_charts
