module

public import SteklovLean.RiemannianDirectionDeck
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-! # Genuine circle parametrizations of the original compact boundary -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianBoundaryCircle
open RiemannianBoundaryArclength RiemannianBoundaryUnitCover RiemannianDirectionCoverAtlas RiemannianDirectionField RiemannianDirectionFlow RiemannianDirectionDeck
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "Cover" => FiberBundleCore.TotalSpace (core e g)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The original boundary component is a genuine circle quotient of its
constructed trajectory. The homeomorphism agrees with the ORIGINAL projection
at EVERY real time, not only on a chosen fundamental interval. -/
theorem exists_circle_homeomorph (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ ∃ H : AddCircle T ≃ₜ connectedComponent p.proj,
      ∀ t : ℝ, (H (t : AddCircle T)).val=(trajectory e g hb p t).proj := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  obtain ⟨T,hT,hper,hinj,hrange⟩ := exists_periodic_boundary_parametrization e g hb p
  let : Fact (0 < T) := ⟨hT⟩
  let f : ℝ → connectedComponent p.proj := fun t ↦
    componentProjection e g hb p ⟨trajectory e g hb p t,⟨t,rfl⟩⟩
  have hfval (t : ℝ) : (f t).val=(trajectory e g hb p t).proj := rfl
  have hf : Continuous f :=
    ((isCoveringMap_projection e g).continuous.comp
      (integralCurve_trajectory e g hb p).continuous).subtype_mk _
  have hpf : Periodic f T := fun t ↦ Subtype.ext (hper t)
  have hcont : Continuous hpf.lift := hf.quotient_liftOn' _
  have hbi : Bijective hpf.lift := by
    constructor
    · intro x y he
      let a := AddCircle.equivIco T 0 x
      let b := AddCircle.equivIco T 0 y
      have hx : (a.val : AddCircle T)=x := AddCircle.coe_equivIco
      have hy : (b.val : AddCircle T)=y := AddCircle.coe_equivIco
      have hfab : f a.val=f b.val := by
        simpa only [←hx,←hy,Periodic.lift_coe] using he
      have hab : a.val=b.val := hinj (by simpa only [zero_add] using a.property)
        (by simpa only [zero_add] using b.property) (congrArg Subtype.val hfab)
      exact hx.symm.trans ((congrArg (fun t : ℝ ↦ (t : AddCircle T)) hab).trans hy)
    · intro x
      have hx : x.val ∈ range (fun t ↦ (trajectory e g hb p t).proj) := by
        simpa only [hrange] using x.property
      obtain ⟨t,ht⟩ := hx
      exact ⟨(t : AddCircle T),Subtype.ext ht⟩
  let H := IsHomeomorph.homeomorph hpf.lift
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hcont,hbi⟩)
  exact ⟨T,hT,H,fun t ↦ hfval t⟩

/-- The constructed circle's REAL physical parametrization is smooth and has
unit speed for the SAME arbitrary original intrinsic metric. -/
theorem exists_circle_physical_unit_speed
    (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ ∃ H : AddCircle T ≃ₜ connectedComponent p.proj,
      (∀ t : ℝ, (H (t : AddCircle T)).val=(trajectory e g hb p t).proj) ∧
      ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t : ℝ ↦ (H (t : AddCircle T)).val.val) ∧
      ∀ t : ℝ, g.inner (H (t : AddCircle T)).val.val
        (mfderiv 𝓘(ℝ,ℝ) I (fun s : ℝ ↦ (H (s : AddCircle T)).val.val) t 1)
        (mfderiv 𝓘(ℝ,ℝ) I (fun s : ℝ ↦ (H (s : AddCircle T)).val.val) t 1)=1 := by
  obtain ⟨T,hT,H,hH⟩ := exists_circle_homeomorph e g hb p
  have he : (fun t : ℝ ↦ (H (t : AddCircle T)).val.val)=
      projectedCurve e g (trajectory e g hb p) :=
    funext (fun t ↦ congrArg Subtype.val (hH t))
  refine ⟨T,hT,H,hH,?_,?_⟩
  · rw [he]
    exact contMDiff_projectedCurve e g (integralCurve_trajectory e g hb p)
  · intro t
    change g.inner ((fun s : ℝ ↦ (H (s : AddCircle T)).val.val) t) _ _=1
    rw [he]
    exact unit_speed_projectedCurve e g t (integralCurve_trajectory e g hb p)

include g in
/-- Every actual physical boundary component is a circle; no orientation,
period or circle identification is supplied as an assumption. -/
theorem exists_boundary_circle (hb : IsCompact ((I).boundary X)) (x : (I).boundary X) :
    ∃ T : ℝ, 0 < T ∧ Nonempty (AddCircle T ≃ₜ connectedComponent x) := by
  let p : Cover := ⟨x,⟨1,Or.inl rfl⟩⟩
  obtain ⟨T,hT,H,_⟩ := exists_circle_homeomorph e g hb p
  exact ⟨T,hT,⟨H⟩⟩

end SteklovLean.RiemannianBoundaryCircle

/-- info: 'SteklovLean.RiemannianBoundaryCircle.exists_circle_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryCircle.exists_circle_homeomorph

/-- info: 'SteklovLean.RiemannianBoundaryCircle.exists_circle_physical_unit_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryCircle.exists_circle_physical_unit_speed

/-- info: 'SteklovLean.RiemannianBoundaryCircle.exists_boundary_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryCircle.exists_boundary_circle
