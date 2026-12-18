module

public import SteklovLean.ConformalNormalNeighborhood
public import SteklovLean.ConformalSmoothCurveCollar
public import SteklovLean.PeriodicSmoothCollarUniformity
public import SteklovLean.RiemannianBoundaryCircle

@[expose] public section

/-! Circle coordinates on the source-constructed normal neighborhood.
The circle comes from the original metric's unit-speed boundary flow.
This supplies a periodic topological collar, not yet its two-variable smooth metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.ConformalBoundaryCircleCollar
open CompactOneSidedCollar

/-- Restrict a continuous injective strip to a component described by an actual
circle homeomorphism. No compactness of the entire boundary is needed here. -/
theorem closed_circle_strip {B M : Type*} [TopologicalSpace B]
    [TopologicalSpace M] [T2Space M] {x : B} {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (H : AddCircle T ≃ₜ connectedComponent x) {F : B × OldTime → M}
    (hc : ContinuousOn F (univ ×ˢ strip r)) (hi : InjOn F (univ ×ˢ strip r)) :
    Topology.IsClosedEmbedding (fun p : AddCircle T × Icc (-r/2) 0 =>
      F ((H p.1).val,⟨(p.2 : ℝ),p.2.property.2⟩)) := by
  letI : Fact (0 < T) := ⟨hT⟩
  let L : AddCircle T × Icc (-r/2) 0 → B × OldTime :=
    fun p => ((H p.1).val,⟨(p.2 : ℝ),p.2.property.2⟩)
  have hL : Continuous L :=
    (continuous_subtype_val.comp (H.continuous.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hm (p) : L p ∈ univ ×ˢ strip r := by
    refine ⟨mem_univ _,?_⟩
    change -r < (p.2 : ℝ)
    linarith [p.2.property.1]
  apply (hc.comp_continuous hL hm).isClosedEmbedding
  intro p q hpq
  have he := hi (hm p) (hm q) hpq
  apply Prod.ext
  · exact H.injective (Subtype.ext (congrArg Prod.fst he))
  · exact Subtype.ext (congrArg (fun z : B × OldTime => (z.2 : ℝ)) he)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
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

/-- The SAME source-constructed normal map admits circle coordinates on every
original boundary component, with a smooth unit-speed seam and a closed embedded
smaller cylinder. In these same coordinates the map is smooth in both variables
on a relative old-side neighborhood of every seam point. All periods and parametrizations are constructed, not supplied. -/
theorem exists_circle_collar (hb : IsCompact (B : Set X)) [Nonempty B] :
    ∃ (r : ℝ) (F : B × OldTime → X), 0 < r ∧
      ContinuousOn F (univ ×ˢ strip r) ∧ InjOn F (univ ×ˢ strip r) ∧
      (∀ x : B, F (x,zeroTime) = x.val) ∧
      (∀ x : B, F '' (univ ×ˢ strip r) ∈ 𝓝 x.val) ∧
      ∀ x : B, ∃ T : ℝ, 0 < T ∧ ∃ H : AddCircle T ≃ₜ connectedComponent x,
        Topology.IsClosedEmbedding (fun p : AddCircle T × Icc (-r/2) 0 =>
          F ((H p.1).val,⟨(p.2 : ℝ),p.2.property.2⟩)) ∧
        (∀ t : OldTime, Periodic (fun s : ℝ => F ((H (s : AddCircle T)).val,t)) T) ∧
        ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun s : ℝ => F ((H (s : AddCircle T)).val,zeroTime)) ∧
        (∀ s : ℝ, g.inner (F ((H (s : AddCircle T)).val,zeroTime))
          (mfderiv 𝓘(ℝ,ℝ) I (fun t : ℝ => F ((H (t : AddCircle T)).val,zeroTime)) s 1)
          (mfderiv 𝓘(ℝ,ℝ) I (fun t : ℝ => F ((H (t : AddCircle T)).val,zeroTime)) s 1) = 1) ∧
        (∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
            (fun q : ℝ × ℝ => F ((H (q.2 : AddCircle T)).val,
              ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩))
            (U ∩ (Iic 0 ×ˢ univ))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
            (fun q : ℝ × ℝ => F ((H (q.2 : AddCircle T)).val,
              ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩))
            (Ioc (-ρ) 0 ×ˢ univ) := by
  letI : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  letI : CompactSpace {p : X // ModelWithCorners.IsBoundaryPoint I p} :=
    isCompact_iff_compactSpace.mp hb
  letI : Nonempty {p : X // ModelWithCorners.IsBoundaryPoint I p} :=
    (inferInstance : Nonempty B)
  obtain ⟨P,S,r,F,_,hcover,hr,hg,ht,_,hc,hi,_,hn⟩ :=
    ConformalNormalNeighborhood.exists_normal_neighborhood (M := X) e
  refine ⟨r,F,hr,hc,hi,ht,hn,?_⟩
  intro x
  let p : FiberBundleCore.TotalSpace (RiemannianBoundaryUnitCover.core e g) :=
    ⟨x,⟨1,Or.inl rfl⟩⟩
  obtain ⟨T,hT,H,_,hs,hu⟩ :=
    RiemannianBoundaryCircle.exists_circle_physical_unit_speed e g hb p
  refine ⟨T,hT,H,closed_circle_strip hT hr H hc hi,?_,?_,?_,?_⟩
  · intro t s
    simp only [AddCircle.coe_add_period]
  · simpa only [ht] using hs
  · have he : (fun t : ℝ => F ((H (t : AddCircle T)).val,zeroTime)) =
        (fun t : ℝ => (H (t : AddCircle T)).val.val) := funext (fun t => ht _)
    change ∀ s : ℝ, g.inner ((fun t : ℝ => F ((H (t : AddCircle T)).val,zeroTime)) s)
      _ _ = 1
    rw [he]
    exact hu
  · let C : ℝ × ℝ → X := fun q => F ((H (q.2 : AddCircle T)).val,
      ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
    have hl : ∀ s : ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,s) ∈ U ∧
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ C (U ∩ (Iic 0 ×ˢ univ)) := by
      intro s
      obtain ⟨i,hiS,hsi⟩ := hcover (H (s : AddCircle T)).val
      have hd := ConformalNormalPatchDomain.domain_data e (P i) hsi
      exact ConformalSmoothCurveCollar.exists_smooth_neighborhood e (P i)
        (fun t : ℝ => (H (t : AddCircle T)).val) hs ⟨hd.1,hd.2.2.1⟩
        (hg i hiS _ hsi)
    refine ⟨hl,?_⟩
    have hpC : ∀ t : ℝ, Periodic (fun s => C (t,s)) T := by
      intro t s
      simp only [C,AddCircle.coe_add_period]
    obtain ⟨δ,hδ,hd⟩ := PeriodicSmoothCollarUniformity.exists_uniform_smooth_strip hT hpC hl
    refine ⟨min δ r,lt_min hδ hr,min_le_right _ _,hd.mono ?_⟩
    intro q hq
    refine ⟨⟨?_,hq.1.2⟩,mem_univ _⟩
    have hm := min_le_left δ r
    linarith [hq.1.1]

end SteklovLean.ConformalBoundaryCircleCollar

/-- info: 'SteklovLean.ConformalBoundaryCircleCollar.closed_circle_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryCircleCollar.closed_circle_strip

/-- info: 'SteklovLean.ConformalBoundaryCircleCollar.exists_circle_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryCircleCollar.exists_circle_collar
