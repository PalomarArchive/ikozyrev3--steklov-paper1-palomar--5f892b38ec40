module

public import SteklovLean.RiemannianDirectionFlow

@[expose] public section

/-! # Actual deck reversal and descent to the original boundary -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianDirectionDeck
open RiemannianBoundaryArclength RiemannianBoundaryUnitCover RiemannianDirectionCoverAtlas RiemannianDirectionField RiemannianDirectionFlow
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

/-- Negation commutes with every actual sign trivialization. -/
theorem localTriv_flip (p q : Cover) :
    ((core e g).localTriv p.proj) (flip e g q) =
      ((((core e g).localTriv p.proj) q).1,
        flipSign (((core e g).localTriv p.proj) q).2) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (transitionSign e g q.proj p.proj q.proj).val*(-q.2.val)=
      -((transitionSign e g q.proj p.proj q.proj).val*q.2.val)
    ring

/-- The actual deck map exchanges the two signed chart sources. -/
theorem mem_signedChart_source_flip (p q : Cover) :
    flip e g q ∈ (signedChart e g (flip e g p)).source ↔
      q ∈ (signedChart e g p).source := by
  rw [mem_signedChart_source,mem_signedChart_source]
  change _ ∧ (((core e g).localTriv p.proj) (flip e g q)).2=flipSign p.2 ↔ _
  rw [localTriv_flip]
  have hi : Injective flipSign := by
    intro a b h
    apply Subtype.ext
    exact neg_injective (congrArg Subtype.val h)
  exact and_congr_right (fun _ ↦ hi.eq_iff)

/-- In actual signed coordinates the deck map is real negation. -/
theorem signedChart_flip (p q : Cover) :
    signedChart e g (flip e g p) (flip e g q) = -signedChart e g p q := by
  rw [signedChart_apply,signedChart_apply]
  change (-p.2.val)*(metricChart e g p.proj) q.proj= -(_*_)
  ring

/-- Reflection preserves the actual inverse-coordinate domain. -/
theorem neg_mem_signedChart_target (p : Cover) {s : ℝ}
    (hs : s ∈ (signedChart e g p).target) :
    -s ∈ (signedChart e g (flip e g p)).target := by
  have hq := (signedChart e g p).map_target hs
  have hf := (mem_signedChart_source_flip e g p _).mpr hq
  have ht := (signedChart e g (flip e g p)).map_source hf
  rwa [signedChart_flip,(signedChart e g p).right_inv hs] at ht

/-- Deck reversal of inverse charts, on their genuine target. -/
theorem flip_signedChart_symm (p : Cover) {s : ℝ}
    (hs : s ∈ (signedChart e g p).target) :
    flip e g ((signedChart e g p).symm s) =
      (signedChart e g (flip e g p)).symm (-s) := by
  have hf := (mem_signedChart_source_flip e g p _).mpr ((signedChart e g p).map_target hs)
  have he := (signedChart e g (flip e g p)).left_inv hf
  rw [signedChart_flip,(signedChart e g p).right_inv hs] at he
  exact he.symm

/-- Reversing BOTH the deck direction and time preserves the actual field equation. -/
theorem integralCurve_flip_neg {γ : ℝ → Cover} :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurve γ (directionField e g) →
      IsMIntegralCurve (fun t ↦ flip e g (γ (-t))) (directionField e g) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro hγ t
  let p := γ (-t)
  let ψ := signedChart e g p
  let χ := signedChart e g (flip e g p)
  have hp0 : ψ p=0 := signedChart_self_zero e g p
  have h0 : (0 : ℝ) ∈ ψ.target := by
    rw [←hp0];exact ψ.map_source (signedChart_self_mem e g p)
  have h0f : (0 : ℝ) ∈ χ.target := by
    simpa only [neg_zero] using neg_mem_signedChart_target e g p h0
  have hgerm : (fun u : ℝ ↦ γ (-u)) =ᶠ[𝓝 t]
      (fun u ↦ ψ.symm (-u-(-t))) :=
    (eventuallyEq_inverseChart e g (-t) hγ).comp_tendsto continuous_neg.continuousAt
  have hdom : ∀ᶠ u : ℝ in 𝓝 t, -u-(-t) ∈ ψ.target := by
    have hc : Continuous (fun u : ℝ ↦ -u-(-t)) := continuous_neg.sub continuous_const
    have hin : -t-(-t) ∈ ψ.target := by simpa only [sub_self] using h0
    exact hc.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hin)
  have he : (fun u : ℝ ↦ flip e g (γ (-u))) =ᶠ[𝓝 t]
      (fun u ↦ χ.symm (u-t)) := by
    filter_upwards [hgerm,hdom] with u hu hU
    rw [hu,flip_signedChart_symm e g p hU]
    congr 1
    ring
  have hlocal := (isMIntegralCurveOn_inverseChart e g (flip e g p)).comp_add (-t)
  have hnh : {u : ℝ | u+(-t) ∈ χ.target} ∈ 𝓝 t := by
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    simpa only [Pi.add_apply,id_eq,add_neg_cancel] using χ.open_target.mem_nhds h0f
  exact (hlocal.isMIntegralCurveAt hnh).hasMFDerivAt.congr_of_eventuallyEq he

/-- Actual global deck reversal, derived by uniqueness of the constructed field. -/
theorem trajectory_flip_neg (hb : IsCompact ((I).boundary X)) (p : Cover) (t : ℝ) :
    trajectory e g hb (flip e g p) t=flip e g (trajectory e g hb p (-t)) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let : T2Space Cover := RiemannianBoundaryUnitCover.t2Space_totalSpace e g
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    ((contMDiff_directionField e g).of_le (by simp))
    (integralCurve_trajectory e g hb (flip e g p))
    (integralCurve_flip_neg e g (integralCurve_trajectory e g hb p))
    (by simp only [neg_zero,trajectory_zero])
  exact congrFun he t

/-- The deck mate cannot lie in the same actual orbit: the reversal midpoint
would be a fixed point of the free deck map. -/
theorem flip_not_mem_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    flip e g p ∉ orbit e g hb p := by
  rintro ⟨s,hs⟩
  have ht := trajectory_translate e g hb p s (-s/2)
  rw [hs,trajectory_flip_neg] at ht
  have he : flip e g (trajectory e g hb p (s/2))=trajectory e g hb p (s/2) := by
    have h1 : -(-s/2)=s/2 := by ring
    have h2 : -s/2+s=s/2 := by ring
    simpa only [h1,h2] using ht
  exact flip_ne_self e g _ he

/-- The two actual oriented cover components above a component are disjoint. -/
theorem disjoint_orbit_flip (hb : IsCompact ((I).boundary X)) (p : Cover) :
    Disjoint (orbit e g hb p) (orbit e g hb (flip e g p)) := by
  apply disjoint_left.mpr
  intro q hq hqf
  have he := (orbit_eq_of_mem e g hb hqf).symm.trans (orbit_eq_of_mem e g hb hq)
  exact flip_not_mem_orbit e g hb p (he ▸ self_mem_orbit e g hb (flip e g p))

/-- The deck homeomorphism exchanges the two actual oriented orbits. -/
theorem image_flip_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    flip e g '' orbit e g hb p=orbit e g hb (flip e g p) := by
  ext q
  constructor
  · rintro ⟨r,⟨t,rfl⟩,rfl⟩
    refine ⟨-t,?_⟩
    rw [trajectory_flip_neg,neg_neg]
  · rintro ⟨t,rfl⟩
    refine ⟨trajectory e g hb p (-t),⟨-t,rfl⟩,?_⟩
    exact (trajectory_flip_neg e g hb p t).symm

/-- Two points over the SAME original boundary point are equal or deck mates. -/
theorem eq_or_eq_flip_of_proj_eq {p q : Cover} (h : p.proj=q.proj) :
    p=q ∨ p=flip e g q := by
  cases p with
  | mk x v =>
    cases q with
    | mk y w =>
      change x=y at h
      subst y
      have hv : v=w ∨ v=flipSign w := by
        rcases v.property with h1 | h1 <;> rcases w.property with h2 | h2
        · left;apply Subtype.ext;linarith
        · right;apply Subtype.ext;change v.val= -w.val;linarith
        · right;apply Subtype.ext;change v.val= -w.val;linarith
        · left;apply Subtype.ext;linarith
      rcases hv with hv | hv
      · left;exact congrArg (fun z ↦ (⟨x,z⟩ : Cover)) hv
      · right;exact congrArg (fun z ↦ (⟨x,z⟩ : Cover)) hv

/-- The original projection is injective on every actual oriented orbit. -/
theorem injOn_projection_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    InjOn (core e g).proj (orbit e g hb p) := by
  intro q hq r hr hbase
  rcases eq_or_eq_flip_of_proj_eq e g hbase with he | he
  · exact he
  · exfalso
    apply flip_not_mem_orbit e g hb r
    rw [orbit_eq_of_mem e g hb hr,←he]
    exact hq

/-- The actual image is the ENTIRE connected component of the ORIGINAL boundary. -/
theorem image_projection_orbit (hb : IsCompact ((I).boundary X)) (p : Cover) :
    (core e g).proj '' orbit e g hb p=connectedComponent p.proj := by
  have hc := (isCoveringMap_projection e g).continuous
  have ho := (isCoveringMap_projection e g).isOpenMap
  have hconn : IsConnected ((core e g).proj '' orbit e g hb p) :=
    (isConnected_orbit e g hb p).image _ hc.continuousOn
  have hcompact := (isCompact_orbit e g hb p).image hc
  have hmem : p.proj ∈ (core e g).proj '' orbit e g hb p :=
    ⟨p,self_mem_orbit e g hb p,rfl⟩
  apply Subset.antisymm
  · exact hconn.subset_connectedComponent hmem
  · exact (show IsClopen ((core e g).proj '' orbit e g hb p) from
      ⟨hcompact.isClosed,ho _ (isOpen_orbit e g hb p)⟩).connectedComponent_subset hmem

/-- Exactly TWO disjoint oriented cover components lie above the entire
original physical boundary component. -/
theorem preimage_connectedComponent (hb : IsCompact ((I).boundary X)) (p : Cover) :
    (core e g).proj ⁻¹' connectedComponent p.proj =
      orbit e g hb p ∪ orbit e g hb (flip e g p) := by
  ext q
  constructor
  · intro hq
    change q.proj ∈ connectedComponent p.proj at hq
    have hx : q.proj ∈ (core e g).proj '' orbit e g hb p := by
      simpa only [image_projection_orbit] using hq
    obtain ⟨r,hr,he⟩ := hx
    rcases eq_or_eq_flip_of_proj_eq e g he.symm with h | h
    · apply Or.inl
      rw [h]
      exact hr
    · apply Or.inr
      rw [←image_flip_orbit e g hb p]
      exact ⟨r,hr,h.symm⟩
  · intro hq
    change q.proj ∈ connectedComponent p.proj
    rcases hq with hq | hq
    · have hx : q.proj ∈ (core e g).proj '' orbit e g hb p := ⟨q,hq,rfl⟩
      simpa only [image_projection_orbit] using hx
    · rw [←image_flip_orbit e g hb p] at hq
      obtain ⟨r,hr,rfl⟩ := hq
      change r.proj ∈ connectedComponent p.proj
      have hx : r.proj ∈ (core e g).proj '' orbit e g hb p := ⟨r,hr,rfl⟩
      simpa only [image_projection_orbit] using hx

/-- A genuine periodic parametrization of the ORIGINAL boundary component,
with no repeated physical boundary points in one half-open period. -/
theorem exists_periodic_boundary_parametrization
    (hb : IsCompact ((I).boundary X)) (p : Cover) :
    ∃ T : ℝ, 0 < T ∧ Periodic (fun t ↦ (trajectory e g hb p t).proj) T ∧
      InjOn (fun t ↦ (trajectory e g hb p t).proj) (Ico (0 : ℝ) T) ∧
      range (fun t ↦ (trajectory e g hb p t).proj)=connectedComponent p.proj := by
  obtain ⟨T,hT,hper,hinj,hrange⟩ := exists_periodic_component_parametrization e g hb p
  refine ⟨T,hT,fun t ↦ congrArg (core e g).proj (hper t),?_,?_⟩
  · intro s hs t ht he
    apply hinj hs ht
    exact injOn_projection_orbit e g hb p ⟨s,rfl⟩ ⟨t,rfl⟩ he
  · rw [←image_projection_orbit e g hb p]
    exact range_comp (core e g).proj (trajectory e g hb p)

/-- Restriction of the actual projection to one actual orbit and its original
physical boundary component. -/
def componentProjection (hb : IsCompact ((I).boundary X)) (p : Cover) :
    orbit e g hb p → connectedComponent p.proj := fun q ↦
  ⟨q.val.proj,by
    rw [←image_projection_orbit e g hb p]
    exact ⟨q.val,q.property,rfl⟩⟩

theorem continuous_componentProjection (hb : IsCompact ((I).boundary X)) (p : Cover) :
    Continuous (componentProjection e g hb p) :=
  ((isCoveringMap_projection e g).continuous.comp continuous_subtype_val).subtype_mk _

theorem bijective_componentProjection (hb : IsCompact ((I).boundary X)) (p : Cover) :
    Bijective (componentProjection e g hb p) := by
  constructor
  · intro q r he
    apply Subtype.ext
    exact injOn_projection_orbit e g hb p q.property r.property (congrArg Subtype.val he)
  · intro x
    have hx : x.val ∈ (core e g).proj '' orbit e g hb p := by
      simpa only [image_projection_orbit] using x.property
    obtain ⟨q,hq,he⟩ := hx
    exact ⟨⟨q,hq⟩,Subtype.ext he⟩

/-- The ORIGINAL boundary component is homeomorphic via the actual projection
to either one of its oriented cover components; orientation is not an input. -/
def componentHomeomorph (hb : IsCompact ((I).boundary X)) (p : Cover) :
    orbit e g hb p ≃ₜ connectedComponent p.proj := by
  let : CompactSpace (orbit e g hb p) :=
    isCompact_iff_compactSpace.mp (isCompact_orbit e g hb p)
  exact IsHomeomorph.homeomorph (componentProjection e g hb p)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_componentProjection e g hb p,bijective_componentProjection e g hb p⟩)

/-- The constructed homeomorphism is literally the ORIGINAL projection. -/
theorem componentHomeomorph_apply (hb : IsCompact ((I).boundary X)) (p : Cover)
    (q : orbit e g hb p) :
    (componentHomeomorph e g hb p q).val=q.val.proj := rfl

end SteklovLean.RiemannianDirectionDeck

/-- info: 'SteklovLean.RiemannianDirectionDeck.localTriv_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.localTriv_flip

/-- info: 'SteklovLean.RiemannianDirectionDeck.mem_signedChart_source_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.mem_signedChart_source_flip

/-- info: 'SteklovLean.RiemannianDirectionDeck.signedChart_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.signedChart_flip

/-- info: 'SteklovLean.RiemannianDirectionDeck.neg_mem_signedChart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.neg_mem_signedChart_target

/-- info: 'SteklovLean.RiemannianDirectionDeck.flip_signedChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.flip_signedChart_symm

/-- info: 'SteklovLean.RiemannianDirectionDeck.integralCurve_flip_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.integralCurve_flip_neg

/-- info: 'SteklovLean.RiemannianDirectionDeck.trajectory_flip_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.trajectory_flip_neg

/-- info: 'SteklovLean.RiemannianDirectionDeck.flip_not_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.flip_not_mem_orbit

/-- info: 'SteklovLean.RiemannianDirectionDeck.disjoint_orbit_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.disjoint_orbit_flip

/-- info: 'SteklovLean.RiemannianDirectionDeck.image_flip_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.image_flip_orbit

/-- info: 'SteklovLean.RiemannianDirectionDeck.eq_or_eq_flip_of_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.eq_or_eq_flip_of_proj_eq

/-- info: 'SteklovLean.RiemannianDirectionDeck.injOn_projection_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.injOn_projection_orbit

/-- info: 'SteklovLean.RiemannianDirectionDeck.image_projection_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.image_projection_orbit

/-- info: 'SteklovLean.RiemannianDirectionDeck.preimage_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.preimage_connectedComponent

/-- info: 'SteklovLean.RiemannianDirectionDeck.exists_periodic_boundary_parametrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.exists_periodic_boundary_parametrization

/-- info: 'SteklovLean.RiemannianDirectionDeck.continuous_componentProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.continuous_componentProjection

/-- info: 'SteklovLean.RiemannianDirectionDeck.bijective_componentProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.bijective_componentProjection

/-- info: 'SteklovLean.RiemannianDirectionDeck.componentHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionDeck.componentHomeomorph_apply
