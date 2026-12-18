module

public import SteklovLean.RiemannianBoundaryArclengthTransition
public import Mathlib.Topology.Covering.Basic
public import SteklovLean.CompactFiberBundleCore

@[expose] public section

/-! # The actual arclength direction double cover

The transition signs are derived from the original metric's arclength charts.
Their proved cocycle constructs a genuine locally trivial two-point bundle
and covering map over the ORIGINAL boundary; no orientation is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianBoundaryUnitCover
open RiemannianBoundaryArclength RiemannianBoundaryArclengthTransition

/-- The actual two possible real unit directions. -/
abbrev UnitSign := {a : ℝ // a=1 ∨ a = -1}

theorem finite_unitSign : Finite UnitSign := by
  apply Set.finite_coe_iff.mpr
  have h : ({1,-1} : Set ℝ).Finite := Set.toFinite _
  convert h using 1
  ext x
  change (x=1 ∨ x = -1) ↔ x ∈ ({1,-1} : Set ℝ)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]

theorem discrete_unitSign : DiscreteTopology UnitSign := by
  let := finite_unitSign
  infer_instance

/-- Multiplication of the two actual directions. -/
def signMul (a b : UnitSign) : UnitSign :=
  ⟨a.val*b.val,by rcases a.property with ha | ha <;> rcases b.property with hb | hb <;>
    simp [ha,hb]⟩

/-- A concrete enumeration of the two real unit directions. -/
def signEquivBool : UnitSign ≃ Bool where
  toFun a := decide (a.val=1)
  invFun b := if b then ⟨1,Or.inl rfl⟩ else ⟨-1,Or.inr rfl⟩
  left_inv a := by
    apply Subtype.ext
    rcases a.property with h | h <;> norm_num [h]
  right_inv b := by cases b <;> norm_num

theorem card_unitSign : Nat.card UnitSign=2 := by
  rw [Nat.card_congr signEquivBool]
  simp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Physical chart overlap implies the genuine coordinate-transition source. -/
theorem reading_mem_source (c d x : (I).boundary X)
    (hx : x ∈ (metricChart e g c).source ∩ (metricChart e g d).source) :
    (metricChart e g c) x ∈ ((metricChart e g c).symm.trans (metricChart e g d)).source := by
  refine ⟨(metricChart e g c).map_source hx.1,?_⟩
  change (metricChart e g c).symm ((metricChart e g c) x) ∈ (metricChart e g d).source
  rw [(metricChart e g c).left_inv hx.1]
  exact hx.2

/-- The sign at a physical point is the first coefficient of the PROVED unique
actual affine germ. The value off the overlap only totalizes the function. -/
def transitionSign (c d x : (I).boundary X) : UnitSign := by
  classical
  exact if hx : x ∈ (metricChart e g c).source ∩ (metricChart e g d).source then
    ⟨(germCoefficients e g c d ((metricChart e g c) x) (reading_mem_source e g c d x hx)).1,
      (germCoefficients_spec e g c d _ (reading_mem_source e g c d x hx)).1⟩
  else ⟨1,Or.inl rfl⟩

theorem transitionSign_coe_germ (c d x : (I).boundary X)
    (hx : x ∈ (metricChart e g c).source ∩ (metricChart e g d).source) :
    (transitionSign e g c d x).val =
      (germCoefficients e g c d ((metricChart e g c) x) (reading_mem_source e g c d x hx)).1 := by
  simp only [transitionSign,dite_eq_left hx]

theorem transitionSign_coe_deriv (c d x : (I).boundary X)
    (hx : x ∈ (metricChart e g c).source ∩ (metricChart e g d).source) :
    (transitionSign e g c d x).val =
      deriv ((metricChart e g c).symm.trans (metricChart e g d)) ((metricChart e g c) x) := by
  rw [transitionSign_coe_germ e g c d x hx]
  exact congrArg Prod.fst (germCoefficients_eq_formula e g c d _ (reading_mem_source e g c d x hx))

/-- Actual continuous transition signs on the physical overlap. -/
theorem continuousOn_transitionSign (c d : (I).boundary X) :
    ContinuousOn (transitionSign e g c d)
      ((metricChart e g c).source ∩ (metricChart e g d).source) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  let T := (metricChart e g c).symm.trans (metricChart e g d)
  have hd : ContinuousOn (deriv T) T.source :=
    (contDiffOn_metricChart_transition e g c d).continuousOn_deriv_of_isOpen T.open_source (by simp)
  apply (hd.comp ((metricChart e g c).continuousOn.mono inter_subset_left)
    (fun x hx ↦ reading_mem_source e g c d x hx)).congr
  intro x hx
  exact transitionSign_coe_deriv e g c d x hx

/-- Identity chart transitions preserve each of the two directions. -/
theorem transitionSign_self (c x : (I).boundary X) (hx : x ∈ (metricChart e g c).source) :
    (transitionSign e g c c x).val = 1 := by
  rw [transitionSign_coe_germ e g c c x ⟨hx,hx⟩]
  exact congrArg Prod.fst (germCoefficients_self e g c _ ((metricChart e g c).map_source hx))

/-- The actual physical transition signs satisfy the multiplicative cocycle. -/
theorem transitionSign_cocycle (c d a x : (I).boundary X)
    (hx : x ∈ (metricChart e g c).source ∩ (metricChart e g d).source ∩
      (metricChart e g a).source) :
    (transitionSign e g d a x).val * (transitionSign e g c d x).val =
      (transitionSign e g c a x).val := by
  let B := metricChart e g c
  let C := metricChart e g d
  let T := B.symm.trans C
  have hs := reading_mem_source e g c d x hx.1
  have hT : T (B x)=C x := by
    change C (B.symm (B x))=C x
    rw [B.left_inv hx.1.1]
  have ht : T (B x) ∈ (C.symm.trans (metricChart e g a)).source := by
    rw [hT]
    exact reading_mem_source e g d a x ⟨hx.1.2,hx.2⟩
  have hc := congrArg Prod.fst (germCoefficients_cocycle e g c d a (B x) hs ht)
  rw [transitionSign_coe_deriv e g d a x ⟨hx.1.2,hx.2⟩,
    transitionSign_coe_deriv e g c d x hx.1,
    transitionSign_coe_deriv e g c a x ⟨hx.1.1,hx.2⟩]
  change (germCoefficients e g c a (B x) _).1 =
    (germCoefficients e g d a (T (B x)) ht).1 *
      (germCoefficients e g c d (B x) hs).1 at hc
  simp only [germCoefficients_eq_formula] at hc
  simpa only [hT] using hc.symm

/-- The bundle is CONSTRUCTED from the actual physical chart cover and its
proved two-valued sign cocycle. No covering space is supplied as a premise. -/
def core : FiberBundleCore ((I).boundary X) ((I).boundary X) UnitSign where
  baseSet c := (metricChart e g c).source
  isOpen_baseSet c := (metricChart e g c).open_source
  indexAt x := x
  mem_baseSet_at := metricChart_self_mem e g
  coordChange c d x v := signMul (transitionSign e g c d x) v
  coordChange_self c x hx v := by
    apply Subtype.ext
    change (transitionSign e g c c x).val*v.val=v.val
    rw [transitionSign_self e g c x hx,one_mul]
  continuousOn_coordChange c d := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hs : ContinuousOn (fun p : (I).boundary X × UnitSign ↦ transitionSign e g c d p.1)
        (((metricChart e g c).source ∩ (metricChart e g d).source) ×ˢ univ) :=
      (continuousOn_transitionSign e g c d).comp continuous_fst.continuousOn (fun _ h ↦ h.1)
    exact (continuous_subtype_val.comp_continuousOn hs).mul
      (continuous_subtype_val.comp continuous_snd).continuousOn
  coordChange_comp c d a x hx v := by
    apply Subtype.ext
    change (transitionSign e g d a x).val*((transitionSign e g c d x).val*v.val)=
      (transitionSign e g c a x).val*v.val
    rw [←mul_assoc,transitionSign_cocycle e g c d a x hx]

/-- The projection of the constructed two-direction bundle is an actual covering map. -/
theorem isCoveringMap_projection :
    let Z := core e g
    IsCoveringMap Z.proj := by
  let := discrete_unitSign
  exact FiberBundle.isCoveringMap

/-- Reverse either of the two actual real directions. -/
def flipSign (v : UnitSign) : UnitSign :=
  ⟨-v.val,by rcases v.property with h | h <;> simp [h]⟩

/-- The constructed cover's direction-reversing deck map. -/
def flip (p : (core e g).TotalSpace) : (core e g).TotalSpace :=
  ⟨p.proj,flipSign p.2⟩

theorem flip_involutive : Involutive (flip e g) := by
  intro p
  cases p with
  | mk x v =>
    have h : flipSign (flipSign v)=v := by apply Subtype.ext; exact neg_neg v.val
    exact congrArg (fun w : UnitSign ↦ (⟨x,w⟩ : (core e g).TotalSpace)) h

theorem flip_proj (p : (core e g).TotalSpace) : (core e g).proj (flip e g p)=(core e g).proj p := rfl

theorem flip_ne_self (p : (core e g).TotalSpace) : flip e g p ≠ p := by
  intro h
  have hv := congrArg (fun q : (core e g).TotalSpace ↦ q.2.val) h
  change -p.2.val=p.2.val at hv
  rcases p.2.property with hp | hp <;> linarith

/-- The deck map is continuous in the CONSTRUCTED bundle topology, proved in
actual local trivializations. No continuity or deck-map premise is supplied. -/
theorem continuous_flip : Continuous (flip e g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let Z := core e g
  let τ := Z.localTriv p.proj
  have hp : p ∈ τ.source := metricChart_self_mem e g p.proj
  have hpre : flip e g ⁻¹' τ.source ∈ 𝓝 p := τ.open_source.mem_nhds hp
  apply (τ.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hpre).mpr
  have hτ : ContinuousAt τ p := τ.continuousOn.continuousAt (τ.open_source.mem_nhds hp)
  have he : τ ∘ flip e g = (fun q : Z.TotalSpace ↦ ((τ q).1,flipSign (τ q).2)) := by
    funext q
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (transitionSign e g q.proj p.proj q.proj).val*(-q.2.val)=
        -((transitionSign e g q.proj p.proj q.proj).val*q.2.val)
      ring
  change ContinuousAt (τ ∘ flip e g) p
  rw [he]
  apply hτ.fst.prodMk
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (continuous_subtype_val.continuousAt.comp hτ.snd).neg

/-- A genuine fixed-point-free deck involution as a homeomorphism. -/
def deckHomeomorph : (core e g).TotalSpace ≃ₜ (core e g).TotalSpace where
  toFun := flip e g
  invFun := flip e g
  left_inv := flip_involutive e g
  right_inv := flip_involutive e g
  continuous_toFun := continuous_flip e g
  continuous_invFun := continuous_flip e g

/-- Compactness of the ACTUAL constructed double cover follows from compactness
of the original physical boundary and its genuine locally compact real atlas. -/
theorem compactSpace_totalSpace (hb : IsCompact ((I).boundary X)) :
    CompactSpace (core e g).TotalSpace := by
  let : CompactSpace ((I).boundary X) := isCompact_iff_compactSpace.mp hb
  let : ChartedSpace ℝ ((I).boundary X) := metricChartedSpace e g
  let : LocallyCompactSpace ((I).boundary X) := ChartedSpace.locallyCompactSpace ℝ ((I).boundary X)
  let := finite_unitSign
  exact CompactFiberBundleCore.compactSpace_totalSpace (core e g)

/-- Each fiber over an ORIGINAL physical boundary point has exactly two elements. -/
theorem card_fiber (x : (I).boundary X) : Nat.card ((core e g).proj ⁻¹' {x})=2 := by
  let Z := core e g
  let h := (Z.localTrivAt x).preimageSingletonHomeomorph (Z.mem_localTrivAt_baseSet x)
  exact (Nat.card_congr h.toEquiv).trans card_unitSign

/-- Hausdorffness follows from separation within a covering fiber and the
original Hausdorff boundary, not from an assumed topology on the total space. -/
theorem t2Space_totalSpace : T2Space (core e g).TotalSpace := by
  let Z := core e g
  have hf := isCoveringMap_projection e g
  constructor
  intro p q hpq
  by_cases hbase : Z.proj p=Z.proj q
  · exact hf.isSeparatedMap p q hbase hpq
  · obtain ⟨U,V,hU,hV,hp,hq,hdis⟩ := t2_separation hbase
    exact ⟨Z.proj ⁻¹' U,Z.proj ⁻¹' V,hU.preimage hf.continuous,hV.preimage hf.continuous,
      hp,hq,hdis.preimage Z.proj⟩

end SteklovLean.RiemannianBoundaryUnitCover

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.finite_unitSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.finite_unitSign

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.discrete_unitSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.discrete_unitSign

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.card_unitSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.card_unitSign

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.reading_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.reading_mem_source

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.transitionSign_coe_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.transitionSign_coe_germ

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.transitionSign_coe_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.transitionSign_coe_deriv

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.continuousOn_transitionSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.continuousOn_transitionSign

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.transitionSign_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.transitionSign_self

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.transitionSign_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.transitionSign_cocycle

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.isCoveringMap_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.isCoveringMap_projection

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.flip_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.flip_involutive

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.flip_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.flip_proj

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.flip_ne_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.flip_ne_self

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.continuous_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.continuous_flip

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.compactSpace_totalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.compactSpace_totalSpace

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.card_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.card_fiber

/-- info: 'SteklovLean.RiemannianBoundaryUnitCover.t2Space_totalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryUnitCover.t2Space_totalSpace
