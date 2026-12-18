module

public import SteklovLean.RegularEndSectionCurve

@[expose] public section

/-! # The complete radius section in the original surface
The genuine section curve descends to an embedded compact angular circle,
and its image is exactly the original end's full radius level.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.RegularEndSectionCircle
open ImmersionCoordinates RegularEndCompactCore RegularEndClosedTail
open RegularEndGraph RegularEndSmoothParametrization RegularEndSectionCurve

private theorem exists_polarBase (x : WithLp 2 (ℝ × ℝ)) :
    ∃ θ : ℝ, polarBase ‖x‖ θ = x := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let z := Complex.equivRealProdCLM.symm (e x)
  have hz : ‖z‖ = ‖x‖ := by
    have h := HuberOssermanGraphCarrier.norm_complexPoleToWithLp z
    simpa only [z, e, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h.symm
  refine ⟨z.arg, ?_⟩
  apply e.injective
  change (‖x‖ * Real.cos z.arg, ‖x‖ * Real.sin z.arg) = e x
  rw [← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact Complex.equivRealProdCLM.apply_symm_apply (e x)

private theorem angle_eq_of_polarBase_eq {r θ φ : ℝ} (hr : 0 < r)
    (h : polarBase r θ = polarBase r φ) :
    (θ : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) := by
  apply polarGraphCircle_injective (fun _ ↦ 0) hr
  rw [polarGraphCircle_coe, polarGraphCircle_coe]
  change graphMap (fun _ ↦ 0) (polarBase r θ) = graphMap (fun _ ↦ 0) (polarBase r φ)
  rw [h]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The full radius level in the original independently framed end. -/
def radiusSection (D : ExteriorRegularGraphEnd F) (r : ℝ) : Set M :=
  D.endSet ∩ {p | frameRadius D p = r}

/-- The actual surface-valued curve descended through its proved angular period. -/
def sectionCircle (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    AddCircle (2 * Real.pi) → M :=
  (show Function.Periodic (circlePoint D hRr hr) (2 * Real.pi) from
    circlePoint_add_two_pi D hRr hr).lift

theorem sectionCircle_coe (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    sectionCircle D hRr hr (θ : AddCircle (2 * Real.pi)) = circlePoint D hRr hr θ :=
  (show Function.Periodic (circlePoint D hRr hr) (2 * Real.pi) from
    circlePoint_add_two_pi D hRr hr).lift_coe θ

theorem continuous_sectionCircle (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Continuous (sectionCircle D hRr hr) := by
  apply continuous_coinduced_dom.mpr
  change Continuous (sectionCircle D hRr hr ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  have heq : sectionCircle D hRr hr ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = circlePoint D hRr hr :=
    funext (sectionCircle_coe D hRr hr)
  rw [heq]
  exact (contMDiff_circlePoint D hRr hr).continuous

theorem sectionCircle_mem_radiusSection (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : AddCircle (2 * Real.pi)) :
    sectionCircle D hRr hr θ ∈ radiusSection D r := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [sectionCircle_coe]
  exact ⟨circlePoint_mem_endSet D hRr hr θ, frameRadius_circlePoint D hRr hr θ⟩

/-- The quotient has exactly the required angular identifications on the original surface. -/
theorem sectionCircle_injective (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Function.Injective (sectionCircle D hRr hr) := by
  intro θ φ h
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [sectionCircle_coe, sectionCircle_coe] at h
  have hchart : D.chart (circleBase hRr hr θ) = D.chart (circleBase hRr hr φ) :=
    Subtype.ext h
  have hbase := congrArg Subtype.val (D.chart.injective hchart)
  exact angle_eq_of_polarBase_eq (zero_lt_one.trans hr) hbase

/-- Every point of the original full radius level occurs on the section circle. -/
theorem range_sectionCircle (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Set.range (sectionCircle D hRr hr) = radiusSection D r := by
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    exact sectionCircle_mem_radiusSection D hRr hr θ
  · intro hp
    let x := D.chart.symm ⟨p, hp.1⟩
    have hx : (D.chart x : M) = p := by simp [x]
    have hn : ‖(x : WithLp 2 (ℝ × ℝ))‖ = r := by
      rw [← frameRadius_chart D x, hx]
      exact hp.2
    obtain ⟨θ, hθ⟩ := exists_polarBase (x : WithLp 2 (ℝ × ℝ))
    rw [hn] at hθ
    refine ⟨(θ : AddCircle (2 * Real.pi)), ?_⟩
    rw [sectionCircle_coe]
    have hc : circleBase hRr hr θ = x := Subtype.ext hθ
    rw [circlePoint, hc, hx]

/-- The whole original radius section, not just a selected arc, is compact. -/
theorem isCompact_radiusSection (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : IsCompact (radiusSection D r) := by
  rw [← range_sectionCircle D hRr hr]
  exact isCompact_range (continuous_sectionCircle D hRr hr)

variable [T2Space M]

theorem isClosedEmbedding_sectionCircle (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Topology.IsClosedEmbedding (sectionCircle D hRr hr) :=
  (continuous_sectionCircle D hRr hr).isClosedEmbedding (sectionCircle_injective D hRr hr)

/-- The actual compact radius level is homeomorphic to the angular circle. -/
def sectionHomeomorph (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : AddCircle (2 * Real.pi) ≃ₜ radiusSection D r := by
  let f : AddCircle (2 * Real.pi) → radiusSection D r :=
    fun θ ↦ ⟨sectionCircle D hRr hr θ, sectionCircle_mem_radiusSection D hRr hr θ⟩
  have hf : Function.Bijective f := by
    constructor
    · intro θ φ h
      exact sectionCircle_injective D hRr hr (congrArg Subtype.val h)
    · intro p
      have hp : (p : M) ∈ Set.range (sectionCircle D hRr hr) := by
        rw [range_sectionCircle]
        exact p.2
      obtain ⟨θ, hθ⟩ := hp
      exact ⟨θ, Subtype.ext hθ⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_sectionCircle D hRr hr).subtype_mk _)

theorem sectionHomeomorph_coe (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : AddCircle (2 * Real.pi)) :
    (sectionHomeomorph D hRr hr θ : M) = sectionCircle D hRr hr θ := rfl

end SteklovLean.RegularEndSectionCircle

/-- info: 'SteklovLean.RegularEndSectionCircle.radiusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.radiusSection

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionCircle

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionCircle_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionCircle_coe

/-- info: 'SteklovLean.RegularEndSectionCircle.continuous_sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.continuous_sectionCircle

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionCircle_mem_radiusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionCircle_mem_radiusSection

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionCircle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionCircle_injective

/-- info: 'SteklovLean.RegularEndSectionCircle.range_sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.range_sectionCircle

/-- info: 'SteklovLean.RegularEndSectionCircle.isCompact_radiusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.isCompact_radiusSection

/-- info: 'SteklovLean.RegularEndSectionCircle.isClosedEmbedding_sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.isClosedEmbedding_sectionCircle

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionHomeomorph

/-- info: 'SteklovLean.RegularEndSectionCircle.sectionHomeomorph_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCircle.sectionHomeomorph_coe
