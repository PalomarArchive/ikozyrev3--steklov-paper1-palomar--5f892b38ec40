module

public import SteklovLean.FraserSargentProperEmbedding
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

/-! # Actual boundary charts for the exterior Fraser–Sargent half-cylinder

The full source Ici(T) times the angular quotient is charted directly in the
literal EuclideanHalfSpace(2), retaining its initial boundary circle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Filter
open scoped ContDiff Manifold
namespace SteklovLean.FraserSargentHalfCylinderCharts
open FraserSargentProperEmbedding

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The standard half-space has actual coordinates (t-T, lifted angle). -/
def halfSpaceCoordinates (T : ℝ) : EuclideanHalfSpace 2 ≃ₜ Set.Ici T × ℝ where
  toFun := fun p ↦ (⟨T + p.1 0, le_add_of_nonneg_right p.2⟩, p.1 1)
  invFun := fun q ↦ ⟨WithLp.toLp 2 ![(q.1 : ℝ)-T, q.2], by
    change 0 ≤ (q.1 : ℝ)-T
    exact sub_nonneg.mpr q.1.2⟩
  left_inv := by
    intro p
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i <;> simp
  right_inv := by
    intro q
    apply Prod.ext
    · apply Subtype.ext
      change T + ((q.1 : ℝ)-T) = (q.1 : ℝ)
      ring
    · rfl
  continuous_toFun := by
    have h0 : Continuous (fun p : EuclideanHalfSpace 2 ↦ p.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp continuous_subtype_val
    have h1 : Continuous (fun p : EuclideanHalfSpace 2 ↦ p.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp continuous_subtype_val
    exact ((continuous_const.add h0).subtype_mk _).prodMk h1
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun q : Set.Ici T × ℝ ↦ ![(q.1 : ℝ)-T, q.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact (continuous_subtype_val.comp continuous_fst).sub continuous_const
      · exact continuous_snd
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hc

/-- The angular cut is excluded, so the entire open lift interval gives an
actual homeomorphism, rather than a globally discontinuous chosen angle. -/
def angleChart (a : ℝ) : OpenPartialHomeomorph (AddCircle (2*Real.pi)) ℝ :=
  (AddCircle.openPartialHomeomorphCoe (2*Real.pi) a).symm

/-- A genuine half-space chart of the actual closed half-cylinder. -/
def boundaryChart (T a : ℝ) : OpenPartialHomeomorph (HalfCylinder T) (EuclideanHalfSpace 2) :=
  ((OpenPartialHomeomorph.refl (Set.Ici T)).prod (angleChart a)).trans
    (halfSpaceCoordinates T).symm.toOpenPartialHomeomorph

theorem boundaryChart_apply (T a : ℝ) (q : HalfCylinder T) :
    (boundaryChart T a q).1 = WithLp.toLp 2 ![(q.1 : ℝ)-T, angleChart a q.2] := rfl

theorem boundaryChart_source (T a : ℝ) :
    (boundaryChart T a).source = {q : HalfCylinder T | q.2 ≠ (a : AddCircle (2*Real.pi))} := by
  ext q
  simp [boundaryChart, angleChart, AddCircle.openPartialHomeomorphCoe]

theorem boundaryChart_target (T a : ℝ) :
    (boundaryChart T a).target =
      {p : EuclideanHalfSpace 2 | a < p.1 1 ∧ p.1 1 < a+2*Real.pi} := by
  ext p
  simp [boundaryChart, angleChart, AddCircle.openPartialHomeomorphCoe, halfSpaceCoordinates]

/-- Any lift strictly inside the chosen interval lies in the chart source. -/
theorem mem_boundaryChart_source_of_lift (T a θ : ℝ) (t : Set.Ici T)
    (hθ : θ ∈ Set.Ioo a (a+2*Real.pi)) :
    (t, (θ : AddCircle (2*Real.pi))) ∈ (boundaryChart T a).source := by
  have h := (AddCircle.openPartialHomeomorphCoe (2*Real.pi) a).map_source hθ
  rw [boundaryChart_source]
  exact h

/-- Every point, including every boundary point, has an actual half-space
chart obtained by centering the lift interval at one of its angular lifts. -/
theorem exists_boundaryChart (T : ℝ) (q : HalfCylinder T) :
    ∃ a : ℝ, q ∈ (boundaryChart T a).source := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (2*Real.pi)) q.2
  refine ⟨θ-Real.pi, ?_⟩
  have hmem : θ ∈ Set.Ioo (θ-Real.pi) (θ-Real.pi+2*Real.pi) := by
    constructor <;> linarith [Real.pi_pos]
  have h := mem_boundaryChart_source_of_lift T (θ-Real.pi) θ q.1 hmem
  have hcoe : (θ : AddCircle (2*Real.pi)) = q.2 := hθ
  have heq : (q.1, (θ : AddCircle (2*Real.pi))) = q := Prod.ext rfl hcoe
  rw [heq] at h
  exact h

/-- The chosen angular representative after quotienting is locally a literal
translation. No global differentiability of a branch of arg is assumed. -/
theorem angleChart_coe_eventuallyEq (a θ : ℝ)
    (hθ : (θ : AddCircle (2*Real.pi)) ∈ (angleChart a).source) :
    (fun y : ℝ ↦ angleChart a (y : AddCircle (2*Real.pi))) =ᶠ[𝓝 θ]
      (fun y : ℝ ↦ y + (angleChart a (θ : AddCircle (2*Real.pi))-θ)) := by
  let c := angleChart a (θ : AddCircle (2*Real.pi))-θ
  have hrep := (angleChart a).map_source hθ
  change angleChart a (θ : AddCircle (2*Real.pi)) ∈ Set.Ioo a (a+2*Real.pi) at hrep
  have hc : (c : AddCircle (2*Real.pi)) = 0 := by
    have hi := (angleChart a).left_inv hθ
    change (angleChart a (θ : AddCircle (2*Real.pi)) : AddCircle (2*Real.pi)) =
      (θ : AddCircle (2*Real.pi)) at hi
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2*Real.pi)))
      (angleChart a (θ : AddCircle (2*Real.pi))-θ) = 0
    rw [map_sub]
    change (angleChart a (θ : AddCircle (2*Real.pi)) : AddCircle (2*Real.pi)) -
      (θ : AddCircle (2*Real.pi)) = 0
    rw [hi, sub_self]
  have hθI : θ ∈ Set.Ioo (a-c) (a+2*Real.pi-c) := by
    dsimp [c]
    constructor <;> linarith [hrep.1, hrep.2]
  filter_upwards [isOpen_Ioo.mem_nhds hθI] with y hy
  have hyI : y+c ∈ (angleChart a).target := by
    change y+c ∈ Set.Ioo a (a+2*Real.pi)
    constructor <;> linarith [hy.1, hy.2]
  have hi := (angleChart a).right_inv hyI
  change angleChart a ((y+c : ℝ) : AddCircle (2*Real.pi)) = y+c at hi
  have hcoe : ((y+c : ℝ) : AddCircle (2*Real.pi)) = (y : AddCircle (2*Real.pi)) := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2*Real.pi))) (y+c) = _
    rw [map_add]
    change (y : AddCircle (2*Real.pi)) + (c : AddCircle (2*Real.pi)) = _
    rw [hc, add_zero]
  rw [hcoe] at hi
  exact hi

/-- Every angular transition lift is smooth where its chart is defined. -/
theorem angleChart_coe_contDiffAt (a θ : ℝ)
    (hθ : (θ : AddCircle (2*Real.pi)) ∈ (angleChart a).source) :
    ContDiffAt ℝ ∞ (fun y : ℝ ↦ angleChart a (y : AddCircle (2*Real.pi))) θ := by
  have h := angleChart_coe_eventuallyEq a θ hθ
  have ha : ContDiffAt ℝ ∞
      (fun y : ℝ ↦ y + (angleChart a (θ : AddCircle (2*Real.pi))-θ)) θ := by fun_prop
  exact ha.congr_of_eventuallyEq h

/-- The explicit covering charts endow the literal source with a charted
space in the standard half-space carrier. Smooth compatibility is separate. -/
instance halfCylinderChartedSpace (T : ℝ) : ChartedSpace (EuclideanHalfSpace 2) (HalfCylinder T) where
  atlas := {e | ∃ a : ℝ, e = boundaryChart T a}
  chartAt q := boundaryChart T (exists_boundaryChart T q).choose
  mem_chart_source q := (exists_boundaryChart T q).choose_spec
  chart_mem_atlas _q := ⟨_, rfl⟩

/-- The first standard half-space coordinate detects the original boundary. -/
theorem boundaryChart_first_eq_zero_iff (T a : ℝ) (q : HalfCylinder T) :
    (boundaryChart T a q).1 0 = 0 ↔ (q.1 : ℝ) = T := by
  change (q.1 : ℝ)-T = 0 ↔ _
  exact sub_eq_zero

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

/-- The smooth extended transition reading, with the normal coordinate
unchanged. This function avoids the model inverse's outside-half-space clamp. -/
def transitionReading (b : ℝ) (x : Model2) : Model2 :=
  WithLp.toLp 2 ![x 0, angleChart b (x 1 : AddCircle (2*Real.pi))]

/-- Exact transition formula on the half-space carrier itself. -/
theorem boundaryChart_transition_apply (T a b : ℝ) (p : EuclideanHalfSpace 2) :
    ((boundaryChart T b ((boundaryChart T a).symm p)).1 : Model2) =
      transitionReading b p.1 := by
  change WithLp.toLp 2 ![(T + p.1 0)-T,
      angleChart b (p.1 1 : AddCircle (2*Real.pi))] = _
  unfold transitionReading
  congr 1
  ext i
  fin_cases i <;> simp

/-- The extended reading is smooth whenever the angular chart is defined. -/
theorem transitionReading_contDiffAt (b : ℝ) (x : Model2)
    (hx : (x 1 : AddCircle (2*Real.pi)) ∈ (angleChart b).source) :
    ContDiffAt ℝ ∞ (transitionReading b) x := by
  have h0 : ContDiffAt ℝ ∞ (fun y : Model2 ↦ y 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : Model2 ↦ y 1) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have ha := (angleChart_coe_contDiffAt b (x 1) hx).comp x h1
  have hc : ContDiffAt ℝ ∞ (fun y : Model2 ↦
      ![y 0, angleChart b (y 1 : AddCircle (2*Real.pi))]) x := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact h0
    · exact ha
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.contDiffAt.comp x hc

/-- Every chart transition is smooth in the actual standard boundary model. -/
theorem boundaryChart_transition_contDiffOn (T a b : ℝ) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 2) ∘ ((boundaryChart T a).symm.trans (boundaryChart T b)) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((boundaryChart T a).symm.trans (boundaryChart T b)).source ∩
        Set.range (𝓡∂ 2)) := by
  let e := (boundaryChart T a).symm.trans (boundaryChart T b)
  let S := (𝓡∂ 2).symm ⁻¹' e.source ∩ Set.range (𝓡∂ 2)
  have heq : ∀ y ∈ S,
      ((𝓡∂ 2) ∘ e ∘ (𝓡∂ 2).symm) y = transitionReading b y := by
    intro y hy
    have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy.2
    have h := boundaryChart_transition_apply T a b ((𝓡∂ 2).symm y)
    change (boundaryChart T b ((boundaryChart T a).symm ((𝓡∂ 2).symm y))).1 = _
    rw [hinv] at h
    exact h
  intro x hx
  have hinv : ((𝓡∂ 2).symm x).1 = x := (𝓡∂ 2).right_inv hx.2
  have hb : (x 1 : AddCircle (2*Real.pi)) ∈ (angleChart b).source := by
    have h := hx.1
    change (𝓡∂ 2).symm x ∈ e.source at h
    rw [OpenPartialHomeomorph.trans_source] at h
    have hb := h.2
    rw [boundaryChart_source] at hb
    change (((𝓡∂ 2).symm x).1 1 : AddCircle (2*Real.pi)) ≠
      (b : AddCircle (2*Real.pi)) at hb
    rw [hinv] at hb
    exact hb
  exact (transitionReading_contDiffAt b x hb).contDiffWithinAt.congr
    (fun y hy ↦ heq y hy) (heq x hx)

/-- The actual half-cylinder is a smooth manifold with boundary in the
literal standard model, with compatibility proved from angular translations. -/
instance halfCylinderIsManifold (T : ℝ) : IsManifold (𝓡∂ 2) ∞ (HalfCylinder T) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  exact boundaryChart_transition_contDiffOn T a b

/-- The standard manifold boundary is exactly the original initial circle,
not an extra chart cut or an omitted boundary. -/
theorem isBoundaryPoint_iff (T : ℝ) (q : HalfCylinder T) :
    (𝓡∂ 2).IsBoundaryPoint q ↔ (q.1 : ℝ) = T := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (extChartAt (𝓡∂ 2) q q) 0 ↔ _
  change 0 = (boundaryChart T (exists_boundaryChart T q).choose q).1 0 ↔ _
  rw [eq_comm]
  exact boundaryChart_first_eq_zero_iff T _ q

/-- The standard interior is the literal open tail t>T. -/
theorem isInteriorPoint_iff (T : ℝ) (q : HalfCylinder T) :
    (𝓡∂ 2).IsInteriorPoint q ↔ T < (q.1 : ℝ) := by
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < (extChartAt (𝓡∂ 2) q q) 0 ↔ _
  change 0 < (q.1 : ℝ)-T ↔ _
  exact sub_pos

/-- Inverse charts read the actual position as the original smooth real-cover
formula, with t=T+x₀ and angle=x₁. -/
theorem exteriorPosition_boundaryChart_symm (k l : ℕ) (s T a : ℝ)
    (p : EuclideanHalfSpace 2) :
    exteriorPosition k l s T ((boundaryChart T a).symm p) =
      FraserSargentParametrization.position (k : ℝ) (l : ℝ) s (T+p.1 0) (p.1 1) := by
  change FraserSargentPunctureParametrization.circlePosition k l s (T+p.1 0)
    (p.1 1 : AddCircle (2*Real.pi)) = _
  exact FraserSargentPunctureParametrization.circlePosition_coe k l s _ _

/-- A smooth ordinary extension of the physical inverse-chart reading to
all standard model coordinates, including outside the half-space. -/
theorem positionReading_contDiff (k l : ℕ) (s T : ℝ) :
    ContDiff ℝ ∞ (fun x : Model2 ↦ FraserSargentParametrization.position
      (k : ℝ) (l : ℝ) s (T+x 0) (x 1)) := by
  have h0 : ContDiff ℝ ∞ (fun x : Model2 ↦ x 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Model2 ↦ x 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  exact (FraserSargentParametrization.position_contDiff (k : ℝ) (l : ℝ) s).comp
    ((contDiff_const.add h0).prodMk h1)

/-- The actual global position is smooth as a map from the constructed
standard manifold with boundary into ambient Euclidean four-space. -/
theorem exteriorPosition_contMDiff (k l : ℕ) (s T : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, FraserSargentParametrization.Ambient) ∞
      (exteriorPosition k l s T) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(exteriorPosition_continuous k l s T).continuousAt, ?_⟩
  have hreading : ∀ y ∈ Set.range (𝓡∂ 2),
      (extChartAt 𝓘(ℝ, FraserSargentParametrization.Ambient)
        (exteriorPosition k l s T q) ∘ exteriorPosition k l s T ∘
          (extChartAt (𝓡∂ 2) q).symm) y =
        FraserSargentParametrization.position (k : ℝ) (l : ℝ) s (T+y 0) (y 1) := by
    intro y hy
    have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy
    change exteriorPosition k l s T
      ((boundaryChart T (exists_boundaryChart T q).choose).symm ((𝓡∂ 2).symm y)) = _
    rw [exteriorPosition_boundaryChart_symm, hinv]
  have hpoint : extChartAt (𝓡∂ 2) q q ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact (positionReading_contDiff k l s T).contDiffAt.contDiffWithinAt.congr
    hreading (hreading _ hpoint)

end SteklovLean.FraserSargentHalfCylinderCharts

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.halfSpaceCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.halfSpaceCoordinates

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_apply

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_source

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_target

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.mem_boundaryChart_source_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.mem_boundaryChart_source_of_lift

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.exists_boundaryChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.exists_boundaryChart

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.angleChart_coe_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.angleChart_coe_eventuallyEq

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.angleChart_coe_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.angleChart_coe_contDiffAt

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_first_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_first_eq_zero_iff

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_transition_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_transition_apply

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.transitionReading_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.transitionReading_contDiffAt

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_transition_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.boundaryChart_transition_contDiffOn

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.halfCylinderChartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.halfCylinderChartedSpace

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.halfCylinderIsManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.halfCylinderIsManifold

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.isBoundaryPoint_iff

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.isInteriorPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.isInteriorPoint_iff

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.exteriorPosition_boundaryChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.exteriorPosition_boundaryChart_symm

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.positionReading_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.positionReading_contDiff

/-- info: 'SteklovLean.FraserSargentHalfCylinderCharts.exteriorPosition_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHalfCylinderCharts.exteriorPosition_contMDiff
