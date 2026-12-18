module

public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.RegularEndPhysicalChart

@[expose] public section

/-! # An entire punctured-disk chart on the actual surface

Reciprocal composition preserves the full source of the genuine physical
exterior chart, with explicit forward and inverse readings and C2 maps.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SteklovLean.PhysicalPunctureChart
open ExteriorPunctureChart HuberOssermanBridge

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]

/-- A differentiable reading of the original frameBase has its actual plane
differential in the original physical Cartesian tangent frame. -/
theorem derivative_frameBase_composition
    {F : ImmersionCoordinates.C2Immersion (M := M) I}
    (D : RegularEndCompactCore.ExteriorRegularGraphEnd F)
    (g : WithLp 2 (ℝ × ℝ) → ℂ) (x : RegularEndSmoothParametrization.positiveExteriorBase D.R)
    (hg : DifferentiableAt ℝ g x.1) (a : WithLp 2 (ℝ × ℝ)) :
    mvfderiv I (g ∘ RegularEndClosedTail.frameBase D) (D.chart x : M)
      (RegularEndTangentFrame.tangentFrame D x a) = fderiv ℝ g x.1 a := by
  have hc : DifferentiableAt ℝ g (RegularEndClosedTail.frameBase D (D.chart x : M)) := by
    rw [RegularEndClosedTail.frameBase_chart]
    exact hg
  have hframe := congrArg (fun A ↦ A a) (RegularEndTangentFrame.mvfderiv_frameBase_tangentFrame D x)
  change mvfderiv I (RegularEndClosedTail.frameBase D) (D.chart x : M)
    (RegularEndTangentFrame.tangentFrame D x a) = a at hframe
  unfold mvfderiv
  rw [mfderiv_comp (D.chart x : M) hc.mdifferentiableAt
    ((RegularEndTangentFrame.contMDiff_frameBase D).mdifferentiable (by norm_num) _), mfderiv_eq_fderiv]
  change fderiv ℝ g (RegularEndClosedTail.frameBase D (D.chart x : M))
    (mvfderiv I (RegularEndClosedTail.frameBase D) (D.chart x : M)
      (RegularEndTangentFrame.tangentFrame D x a)) = _
  rw [RegularEndClosedTail.frameBase_chart, hframe]

/-- An actual physical exterior chart becomes an actual entire punctured-disk
chart, with the same physical source and a literal reciprocal inverse. -/
theorem exists_chart (c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)))
    {T : ℝ} (hT : 0 < T) (hct : c.target = {y | T < ‖y‖})
    (hc : ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source)
    (hi : ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target) :
    ∃ p : OpenPartialHomeomorph M ℂ,
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹} ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target := by
  let b := c.trans baseComplex.toHomeomorph.toOpenPartialHomeomorph
  have hbs : b.source = c.source := by simp [b]
  have hbt : b.target = {z : ℂ | T < ‖z‖} := by
    ext z
    simp [b, hct]
  let p := b.trans reciprocalOpenPartialHomeomorph
  have hnonzero (q : M) (hq : q ∈ c.source) : baseComplex (c q) ≠ 0 := by
    have hy := c.map_source hq
    rw [hct] at hy
    exact norm_pos_iff.mp (by rw [baseComplex.norm_map]; exact hT.trans hy)
  have hps : p.source = c.source := by
    ext q
    rw [OpenPartialHomeomorph.trans_source, hbs]
    change q ∈ c.source ∧ baseComplex (c q) ≠ 0 ↔ q ∈ c.source
    exact ⟨And.left, fun hq ↦ ⟨hq, hnonzero q hq⟩⟩
  have hpt : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹} := by
    ext z
    rw [OpenPartialHomeomorph.trans_target, hbt]
    change z ≠ 0 ∧ T < ‖z⁻¹‖ ↔ z ≠ 0 ∧ ‖z‖ < T⁻¹
    rw [norm_inv]
    constructor <;> rintro ⟨hz, h⟩
    · exact ⟨hz, (lt_inv_comm₀ hT (norm_pos_iff.mpr hz)).mp h⟩
    · exact ⟨hz, (lt_inv_comm₀ (norm_pos_iff.mpr hz) hT).mp h⟩
  refine ⟨p, fun _ ↦ rfl, fun _ ↦ rfl, hps, hpt, ?_, ?_⟩
  · rw [hps]
    intro q hq
    have hlin : ContDiffAt ℝ 2 (fun y ↦ (baseComplex y)⁻¹) (c q) :=
      baseComplex.toContinuousLinearEquiv.contDiff.contDiffAt.inv (hnonzero q hq)
    exact (hlin.contMDiffAt.comp q (hc.contMDiffAt (c.open_source.mem_nhds hq))).contMDiffWithinAt
  · intro z hz
    have hz' : z ≠ 0 ∧ ‖z‖ < T⁻¹ := by rwa [hpt] at hz
    have hy : baseComplex.symm z⁻¹ ∈ c.target := by
      rw [hct]
      change T < ‖baseComplex.symm z⁻¹‖
      rw [baseComplex.symm.norm_map, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hz'.1) hT).mp hz'.2
    have hInv : ContDiffAt ℝ 2 (fun w : ℂ ↦ w⁻¹) z := contDiffAt_id.inv hz'.1
    have hlin := baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hInv
    exact ((hi.contMDiffAt (c.open_target.mem_nhds hy)).comp z hlin.contMDiffAt).contMDiffWithinAt

end SteklovLean.PhysicalPunctureChart

/-- info: 'SteklovLean.PhysicalPunctureChart.derivative_frameBase_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalPunctureChart.derivative_frameBase_composition

/-- info: 'SteklovLean.PhysicalPunctureChart.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalPunctureChart.exists_chart
