module

public import SteklovLean.ExteriorGradientLimit

@[expose] public section

/-! # A normalized conjugate asymptotic to the original second coordinate

The original minimal regular end constructs a single-valued C2 conjugate.
Its already proved derivative error constructs a common constant at infinity.
Subtracting this constant gives a genuine whole-end conjugate with uniform
O(1/r) value error, without a prescribed expansion or asymptotic coefficient.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndConjugateAsymptotics
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndSmoothParametrization RegularEndClosedTail RegularEndHorizontalClosedForm
open RegularEndHorizontalConjugate HorizontalConjugateMetric HorizontalConjugateError

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The uniform value-error constant determined entirely by the original end. -/
def valueConstant (D : ExteriorRegularGraphEnd F) : ℝ := (1 + Real.pi) * errorConstant D

theorem valueConstant_nonneg (D : ExteriorRegularGraphEnd F) : 0 ≤ valueConstant D := by
  exact mul_nonneg (by positivity) (errorConstant_nonneg D)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]

/-- The minimal graph equation constructs a normalized conjugate with uniform
value and differential error estimates. -/
theorem exists_normalized_horizontal_conjugate_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R, HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      (∀ x : WithLp 2 (ℝ × ℝ), max (2 * D.R) 1 < ‖x‖ →
        |u x - secondHorizontal x| ≤ valueConstant D / ‖x‖ ∧
        ‖fderiv ℝ u x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2) := by
  obtain ⟨u, hu, hdu, hphys, _⟩ :=
    exists_horizontal_conjugate_of_minimalGraphEquation D hgraph
  let R := max (2 * D.R) 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hpoint (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) : D.R < ‖x‖ ∧ 1 < ‖x‖ := by
    have hfar := (le_max_left (2 * D.R) 1).trans_lt hx
    exact ⟨by linarith [D.hR], (le_max_right _ _).trans_lt hx⟩
  have hdiff (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) :
      HasFDerivAt (fun y ↦ u y - secondHorizontal y)
        (horizontalConjugateForm D.f x - secondHorizontal) x :=
    (hdu ⟨x, hpoint x hx⟩).sub secondHorizontal.hasFDerivAt
  have hbound (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) :
      ‖horizontalConjugateForm D.f x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2 :=
    norm_form_error D ((le_max_left _ _).trans_lt hx) ((le_max_right _ _).trans_lt hx).le
  obtain ⟨c, hc⟩ := ExteriorGradientLimit.exists_exterior_constant hR (errorConstant_nonneg D)
    hdiff hbound
  refine ⟨fun x ↦ u x - c, hu.sub contDiffOn_const, ?_, ?_, ?_⟩
  · intro x
    exact (hdu x).sub_const c
  · exact hphys.sub contMDiffOn_const
  · intro x hx
    constructor
    · change |u x - c - secondHorizontal x| ≤ valueConstant D / ‖x‖
      rw [show u x - c - secondHorizontal x = u x - secondHorizontal x - c by ring]
      exact hc x hx
    · exact norm_derivative_error D ((hdu ⟨x, hpoint x hx⟩).sub_const c)
        ((le_max_left _ _).trans_lt hx) ((le_max_right _ _).trans_lt hx).le

/-- Original minimal end data construct a normalized conjugate with uniform
O(1/norm x) value error and O(1/norm x²) differential error at all far points.
The common normalization constant and both estimates are derived. -/
theorem exists_normalized_horizontal_conjugate (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      (∀ x : WithLp 2 (ℝ × ℝ), max (2 * D.R) 1 < ‖x‖ →
        |u x - secondHorizontal x| ≤ valueConstant D / ‖x‖ ∧
        ‖fderiv ℝ u x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2) :=
  exists_normalized_horizontal_conjugate_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndConjugateAsymptotics

/-- info: 'SteklovLean.RegularEndConjugateAsymptotics.valueConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConjugateAsymptotics.valueConstant

/-- info: 'SteklovLean.RegularEndConjugateAsymptotics.valueConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConjugateAsymptotics.valueConstant_nonneg

/-- info: 'SteklovLean.RegularEndConjugateAsymptotics.exists_normalized_horizontal_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConjugateAsymptotics.exists_normalized_horizontal_conjugate

/-- info: 'SteklovLean.RegularEndConjugateAsymptotics.exists_normalized_horizontal_conjugate_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConjugateAsymptotics.exists_normalized_horizontal_conjugate_of_minimalGraphEquation
