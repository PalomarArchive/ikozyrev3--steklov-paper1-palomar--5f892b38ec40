module

public import SteklovLean.ExteriorNearIdentity
public import SteklovLean.HorizontalCoordinateError
public import SteklovLean.RegularEndConjugateAsymptotics

@[expose] public section

/-! # Global injectivity and exterior image of the original conformal pair

The normalized conjugate constructed from original minimal end geometry gives
a globally injective coordinate map on an explicit far tail. Its image contains
an explicit entire exterior region. Both global properties follow from derived
value and derivative estimates, without a prescribed global inverse.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndConformalEmbedding
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndSmoothParametrization RegularEndClosedTail RegularEndHorizontalClosedForm
open HorizontalConjugateMetric HorizontalConjugateError HorizontalCoordinateError
open RegularEndConjugateAsymptotics

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Beyond this original-data radius the actual coordinate error derivative
has operator norm at most one half. -/
def derivativeRadius (D : ExteriorRegularGraphEnd F) : ℝ :=
  max (max (2 * D.R) 1) (2 * errorConstant D + 2)

/-- Explicit radius beyond which the original coordinate pair is injective. -/
def sourceRadius (D : ExteriorRegularGraphEnd F) : ℝ := derivativeRadius D + 2 * valueConstant D

/-- Explicit target exterior guaranteed to lie in the image of the source tail. -/
def targetRadius (D : ExteriorRegularGraphEnd F) : ℝ := derivativeRadius D + 3 * valueConstant D

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]

/-- The minimal graph equation constructs one normalized C2 horizontal pair,
globally injective on its far tail and covering an entire target exterior. -/
theorem exists_injective_horizontal_pair_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R, HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      (∀ x : WithLp 2 (ℝ × ℝ), max (2 * D.R) 1 < ‖x‖ →
        |u x - secondHorizontal x| ≤ valueConstant D / ‖x‖ ∧
        ‖fderiv ℝ u x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2) ∧
      InjOn (coordinateMap u) {x | sourceRadius D < ‖x‖} ∧
      {y | targetRadius D < ‖y‖} ⊆ (coordinateMap u) '' {x | sourceRadius D < ‖x‖} := by
  obtain ⟨u, hu, hdu, hphys, hb⟩ :=
    exists_normalized_horizontal_conjugate_of_minimalGraphEquation D hgraph
  have hC := errorConstant_nonneg D
  have hK := valueConstant_nonneg D
  have hfar (x : WithLp 2 (ℝ × ℝ)) (hx : derivativeRadius D < ‖x‖) :
      max (2 * D.R) 1 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hpoint (x : WithLp 2 (ℝ × ℝ)) (hx : derivativeRadius D < ‖x‖) :
      D.R < ‖x‖ ∧ 1 < ‖x‖ := by
    have h2 := (le_max_left _ _).trans_lt (hfar x hx)
    exact ⟨by linarith [D.hR], (le_max_right _ _).trans_lt (hfar x hx)⟩
  have hdifferentiable (x : WithLp 2 (ℝ × ℝ)) (hx : derivativeRadius D < ‖x‖) :
      DifferentiableAt ℝ (fun y ↦ coordinateMap u y - y) x :=
    (hasFDerivAt_coordinate_error (hdu ⟨x, hpoint x hx⟩)).differentiableAt
  have hderivative (x : WithLp 2 (ℝ × ℝ)) (hx : derivativeRadius D < ‖x‖) :
      ‖fderiv ℝ (fun y ↦ coordinateMap u y - y) x‖ ≤ (1 / 2 : NNReal) := by
    calc
      _ ≤ ‖fderiv ℝ u x - secondHorizontal‖ :=
        norm_fderiv_coordinate_error (hdu ⟨x, hpoint x hx⟩).differentiableAt
      _ ≤ errorConstant D / ‖x‖ ^ 2 := (hb x (hfar x hx)).2
      _ ≤ (1 / 2 : NNReal) := by
        have hr1 := (hpoint x hx).2
        have hrC : 2 * errorConstant D + 2 < ‖x‖ := (le_max_right _ _).trans_lt hx
        norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans hr1))).mpr
        nlinarith [sq_nonneg (‖x‖ - 1)]
  have hvalue (x : WithLp 2 (ℝ × ℝ)) (hx : derivativeRadius D < ‖x‖) :
      ‖coordinateMap u x - x‖ ≤ valueConstant D := by
    rw [norm_coordinate_error]
    exact (hb x (hfar x hx)).1.trans (div_le_self hK (hpoint x hx).2.le)
  exact ⟨u, hu, hdu, hphys, hb,
    ExteriorNearIdentity.injOn_exterior hK (by norm_num : (1 / 2 : NNReal) < 1)
      hdifferentiable hderivative hvalue,
    ExteriorNearIdentity.exterior_subset_image hK (by norm_num : (1 / 2 : NNReal) < 1)
      hdifferentiable hderivative hvalue⟩

/-- The original minimal end constructs one normalized C2 horizontal pair,
globally injective on its far tail and covering an entire target exterior.
Injectivity, image inclusion and quantitative estimates are all conclusions. -/
theorem exists_injective_horizontal_pair (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) 2 (u ∘ frameBase D) D.endSet ∧
      (∀ x : WithLp 2 (ℝ × ℝ), max (2 * D.R) 1 < ‖x‖ →
        |u x - secondHorizontal x| ≤ valueConstant D / ‖x‖ ∧
        ‖fderiv ℝ u x - secondHorizontal‖ ≤ errorConstant D / ‖x‖ ^ 2) ∧
      InjOn (coordinateMap u) {x | sourceRadius D < ‖x‖} ∧
      {y | targetRadius D < ‖y‖} ⊆
        (coordinateMap u) '' {x | sourceRadius D < ‖x‖} :=
  exists_injective_horizontal_pair_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndConformalEmbedding

/-- info: 'SteklovLean.RegularEndConformalEmbedding.derivativeRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalEmbedding.derivativeRadius

/-- info: 'SteklovLean.RegularEndConformalEmbedding.sourceRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalEmbedding.sourceRadius

/-- info: 'SteklovLean.RegularEndConformalEmbedding.targetRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalEmbedding.targetRadius

/-- info: 'SteklovLean.RegularEndConformalEmbedding.exists_injective_horizontal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalEmbedding.exists_injective_horizontal_pair

/-- info: 'SteklovLean.RegularEndConformalEmbedding.exists_injective_horizontal_pair_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndConformalEmbedding.exists_injective_horizontal_pair_of_minimalGraphEquation
