module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndOrderOneAdmissibility

@[expose] public section

/-! # Planar and catenoidal specializations of a regular end

The article defines the two alternatives directly by the logarithmic
coefficient in its regular graph expansion.  This file records that literal
definition on `ArticleRegularGraphEnd`, transports it through the restricted
geometric carrier, and specializes the order-one puncture expansion.  No
classification theorem is smuggled into the definition.
-/

noncomputable section

open Set Metric
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndArticleCarrier

open ImmersionCoordinates

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The article's literal definition: a regular end is planar when its
logarithmic graph coefficient vanishes. -/
def ArticleRegularGraphEnd.IsPlanar (G : ArticleRegularGraphEnd F) : Prop :=
  G.a = 0

/-- The complementary literal definition used for a catenoidal end. -/
def ArticleRegularGraphEnd.IsCatenoidal (G : ArticleRegularGraphEnd F) : Prop :=
  G.a ≠ 0

theorem ArticleRegularGraphEnd.isCatenoidal_iff_not_isPlanar
    (G : ArticleRegularGraphEnd F) : G.IsCatenoidal ↔ ¬G.IsPlanar := by
  rfl

end SteklovLean.RegularEndArticleCarrier

namespace SteklovLean.RegularEndPlanarSpecialization

open ImmersionCoordinates
open RegularEndArticleCarrier
open RegularEndOrderOneAdmissibility
open ConformalVariableOrderPunctureAdmissibility
open HigherOrderPuncturePrincipalParts

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- Restricting an article planar end retains its zero logarithmic growth
coefficient exactly. -/
theorem retained_logRate_eq_zero
    {G : ArticleRegularGraphEnd F} (data : ArticleOrderOneEndData G)
    (hplanar : G.IsPlanar) : data.D.a = 0 :=
  data.logRate_eq.trans hplanar

/-- For a planar end the vertical order-one coefficient vector is the zero
vector, so no logarithmic principal part remains. -/
theorem planar_verticalCoefficients_eq_zero
    {G : ArticleRegularGraphEnd F} (data : ArticleOrderOneEndData G)
    (hplanar : G.IsPlanar) : verticalCoefficients data.D.a = 0 := by
  rw [retained_logRate_eq_zero data hplanar]
  ext i
  fin_cases i <;> rfl

/-- The vertical coordinate of a planar end has literal zero principal
coefficients in the genuine puncture chart. -/
theorem planar_vertical_hasCoefficients_zero
    {G : ArticleRegularGraphEnd F} (data : ArticleOrderOneEndData G)
    (hplanar : G.IsPlanar) :
    HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ data.radius)
      (fun _ z ↦ vertical data.D data.puncture z) 0 := by
  have h := data.framed_admissible.2.2
  have hc : (fun _ : Unit ↦ verticalCoefficients data.D.a) = 0 := by
    funext l
    exact planar_verticalCoefficients_eq_zero data hplanar
  simpa only [hc] using h

/-- Equivalently, the graph height is bounded on the punctured disk of a
planar end.  The bound is a conclusion of the proved order-one expansion. -/
theorem planar_vertical_bounded
    {G : ArticleRegularGraphEnd F} (data : ArticleOrderOneEndData G)
    (hplanar : G.IsPlanar) :
    ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) data.radius \ {0},
      |vertical data.D data.puncture z| ≤ B := by
  obtain ⟨B, hB⟩ := planar_vertical_hasCoefficients_zero data hplanar ()
  refine ⟨B, ?_⟩
  intro z hz
  simpa [principalPart] using hB z hz

/-- The catenoidal alternative retains a nonzero logarithmic coefficient. -/
theorem retained_logRate_ne_zero
    {G : ArticleRegularGraphEnd F} (data : ArticleOrderOneEndData G)
    (hcatenoidal : G.IsCatenoidal) : data.D.a ≠ 0 := by
  rw [data.logRate_eq]
  exact hcatenoidal

end SteklovLean.RegularEndPlanarSpecialization

section AxiomCheck

open SteklovLean.RegularEndPlanarSpecialization

/-- info: 'SteklovLean.RegularEndPlanarSpecialization.planar_vertical_hasCoefficients_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planar_vertical_hasCoefficients_zero

/-- info: 'SteklovLean.RegularEndPlanarSpecialization.planar_vertical_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms planar_vertical_bounded

end AxiomCheck
