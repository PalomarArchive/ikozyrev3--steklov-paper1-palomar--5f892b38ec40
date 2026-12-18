module

public import SteklovLean.ClosedFormPullback
public import SteklovLean.RegularEndHorizontalClosedForm

@[expose] public section

/-! # The actual horizontal conjugate form on the polar cover of a regular end

The cover form is the literal differential pullback of the Cartesian form.
Its smoothness, closedness and angle periodicity are proved from the original
end data. A global primitive and its periods are not premises of this module.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.RegularEndHorizontalCover
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph
open RegularEndCompactCore RegularEndSmoothParametrization RegularEndHorizontalClosedForm

private theorem contDiff_polarMap :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ polarBase z.1 z.2) := by
  unfold polarBase
  simp only [polarCoord_symm_apply]
  fun_prop

private theorem fderiv_polarMap (z v : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ polarBase z.1 z.2) z v =
      v.1 • polarRadial z.2 + v.2 • polarAngular z.1 z.2 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have h := e.symm.hasFDerivAt.comp z (hasFDerivAt_polarCoord_symm z)
  change fderiv ℝ (e.symm ∘ polarCoord.symm) z v = _
  rw [h.fderiv]
  apply e.injective
  ext <;> simp [ContinuousLinearMap.comp_apply, fderivPolarCoordSymm,
    Matrix.toLin_finTwoProd_toContinuousLinearMap, polarRadial, polarAngular, e]
  all_goals ring

/-- The ordinary differential pullback of the original Cartesian form. -/
def coverForm (f : WithLp 2 (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ClosedFormPullback.pullback (fun z : ℝ × ℝ ↦ polarBase z.1 z.2)
    (horizontalConjugateForm f) z

/-- The exact radial and angular tangent reading of the cover form. -/
theorem coverForm_apply (f : WithLp 2 (ℝ × ℝ) → ℝ) (z v : ℝ × ℝ) :
    coverForm f z v = horizontalConjugateForm f (polarBase z.1 z.2)
      (v.1 • polarRadial z.2 + v.2 • polarAngular z.1 z.2) := by
  unfold coverForm ClosedFormPullback.pullback
  rw [ContinuousLinearMap.comp_apply, fderiv_polarMap]

/-- The full covering form is periodic, including both differential components. -/
theorem coverForm_periodic (f : WithLp 2 (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    coverForm f (z + (0, 2 * Real.pi)) = coverForm f z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [coverForm_apply, coverForm_apply]
  simp [polarBase, polarRadial, polarAngular, polarCoord_symm_apply]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

private theorem polarMap_mem (D : ExteriorRegularGraphEnd F) {z : ℝ × ℝ}
    (hz : max D.R 1 < z.1) : D.R < ‖polarBase z.1 z.2‖ ∧ 1 < ‖polarBase z.1 z.2‖ := by
  have h1 : 1 < z.1 := (le_max_right _ _).trans_lt hz
  rw [norm_polarBase _ _ (zero_lt_one.trans h1)]
  exact ⟨(le_max_left _ _).trans_lt hz, h1⟩

/-- C1 regularity on the whole convex covering half-plane from original C2 data. -/
theorem contDiffOn_coverForm (D : ExteriorRegularGraphEnd F) :
    ContDiffOn ℝ 1 (coverForm D.f) {z | max D.R 1 < z.1} := by
  intro z hz
  exact (ClosedFormPullback.contDiffAt_pullback
    (contDiff_polarMap.contDiffAt.of_le (by norm_num))
    ((contDiffOn_horizontalConjugateForm D).contDiffAt
      ((isOpen_positiveExteriorBase_set D.R).mem_nhds (polarMap_mem D hz)))).contDiffWithinAt

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold I ∞ M]

/-- The minimal graph equation implies closedness on the entire polar cover. -/
theorem fderiv_coverForm_symmetric_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D)
    (z : ℝ × ℝ) (hz : max D.R 1 < z.1)
    (v w : ℝ × ℝ) :
    fderiv ℝ (coverForm D.f) z v w = fderiv ℝ (coverForm D.f) z w v := by
  apply ClosedFormPullback.fderiv_pullback_symmetric
  · exact contDiff_polarMap.contDiffAt.of_le (by norm_num)
  · exact ((contDiffOn_horizontalConjugateForm D).contDiffAt
      ((isOpen_positiveExteriorBase_set D.R).mem_nhds (polarMap_mem D hz))).differentiableAt
        (by norm_num)
  · exact fderiv_horizontalConjugateForm_symmetric_of_minimalGraphEquation
      D hgraph ⟨_, polarMap_mem D hz⟩

/-- Original geometric minimality implies closedness on the entire polar cover. -/
theorem fderiv_coverForm_symmetric (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) (z : ℝ × ℝ) (hz : max D.R 1 < z.1)
    (v w : ℝ × ℝ) :
    fderiv ℝ (coverForm D.f) z v w = fderiv ℝ (coverForm D.f) z w v :=
  fderiv_coverForm_symmetric_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)
    z hz v w

end SteklovLean.RegularEndHorizontalCover

/-- info: 'SteklovLean.RegularEndHorizontalCover.coverForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.coverForm

/-- info: 'SteklovLean.RegularEndHorizontalCover.coverForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.coverForm_apply

/-- info: 'SteklovLean.RegularEndHorizontalCover.coverForm_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.coverForm_periodic

/-- info: 'SteklovLean.RegularEndHorizontalCover.contDiffOn_coverForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.contDiffOn_coverForm

/-- info: 'SteklovLean.RegularEndHorizontalCover.fderiv_coverForm_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.fderiv_coverForm_symmetric

/-- info: 'SteklovLean.RegularEndHorizontalCover.fderiv_coverForm_symmetric_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndHorizontalCover.fderiv_coverForm_symmetric_of_minimalGraphEquation
