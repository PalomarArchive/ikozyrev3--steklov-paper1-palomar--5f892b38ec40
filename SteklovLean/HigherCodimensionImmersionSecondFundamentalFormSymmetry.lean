module

public import SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

noncomputable section

open Manifold Bundle Set Filter
open scoped ContDiff Manifold Bundle

namespace SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionNormalProjection
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

/-- The immersion written in the fixed extended source chart. -/
def immersionInChart (F : C2Immersion n (M := M) I) (p : M) : E → (AmbientN n) :=
  F.toFun ∘ (extChartAt I p).symm

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold I 1 M] in
/-- A C² immersion has a genuinely C² fixed-chart representative, including at boundary
points where differentiation is within the model-with-corners range. -/
theorem immersionInChart_contDiffWithinAt
    (F : C2Immersion n (M := M) I) (p : M) :
    ContDiffWithinAt ℝ 2 (immersionInChart F p) (range I) (extChartAt I p p) := by
  have h := (contMDiffAt_iff_source (I := I)
    (I' := modelWithCornersSelf ℝ (AmbientN n)) (x := p)).1
    (F.contMDiff_two.contMDiffAt (x := p))
  exact h.contDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold I 1 M] in
/-- The fixed-chart representative has symmetric second derivative, also at boundary points. -/
theorem immersionInChart_isSymmSndFDerivWithinAt
    (F : C2Immersion n (M := M) I) (p : M) :
    IsSymmSndFDerivWithinAt ℝ (immersionInChart F p) (range I) (extChartAt I p p) := by
  apply (immersionInChart_contDiffWithinAt F p).isSymmSndFDerivWithinAt
      (n := (2 : ℕ∞ω)) (by simp)
  · exact I.uniqueDiffOn
  · exact I.range_subset_closure_interior (mem_range_self _)
  · exact mem_range_self _

omit [FiniteDimensional ℝ E] in
/-- The canonical extension is constant in the fixed tangent coordinates on the chart target. -/
theorem vectorFieldChart_tangentExtension_eq
    (p : M) (Yp : TangentSpace I p) {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    vectorFieldChart p (tangentExtension p Yp) y = Yp := by
  have hq : (extChartAt I p).symm y ∈ (chartAt H p).source := by
    rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target hy
  unfold vectorFieldChart SteklovLean.ChartConnection.trivializationCoords
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I (M := M)) p) hq]
  unfold tangentExtension
  rw [Trivialization.continuousLinearMapAt_symmL _ hq]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simp)]
  rw [mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_apply Yp

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- On the genuine chart target, the coordinate differential family is the first derivative of
the fixed-chart immersion representative. -/
theorem ambientDifferentialChart_eq_fderivWithin_of_mem_target
    (F : C2Immersion n (M := M) I) (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    ambientDifferentialChart F p y =
      fderivWithin ℝ (immersionInChart F p) (range I) y := by
  have hq : (extChartAt I p).symm y ∈ (chartAt H p).source := by
    rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target hy
  unfold ambientDifferentialChart ambientDifferentialInCoordinates
  rw [inTangentCoordinates_eq_mfderiv_comp hq (by simp)]
  simp only [id_eq]
  rw [show extChartAt I p ((extChartAt I p).symm y) = y by
    exact (extChartAt I p).right_inv hy]
  simp only [extChartAt_self_eq, modelWithCornersSelf_coe]
  rw [mvfderiv_eq_fderiv, fderiv_id]
  calc
    _ = mfderivWithin (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ (AmbientN n))
        (immersionInChart F p) (range I) y := by
      rw [immersionInChart]
      rw [mfderiv_comp_mfderivWithin
        (I := modelWithCornersSelf ℝ E) (I' := I)
        (I'' := modelWithCornersSelf ℝ (AmbientN n)) y]
      · rfl
      · exact F.contMDiff_two.mdifferentiableAt (by norm_num)
      · exact mdifferentiableWithinAt_extChartAt_symm hy
      · exact UniqueDiffWithinAt.uniqueMDiffWithinAt
          (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range p hy))

    _ = _ := by
      rw [mfderivWithin_eq_fderivWithin]
      rfl

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- At the chart centre, the coordinate differential family is exactly the derivative of the
fixed-chart immersion representative. -/
theorem ambientDifferentialChart_center_eq_fderivWithin
    (F : C2Immersion n (M := M) I) (p : M) :
    ambientDifferentialChart F p (extChartAt I p p) =
      fderivWithin ℝ (immersionInChart F p) (range I) (extChartAt I p p) := by
  exact ambientDifferentialChart_eq_fderivWithin_of_mem_target F p (by simp)


omit [FiniteDimensional ℝ E] in
/-- For the canonical constant-coordinate extension, the actual ambient pushforward in the
source chart is locally the first chart derivative applied to the supplied tangent vector. -/
theorem ambientPushforward_tangentExtension_chart_eventuallyEq
    (F : C2Immersion n (M := M) I) (p : M) (Yp : TangentSpace I p) :
    (fun y ↦ ambientPushforward F (tangentExtension p Yp)
        ((extChartAt I p).symm y)) =ᶠ[nhdsWithin (extChartAt I p p) (range I)]
      (fun y ↦ fderivWithin ℝ (immersionInChart F p) (range I) y Yp) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
  rw [← ambientDifferentialChart_apply_vectorFieldChart F p
    (tangentExtension p Yp) hy]
  rw [vectorFieldChart_tangentExtension_eq p Yp hy]
  rw [ambientDifferentialChart_eq_fderivWithin_of_mem_target F p hy]

omit [FiniteDimensional ℝ E] in
/-- The derivative entering pointwise II is the Hessian slice of the fixed-chart immersion. -/
theorem ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv
    (F : C2Immersion n (M := M) I) (p : M) (Yp : TangentSpace I p) :
    ambientPushforwardDifferential F (tangentExtension p Yp) p =
      fderivWithin ℝ
        (fun y ↦ fderivWithin ℝ (immersionInChart F p) (range I) y Yp)
        (range I) (extChartAt I p p) := by
  rw [ambientPushforwardDifferential_eq_chartDerivative F p
    (tangentExtension p Yp)
    (ambientPushforward_tangentExtension_mdifferentiableAt F p Yp)]
  exact (ambientPushforward_tangentExtension_chart_eventuallyEq F p Yp).fderivWithin_eq_of_mem
    (mem_range_self _)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold I 1 M] in
/-- The two Hessian slices of the fixed-chart immersion commute. -/
theorem sndFDeriv_slice_symm
    (F : C2Immersion n (M := M) I) (p : M) (X Y : TangentSpace I p) :
    fderivWithin ℝ
        (fun y ↦ fderivWithin ℝ (immersionInChart F p) (range I) y Y)
        (range I) (extChartAt I p p) X =
      fderivWithin ℝ
        (fun y ↦ fderivWithin ℝ (immersionInChart F p) (range I) y X)
        (range I) (extChartAt I p p) Y := by
  have hD : DifferentiableWithinAt ℝ
      (fderivWithin ℝ (immersionInChart F p) (range I))
      (range I) (extChartAt I p p) :=
    ((immersionInChart_contDiffWithinAt F p).fderivWithin_right (m := 1)
      I.uniqueDiffOn (by norm_num) (mem_range_self _)).differentiableWithinAt one_ne_zero
  have hY := fderivWithin_clm_apply
    (s := range I) (x := extChartAt I p p)
    I.uniqueDiffWithinAt_image hD
    (differentiableWithinAt_const (c := Y))
  have hX := fderivWithin_clm_apply
    (s := range I) (x := extChartAt I p p)
    I.uniqueDiffWithinAt_image hD
    (differentiableWithinAt_const (c := X))
  calc
    _ = fderivWithin ℝ
          (fderivWithin ℝ (immersionInChart F p) (range I))
          (range I) (extChartAt I p p) X Y := by
      simpa using
        congrArg (fun L ↦ L X) hY
    _ = fderivWithin ℝ
          (fderivWithin ℝ (immersionInChart F p) (range I))
          (range I) (extChartAt I p p) Y X :=
      (immersionInChart_isSymmSndFDerivWithinAt F p).eq X Y
    _ = _ := by
      simpa using
        (congrArg (fun L ↦ L Y) hX).symm

/-- The actual pointwise second fundamental form of a C² immersion is symmetric. -/
theorem pointwiseSecondFundamentalForm_symm
    (F : C2Immersion n (M := M) I) (p : M) (X Y : TangentSpace I p) :
    pointwiseSecondFundamentalForm F p Y X =
      pointwiseSecondFundamentalForm F p X Y := by
  apply Subtype.ext
  simp only [pointwiseSecondFundamentalForm_apply]
  rw [pointwiseSecondFundamentalFormNormalRaw_coe,
    pointwiseSecondFundamentalFormNormalRaw_coe]
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm normalComponent
  change (normalComponent F p)
      (ambientPushforwardDifferential F (tangentExtension p Y) p X) =
    (normalComponent F p)
      (ambientPushforwardDifferential F (tangentExtension p X) p Y)
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv F p Y]
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv F p X]
  exact congrArg (normalComponent F p) (sndFDeriv_slice_symm F p X Y)

end SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart_isSymmSndFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.immersionInChart_isSymmSndFDerivWithinAt

/-- info: 'SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv

/-- info: 'SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.pointwiseSecondFundamentalForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry.pointwiseSecondFundamentalForm_symm

end AxiomCheck
