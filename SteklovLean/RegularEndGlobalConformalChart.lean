module

public import SteklovLean.GlobalInverseFromLocal
public import SteklovLean.RegularEndConformalEmbedding
public import SteklovLean.RegularEndSectionMetric

@[expose] public section

/-! # A genuine global C2 conformal chart of the original regular-end tail

Original minimal end geometry constructs a normalized coordinate pair and a
single C2 inverse on a complete exterior target. The source contains an entire
original radial tail. The forward map is literally the constructed pair, with
its actual conformal metric identity and physical C2 reading.
-/
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.RegularEndGlobalConformalChart
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndSmoothParametrization RegularEndClosedTail RegularEndHorizontalClosedForm
open RegularEndGraph RegularEndHorizontalPeriod HorizontalConjugateMetric HorizontalCoordinateError
open RegularEndConjugateAsymptotics RegularEndConformalEmbedding
open ImmersionPullbackMetric RegularEndTangentFrame RegularEndSectionMetric

private theorem coordinate_derivative_equiv {u f : WithLp 2 (ℝ × ℝ) → ℝ}
    {x : WithLp 2 (ℝ × ℝ)} (hu : HasFDerivAt u (horizontalConjugateForm f x) x) :
    ∃ L : WithLp 2 (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ),
      HasFDerivAt (coordinateMap u) (L : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) x := by
  have hj := jacobian_pos hu
  rw [PlanarLocalInverse.jacobian, firstHorizontal.fderiv, hu.fderiv] at hj
  let L := (PlanarLocalInverse.pairEquiv polarCoordinateOrthonormalBasis.toBasis
    firstHorizontal (horizontalConjugateForm f x) (ne_of_gt hj)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  refine ⟨L, ?_⟩
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp x
    (firstHorizontal.hasFDerivAt.prodMk hu)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ rfl))

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
private theorem physical_derivative (D : ExteriorRegularGraphEnd F)
    {u : WithLp 2 (ℝ × ℝ) → ℝ} (x : positiveExteriorBase D.R)
    (hu : HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) (a : WithLp 2 (ℝ × ℝ)) :
    mvfderiv I (coordinateMap u ∘ frameBase D) (D.chart x : M) (tangentFrame D x a) =
      fderiv ℝ (coordinateMap u) x.1 a := by
  obtain ⟨L, hL⟩ := coordinate_derivative_equiv hu
  have hc : DifferentiableAt ℝ (coordinateMap u) (frameBase D (D.chart x : M)) := by
    rw [frameBase_chart]
    exact hL.differentiableAt
  have hframe := congrArg (fun A ↦ A a) (mvfderiv_frameBase_tangentFrame D x)
  change mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x a) = a at hframe
  unfold mvfderiv
  rw [mfderiv_comp (D.chart x : M) hc.mdifferentiableAt
    ((contMDiff_frameBase D).mdifferentiable (by norm_num) _), mfderiv_eq_fderiv]
  change fderiv ℝ (coordinateMap u) (frameBase D (D.chart x : M))
    (mvfderiv I (frameBase D) (D.chart x : M) (tangentFrame D x a)) = _
  rw [frameBase_chart, hframe]

/-- The exact minimal graph equation constructs a global conformal C2 chart
on a whole end tail. -/
theorem exists_global_conformal_chart_of_minimalGraphEquation
    (D : ExteriorRegularGraphEnd F)
    (hgraph : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ, ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
      (∀ x, e x = coordinateMap u x) ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩ (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 (e ∘ frameBase D) D.endSet ∧
      (∀ x : positiveExteriorBase D.R, HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis firstHorizontal u x ∧
        0 < metricFactor D.f x ∧
        ∀ a b : WithLp 2 (ℝ × ℝ),
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x b) =
            metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a b) ∧
      (let g := pullbackContMDiffRiemannianMetric F
       letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
       ∀ (x : positiveExteriorBase D.R) (a b : WithLp 2 (ℝ × ℝ)),
         inner ℝ
           (mvfderiv I (e ∘ frameBase D) (D.chart x : M) (tangentFrame D x a))
           (mvfderiv I (e ∘ frameBase D) (D.chart x : M) (tangentFrame D x b)) =
             metricFactor D.f x.1 * inner ℝ (tangentFrame D x a) (tangentFrame D x b)) := by
  obtain ⟨u, hu, hdu, _, hb, hi, hs⟩ :=
    exists_injective_horizontal_pair_of_minimalGraphEquation D hgraph
  have hK := valueConstant_nonneg D
  have hbase : max (2 * D.R) 1 ≤ sourceRadius D := by
    have h := le_max_left (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    dsimp only [sourceRadius, derivativeRadius]
    linarith
  have htarget : sourceRadius D ≤ targetRadius D := by
    dsimp only [sourceRadius, targetRadius]
    linarith
  have hfar (x : WithLp 2 (ℝ × ℝ)) (hx : sourceRadius D < ‖x‖) :
      max (2 * D.R) 1 < ‖x‖ := hbase.trans_lt hx
  have hpoint (x : WithLp 2 (ℝ × ℝ)) (hx : sourceRadius D < ‖x‖) :
      D.R < ‖x‖ ∧ 1 < ‖x‖ := by
    have h2 := (le_max_left _ _).trans_lt (hfar x hx)
    exact ⟨by linarith [D.hR], (le_max_right _ _).trans_lt (hfar x hx)⟩
  have hC := contDiffOn_coordinateMap hu
  have hCU : ContDiffOn ℝ 2 (coordinateMap u) {x | sourceRadius D < ‖x‖} :=
    hC.mono (fun x hx ↦ hpoint x hx)
  obtain ⟨e, he, hes, het, hce, hci⟩ := GlobalInverseFromLocal.exists_global_inverse
    (isOpen_lt continuous_const continuous_norm) (isOpen_lt continuous_const continuous_norm)
    hCU hi hs (fun x hx ↦ coordinate_derivative_equiv (hdu ⟨x, hpoint x hx⟩))
  have heq : (e : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) = coordinateMap u := funext he
  have htail : {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source := by
    intro x hx
    have hxS : sourceRadius D < ‖x‖ := by change targetRadius D + valueConstant D < ‖x‖ at hx; linarith
    have hval : ‖coordinateMap u x - x‖ ≤ valueConstant D := by
      rw [norm_coordinate_error]
      exact (hb x (hfar x hxS)).1.trans (div_le_self hK (hpoint x hxS).2.le)
    rw [hes]
    refine ⟨hxS, ?_⟩
    change targetRadius D < ‖coordinateMap u x‖
    have hn := norm_sub_norm_le x (coordinateMap u x)
    rw [norm_sub_rev] at hn
    change targetRadius D + valueConstant D < ‖x‖ at hx
    linarith
  have hsource : e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} := by
    rw [hes]
    exact fun x hx ↦ hpoint x hx.1
  have hphys : ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 (e ∘ frameBase D) D.endSet := by
    rw [heq]
    intro p hp
    let x := D.chart.symm ⟨p, hp⟩
    have hx : (D.chart x : M) = p := by simp [x]
    have hframe : frameBase D p = x.1 := by rw [← hx, frameBase_chart]
    have hc : ContDiffAt ℝ 2 (coordinateMap u) (frameBase D p) := by
      rw [hframe]
      exact hC.contDiffAt ((isOpen_positiveExteriorBase_set D.R).mem_nhds x.2)
    exact (hc.contMDiffAt.comp p (contMDiff_frameBase D p)).contMDiffWithinAt
  refine ⟨u, e, he, hes, het, hce, hci, htail, hsource, hphys, hdu, ?_, ?_⟩
  · intro x hx
    have hxS : sourceRadius D < ‖x‖ := by rw [hes] at hx; exact hx.1
    refine ⟨?_, jacobian_pos (hdu ⟨x, hsource hx⟩), metricFactor_pos D.f x, ?_⟩
    · rw [he, norm_coordinate_error]
      exact (hb x (hfar x hxS)).1
    · intro a b
      rw [heq]
      exact inner_fderiv_coordinateMap (hdu ⟨x, hsource hx⟩) a b
  · dsimp only
    intro x a b
    rw [heq]
    rw [physical_derivative D x (hdu x), physical_derivative D x (hdu x), inner_tangentFrame]
    exact inner_fderiv_coordinateMap (hdu x) a b

/-- A whole original end tail admits a constructed global conformal C2 chart
onto an entire explicit exterior region, with a C2 inverse and exact forward
reading. Neither a global inverse nor its source containing a tail is assumed. -/
theorem exists_global_conformal_chart (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
      (∀ x, e x = coordinateMap u x) ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩
        (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2
        (e ∘ frameBase D) D.endSet ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian
          polarCoordinateOrthonormalBasis.toBasis firstHorizontal u x ∧
        0 < metricFactor D.f x ∧
        ∀ a b : WithLp 2 (ℝ × ℝ),
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x b) =
            metricFactor D.f x *
              graphPullbackMetric (fderiv ℝ D.f x) a b) ∧
      (let g := pullbackContMDiffRiemannianMetric F
       letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
         ⟨g.toRiemannianMetric⟩
       ∀ (x : positiveExteriorBase D.R) (a b : WithLp 2 (ℝ × ℝ)),
         inner ℝ
           (mvfderiv I (e ∘ frameBase D) (D.chart x : M)
             (tangentFrame D x a))
           (mvfderiv I (e ∘ frameBase D) (D.chart x : M)
             (tangentFrame D x b)) =
             metricFactor D.f x.1 *
               inner ℝ (tangentFrame D x a) (tangentFrame D x b)) :=
  exists_global_conformal_chart_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndGlobalConformalChart

/-- info: 'SteklovLean.RegularEndGlobalConformalChart.exists_global_conformal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGlobalConformalChart.exists_global_conformal_chart

/-- info: 'SteklovLean.RegularEndGlobalConformalChart.exists_global_conformal_chart_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGlobalConformalChart.exists_global_conformal_chart_of_minimalGraphEquation
