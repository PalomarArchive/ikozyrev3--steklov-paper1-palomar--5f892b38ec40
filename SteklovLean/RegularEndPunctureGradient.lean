module

public import SteklovLean.RegularEndInverseDerivative
public import SteklovLean.PuncturedInverseHarmonic
public import SteklovLean.RegularEndCoordinateHarmonic

@[expose] public section

/-! # The original end constructs a holomorphic gradient across its puncture

One actual chart is constructed from original minimality before any remainder
or extension is chosen. Its literal inverse has a vanishing horizontal
remainder with bounded real differential. The actual harmonic equation then
extends the complex gradient holomorphically to the entire disk.
-/
noncomputable section
open Set Filter Manifold InnerProductSpace Metric
open scoped ContDiff Topology Manifold
namespace SteklovLean.RegularEndPunctureGradient
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndGraph RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndCartesianParametrization RegularEndClosedTail
open RegularEndSmoothParametrization HorizontalConjugateMetric
open ExteriorPunctureChart PuncturedInverseRemainder

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- Original minimal end geometry constructs a genuine global chart and a
holomorphic extension of the actual horizontal remainder gradient. Every
derivative bound and extension is a conclusion, on the entire punctured disk. -/
theorem exists_original_puncture_gradient_of_minimalGraphEquation (D : ExteriorRegularGraphEnd F)
    (hgraphEquation : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ g : ℂ → ℂ,
      (∀ x, e x = coordinateMap u x) ∧ c = (physicalChart D).trans e ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩ (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧ c.target = e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source ∧
      ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (RegularEndHorizontalClosedForm.horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis
          RegularEndHorizontalPeriod.firstHorizontal u x ∧
        0 < metricFactor D.f x ∧ ∀ a d,
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
            metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) ∧
      HarmonicOnNhd e.symm e.target ∧ HarmonicOnNhd (F.toFun ∘ c.symm) c.target ∧
      (∀ y ∈ e.target,
        ‖fderiv ℝ e.symm y‖ ≤ 2 ∧
        ‖fderiv ℝ e.symm y - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
          2 * HorizontalConjugateError.errorConstant D / ‖e.symm y‖ ^ 2) ∧
      0 < targetRadius D ∧ ContinuousAt (Function.update (remainder e) 0 0) 0 ∧
      AnalyticOnNhd ℂ g (ball 0 (targetRadius D)⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < (targetRadius D)⁻¹ →
        baseComplex.symm z⁻¹ ∈ c.target ∧ c.symm (baseComplex.symm z⁻¹) ∈ D.endSet ∧
        baseComplex (frameBase D (c.symm (baseComplex.symm z⁻¹))) = z⁻¹ + remainder e z ∧
        (remainder e z).re = 0 ∧ ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D ∧
        HarmonicAt (fun w ↦ (remainder e w).im) z ∧
        g z = (fderiv ℝ (fun w ↦ (remainder e w).im) z 1 : ℂ) -
          Complex.I * (fderiv ℝ (fun w ↦ (remainder e w).im) z Complex.I : ℂ) := by
  obtain ⟨u, e, heq, hes, het, he, hi, htail, hs, _, hdu, hm, _⟩ :=
    RegularEndGlobalConformalChart.exists_global_conformal_chart_of_minimalGraphEquation D hgraphEquation
  let c := (physicalChart D).trans e
  obtain ⟨_, hci, hcs, hct, hcc, hcci⟩ := exterior_chart D e hs he hi
  change c.source = _ at hcs
  change c.target = e.target at hct
  have hK := valueConstant_nonneg D
  have hC := HorizontalConjugateError.errorConstant_nonneg D
  have hR : 2 ≤ derivativeRadius D := by
    have h := le_max_right (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    change 2 ≤ max (max (2 * D.R) 1) (2 * HorizontalConjugateError.errorConstant D + 2)
    linarith
  have hT : 0 < targetRadius D := by dsimp only [targetRadius]; linarith
  have hfar {x : WithLp 2 (ℝ × ℝ)} (hx : x ∈ e.source) :
      derivativeRadius D < ‖x‖ ∧ 2 * valueConstant D ≤ ‖x‖ ^ 2 := by
    have hh : sourceRadius D < ‖x‖ := by rw [hes] at hx; exact hx.1
    dsimp only [sourceRadius] at hh
    exact ⟨by linarith, by nlinarith [sq_nonneg (‖x‖ - 1)]⟩
  have hder (y : WithLp 2 (ℝ × ℝ)) (hy : y ∈ e.target) :=
    RegularEndInverseDerivative.inverse_bounds D e heq (fun _ hx ↦ (hfar hx).1)
      (fun x hx ↦ hdu ⟨x, hs hx⟩) hi hy
  have hH := (GraphConformalHarmonic.harmonic_inverse_and_height polarCoordinateOrthonormalBasis
    D.f e (D.hf.mono (fun _ hx ↦ (hs hx).1)) he hi (metricFactor D.f)
    (fun x _ ↦ metricFactor_pos D.f x) (fun x hx ↦ (hm x hx).2.2.2)
    (fun x hx ↦ hgraphEquation ⟨x, hs hx⟩)).1
  have hphysical : HarmonicOnNhd (F.toFun ∘ c.symm) c.target :=
    RegularEndCoordinateHarmonic.harmonic_immersion_in_chart_of_minimalGraphEquation D hgraphEquation e hs he hi
      (fun x hx ↦ (hm x hx).2.2.2)
  have htarget {z : ℂ} (hz : z ≠ 0) (hzR : ‖z‖ < (targetRadius D)⁻¹) :
      baseComplex.symm z⁻¹ ∈ e.target := by
    rw [het]
    change targetRadius D < ‖baseComplex.symm z⁻¹‖
    rw [baseComplex.symm.norm_map, norm_inv]
    exact (lt_inv_comm₀ (norm_pos_iff.mpr hz) hT).mp hzR
  have hb {z : ℂ} (hz : z ≠ 0) (hzR : ‖z‖ < (targetRadius D)⁻¹) :
      ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D := by
    have hy := htarget hz hzR
    have hx := e.map_target hy
    exact PuncturedInverseRemainder.bounds e hK hC hz hy
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num))
      (hfar hx).2 (hm _ hx).1 (hder _ hy).2 (zero_lt_one.trans (hs hx).2)
  have hscalar : HarmonicOnNhd (fun w ↦ (remainder e w).im) (ball 0 (targetRadius D)⁻¹ \ {0}) := by
    intro z hz
    have hzR : ‖z‖ < (targetRadius D)⁻¹ := by simpa only [mem_ball, dist_zero_right] using hz.1
    exact PuncturedInverseHarmonic.harmonic_im e hH hz.2 (htarget hz.2 hzR)
  obtain ⟨g, hg, hgeq⟩ := HarmonicPunctureGradient.exists_gradient_extension (inv_pos.mpr hT) hscalar
    (B := 8 * HorizontalConjugateError.errorConstant D) (by
      intro z hz
      have hzR : ‖z‖ < (targetRadius D)⁻¹ := by simpa only [mem_ball, dist_zero_right] using hz.1
      exact (PuncturedInverseHarmonic.norm_fderiv_im_le e (hb hz.2 hzR).2.1).trans (hb hz.2 hzR).2.2)
  have hcontinuous : ContinuousAt (Function.update (remainder e) 0 0) 0 :=
    HarmonicPunctureGradient.continuousAt_update_zero (inv_pos.mpr hT) (B := 2 * valueConstant D) (by
      intro z hz
      exact (hb hz.2 (by simpa only [mem_ball, dist_zero_right] using hz.1)).1)
  refine ⟨u, e, c, g, heq, rfl, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu, hm,
    hH, hphysical, hder, hT, hcontinuous, hg, ?_⟩
  intro z hz hzR
  have hy := htarget hz hzR
  have hcy : baseComplex.symm z⁻¹ ∈ c.target := by rwa [hct]
  have hcp : c.symm (baseComplex.symm z⁻¹) ∈ D.endSet := by
    have hh := c.map_target hcy
    rw [hcs] at hh
    exact hh.1
  have hreading : frameBase D (c.symm (baseComplex.symm z⁻¹)) = e.symm (baseComplex.symm z⁻¹) := by
    rw [hci, cartesianParam_chart D ⟨_, hs (e.map_target hy)⟩, frameBase_chart]
  refine ⟨hcy, hcp, ?_, PuncturedInverseHarmonic.re_eq_zero e heq hy,
    (hb hz hzR).1, (hb hz hzR).2.1, (hb hz hzR).2.2,
    PuncturedInverseHarmonic.harmonic_im e hH hz hy, ?_⟩
  · rw [hreading]
    exact horizontal_eq e z
  · exact hgeq z ⟨by simpa only [mem_ball, dist_zero_right] using hzR, hz⟩


/-- The geometric-minimality formulation of
`exists_original_puncture_gradient_of_minimalGraphEquation`. -/
theorem exists_original_puncture_gradient (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ g : ℂ → ℂ,
      (∀ x, e x = coordinateMap u x) ∧ c = (physicalChart D).trans e ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩ (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧ c.target = e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source ∧
      ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (RegularEndHorizontalClosedForm.horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis
          RegularEndHorizontalPeriod.firstHorizontal u x ∧
        0 < metricFactor D.f x ∧ ∀ a d,
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
            metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) ∧
      HarmonicOnNhd e.symm e.target ∧ HarmonicOnNhd (F.toFun ∘ c.symm) c.target ∧
      (∀ y ∈ e.target,
        ‖fderiv ℝ e.symm y‖ ≤ 2 ∧
        ‖fderiv ℝ e.symm y - ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))‖ ≤
          2 * HorizontalConjugateError.errorConstant D / ‖e.symm y‖ ^ 2) ∧
      0 < targetRadius D ∧ ContinuousAt (Function.update (remainder e) 0 0) 0 ∧
      AnalyticOnNhd ℂ g (ball 0 (targetRadius D)⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < (targetRadius D)⁻¹ →
        baseComplex.symm z⁻¹ ∈ c.target ∧ c.symm (baseComplex.symm z⁻¹) ∈ D.endSet ∧
        baseComplex (frameBase D (c.symm (baseComplex.symm z⁻¹))) = z⁻¹ + remainder e z ∧
        (remainder e z).re = 0 ∧ ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D ∧
        HarmonicAt (fun w ↦ (remainder e w).im) z ∧
        g z = (fderiv ℝ (fun w ↦ (remainder e w).im) z 1 : ℂ) -
          Complex.I * (fderiv ℝ (fun w ↦ (remainder e w).im) z Complex.I : ℂ) := by
  exact exists_original_puncture_gradient_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndPunctureGradient

/-- info: 'SteklovLean.RegularEndPunctureGradient.exists_original_puncture_gradient_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureGradient.exists_original_puncture_gradient_of_minimalGraphEquation

/-- info: 'SteklovLean.RegularEndPunctureGradient.exists_original_puncture_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPunctureGradient.exists_original_puncture_gradient
