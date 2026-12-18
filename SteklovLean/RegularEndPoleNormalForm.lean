module

public import SteklovLean.RegularEndPunctureGradient
public import SteklovLean.PhysicalPunctureChart
public import SteklovLean.AnalyticRemainderExtension

@[expose] public section

/-! # The original physical regular end has a holomorphic pole normal form

Original minimality constructs one genuine physical punctured-disk chart.
Its actual horizontal immersion coordinate has a simple pole of coefficient
one and two holomorphic branches on the whole disk. The literal zero remainder
is real analytic and harmonic across zero, with bounded derivatives of every
order on a smaller disk. Physical radial derivative asymptotics are separate.
-/
noncomputable section
open Set Filter Manifold InnerProductSpace Metric Bundle
open scoped ContDiff Topology Manifold ComplexConjugate
namespace SteklovLean.RegularEndPoleNormalForm
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndGraph RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndClosedTail RegularEndSmoothParametrization
open HorizontalConjugateMetric ExteriorPunctureChart PuncturedInverseRemainder

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The actual physical end admits the normalized pole form on an entire
punctured disk, with both holomorphic branches regular at zero. The chart,
branches and real-analytic extension are all derived from original minimality. -/
theorem exists_original_pole_normal_form_of_minimalGraphEquation (D : ExteriorRegularGraphEnd F)
    (hgraphEquation : RegularEndMinimalHeightTrace.MinimalGraphEquation D) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ p : OpenPartialHomeomorph M ℂ,
    ∃ ψ h₁ h₂ : ℂ → ℂ,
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
      0 < (targetRadius D)⁻¹ ∧ (1 : ℂ) ≠ 0 ∧
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹} ∧
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      ψ 0 = 0 ∧ AnalyticOnNhd ℂ ψ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₁ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₂ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℝ (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      HarmonicOnNhd (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ((targetRadius D)⁻¹ / 2),
        ‖iteratedFDeriv ℝ n (Function.update (remainder e) 0 0) z‖ ≤ C) ∧
      (let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
       ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
         0 < (‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           inner ℝ (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x a))
             (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x b)) =
             ((‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1) *
               inner ℝ (RegularEndTangentFrame.tangentFrame D x a) (RegularEndTangentFrame.tangentFrame D x b)) ∧
      ∀ z ∈ p.target,
        p.symm z ∈ D.endSet ∧
        baseComplex (frameBase D (p.symm z)) = (1 : ℂ) / z + 0 + z * h₁ z + conj (z * h₂ z) ∧
        (remainder e z).re = 0 ∧ (ψ z).re = (remainder e z).im ∧
        remainder e z = z * h₁ z + conj (z * h₂ z) ∧
        ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D := by
  obtain ⟨u, e, c, g, heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu, hm,
    hH, hphysical, _, hT, hcR, hg, hdata⟩ :=
    RegularEndPunctureGradient.exists_original_puncture_gradient_of_minimalGraphEquation D hgraphEquation
  have hmem {z : ℂ} (hz : z ∈ ball 0 (targetRadius D)⁻¹ \ {0}) :
      z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹ :=
    ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
  have hdiff (z : ℂ) (hz : z ∈ ball 0 (targetRadius D)⁻¹ \ {0}) :
      DifferentiableAt ℝ (remainder e) z := (hdata z (hmem hz).1 (hmem hz).2).2.2.2.2.2.1
  have hpure (z : ℂ) (hz : z ∈ ball 0 (targetRadius D)⁻¹ \ {0}) :
      (remainder e z).re = 0 := (hdata z (hmem hz).1 (hmem hz).2).2.2.2.1
  have hgrad (z : ℂ) (hz : z ∈ ball 0 (targetRadius D)⁻¹ \ {0}) :
      g z = (fderiv ℝ (fun w ↦ (remainder e w).im) z 1 : ℂ) -
        Complex.I * (fderiv ℝ (fun w ↦ (remainder e w).im) z Complex.I : ℂ) :=
    (hdata z (hmem hz).1 (hmem hz).2).2.2.2.2.2.2.2.2
  obtain ⟨ψ, h₁, h₂, hψ0, hψa, _, h₁a, h₂a, hform⟩ :=
    HarmonicPoleRemainder.exists_normal_form (inv_pos.mpr hT) hg hdiff hcR hpure hgrad
  have hreg := AnalyticRemainderExtension.regular_zero_extension hψa hψ0 hpure
    (fun z hz ↦ (hform z hz).1)
  obtain ⟨p, hp, hpi, hps, hpt, hpc, hpic⟩ := PhysicalPunctureChart.exists_chart c hT (hct.trans het) hcc hcci
  have hphysicalTail : {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source := by
    intro q hq
    rw [hps, hcs]
    refine ⟨hq.1, htail ?_⟩
    change targetRadius D + valueConstant D < ‖frameBase D q‖
    rw [← frameRadius_eq_norm D q]
    exact hq.2
  have hpfunc : (p : M → ℂ) = punctureMap e ∘ frameBase D := by
    funext q
    rw [hp, hceq]
    rfl
  refine ⟨u, e, c, p, ψ, h₁, h₂, heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu,
    hm, hH, hphysical, inv_pos.mpr hT, one_ne_zero, hp, hpi, hps, hpt, hphysicalTail,
    hpc, hpic, hψ0, hψa, h₁a, h₂a, hreg.1, hreg.2, ?_, ?_, ?_⟩
  · intro n
    exact AnalyticRemainderExtension.exists_derivative_bound hreg.1 (half_lt_self (inv_pos.mpr hT)) n
  · dsimp only
    intro x hx
    have hnorm : 0 < ‖e x.1‖ := by
      have hh := e.map_source hx
      rw [het] at hh
      exact hT.trans hh
    have hde := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num)
    have hcomplex : baseComplex (e x.1) ≠ 0 := by
      apply norm_pos_iff.mp
      rwa [baseComplex.norm_map]
    have hdp : DifferentiableAt ℝ (punctureMap e) x.1 :=
      (baseComplex.toContinuousLinearEquiv.differentiableAt.comp x.1 hde).inv hcomplex
    refine ⟨mul_pos (pow_pos (inv_pos.mpr hnorm) _) (metricFactor_pos D.f x.1), ?_⟩
    intro a b
    rw [hpfunc, PhysicalPunctureChart.derivative_frameBase_composition D _ x hdp,
      PhysicalPunctureChart.derivative_frameBase_composition D _ x hdp,
      ExteriorPunctureChart.inner_fderiv_punctureMap hde (norm_pos_iff.mp hnorm),
      (hm x.1 hx).2.2.2, RegularEndSectionMetric.inner_tangentFrame]
    ring
  · intro z hz
    have hz' : z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹ := by rwa [hpt] at hz
    have hzb : z ∈ ball 0 (targetRadius D)⁻¹ \ {0} :=
      ⟨by simpa only [mem_ball, dist_zero_right] using hz'.2, hz'.1⟩
    obtain ⟨_, hphys, hreading, hpurez, hval, hd, hdbound, _, _⟩ := hdata z hz'.1 hz'.2
    refine ⟨by rw [hpi]; exact hphys, ?_, hpurez, (hform z hzb).1, (hform z hzb).2, hval, hd, hdbound⟩
    rw [hpi, hreading, (hform z hzb).2, one_div, add_zero]
    ring


/-- The geometric-minimality formulation of
`exists_original_pole_normal_form_of_minimalGraphEquation`. -/
theorem exists_original_pole_normal_form (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ p : OpenPartialHomeomorph M ℂ,
    ∃ ψ h₁ h₂ : ℂ → ℂ,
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
      0 < (targetRadius D)⁻¹ ∧ (1 : ℂ) ≠ 0 ∧
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹} ∧
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      ψ 0 = 0 ∧ AnalyticOnNhd ℂ ψ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₁ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₂ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℝ (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      HarmonicOnNhd (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ((targetRadius D)⁻¹ / 2),
        ‖iteratedFDeriv ℝ n (Function.update (remainder e) 0 0) z‖ ≤ C) ∧
      (let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
       ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
         0 < (‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           inner ℝ (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x a))
             (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x b)) =
             ((‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1) *
               inner ℝ (RegularEndTangentFrame.tangentFrame D x a) (RegularEndTangentFrame.tangentFrame D x b)) ∧
      ∀ z ∈ p.target,
        p.symm z ∈ D.endSet ∧
        baseComplex (frameBase D (p.symm z)) = (1 : ℂ) / z + 0 + z * h₁ z + conj (z * h₂ z) ∧
        (remainder e z).re = 0 ∧ (ψ z).re = (remainder e z).im ∧
        remainder e z = z * h₁ z + conj (z * h₂ z) ∧
        ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D := by
  exact exists_original_pole_normal_form_of_minimalGraphEquation D
    (RegularEndMinimalHeightTrace.minimalGraphEquation_of_minimal D hE hminimal)

end SteklovLean.RegularEndPoleNormalForm

/-- info: 'SteklovLean.RegularEndPoleNormalForm.exists_original_pole_normal_form_of_minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPoleNormalForm.exists_original_pole_normal_form_of_minimalGraphEquation

/-- info: 'SteklovLean.RegularEndPoleNormalForm.exists_original_pole_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPoleNormalForm.exists_original_pole_normal_form
