module

public import SteklovLean.InteriorPhysicalTest
public import SteklovLean.OriginalChartPhysicalIntegration
public import SteklovLean.CompatibleWeakDivergence
public import SteklovLean.CompatibleWeakRepresentativeGradient
public import SteklovLean.ImmersionCovectorEnergy

@[expose] public section

/-! # Interior Green with the original weak Laplacian and physical measure
Compact physical C1 tests supported in an interior chart give the genuine
integration-by-parts identity. Both physical integrabilities are proved.
No boundary condition or alternate completion is introduced.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.InteriorPhysicalGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas ClosableManifold ChartBridge ImmersionPullbackMetric
open ImmersionChartFlux CompatibleWeakFlux CompatibleInteriorCanonicalReadings
open ImmersionFluxDerivatives

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

/-- The coordinate flux paired with the constructed test derivative is the
original weak covector evaluated on the physical gradient, times actual area. -/
theorem energy_eq :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (c : M) (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
      (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f →
      tsupport f ⊆ (extChartAt I c).source ∩ I.interior M →
      ∀ y ∈ (extChartAt I c).target,
        (∑ i, flux I μ b F rho δ hE C c u i y * fderiv ℝ (chartRep I c f) y (b i)) =
          area F b c ((extChartAt I c).symm y) *
            (InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm y)
              (ContGrad.grad I f ((extChartAt I c).symm y)) := by
  intro g instMetric instContinuous c u f hf hfc hfs y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  by_cases hU : y ∈ chartU I c
  · rw [ImmersionCovectorEnergy.covector_grad_eq F b c _ hp]
    simp_rw [InteriorPhysicalTest.derivative_eq I c b hf hU]
    simp only [flux, fluxCoeff, first, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · have hφ := (InteriorPhysicalTest.admissible I c hf hfc hfs).2.2
    have hzero : fderiv ℝ (chartRep I c f) y = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hs ↦ hU (hφ hs))
    have hnot : (extChartAt I c).symm y ∉ tsupport f := by
      intro hs
      have hu := (mem_chartU_iff_isInteriorPoint I c _ (hfs hs).1).mpr (hfs hs).2
      rw [(extChartAt I c).right_inv hy] at hu
      exact hU hu
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hnot, map_zero, mul_zero]
    simp only [hzero, zero_apply, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 500000 in
/-- One representative of each old completed input satisfies physical Green
in every interior chart for every supported compact C1 physical test. -/
theorem completed_green (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      let rm := Pointwise.riemannianMeasure I μ b
      let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
        ∀ (c : M) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f →
          tsupport f ⊆ (extChartAt I c).source ∩ I.interior M →
          Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) rm ∧
          Integrable (fun p ↦ lap p * f p) rm ∧
          (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
            -(∫ p, lap p * f p ∂rm) := by
  intro g instMetric instContinuous x rm lap
  obtain ⟨u, hu, Hdiv⟩ := CompatibleWeakDivergence.completed_divergence
    I μ b F rho δ hE C hrho hpos x
  refine ⟨u, hu, ?_⟩
  intro c f hf hfc hfs
  obtain ⟨hφ, hφc, hφU⟩ := InteriorPhysicalTest.admissible I c hf hfc hfs
  have hi := Hdiv c (chartRep I c f) hφ hφc hφU
  let en : E → ℝ := fun y ↦ ∑ i, flux I μ b F rho δ hE C c u i y *
    fderiv ℝ (chartRep I c f) y (b i)
  let lp : E → ℝ := fun y ↦ area F b c ((extChartAt I c).symm y) *
    lap ((extChartAt I c).symm y) * chartRep I c f y
  have hEn : en =ᵐ[μ.restrict (extChartAt I c).target]
      (fun y ↦ area F b c ((extChartAt I c).symm y) *
        (InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm y)
          (ContGrad.grad I f ((extChartAt I c).symm y))) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    exact energy_eq I μ b F rho δ hE C c u f hf hfc hfs y hy
  have hLp : lp =ᵐ[μ.restrict (extChartAt I c).target]
      (fun y ↦ area F b c ((extChartAt I c).symm y) *
        (lap ((extChartAt I c).symm y) * f ((extChartAt I c).symm y))) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with y hy
    dsimp only [lp]
    rw [InteriorPhysicalTest.read_eq_on_target I c hfs hy, comp_apply, mul_assoc]
  have hE := OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F
    (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p))
  have hL := OriginalChartPhysicalIntegration.integrable_integral_area I c μ b F (fun p ↦ lap p * f p)
  have hEi := hE.1.mpr (hi.1.integrableOn.congr hEn)
  have hLi := hL.1.mpr (hi.2.1.integrableOn.congr hLp)
  have hEZ : ∀ p, p ∉ (chartAt H c).source →
      (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) = 0 := by
    intro p hp
    have hn : p ∉ tsupport f := fun hs ↦ hp (by simpa only [extChartAt_source] using (hfs hs).1)
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hn, map_zero]
  have hLZ : ∀ p, p ∉ (chartAt H c).source → lap p * f p = 0 := by
    intro p hp
    have hz : f p = 0 := image_eq_zero_of_notMem_tsupport (fun hs ↦ hp (by
      simpa only [extChartAt_source] using (hfs hs).1))
    rw [hz, mul_zero]
  have henZ : ∀ y, y ∉ (extChartAt I c).target → en y = 0 := by
    intro y hy
    have hd : fderiv ℝ (chartRep I c f) y = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun hs ↦ hy (hφU hs).1)
    simp only [en, hd, zero_apply, mul_zero, Finset.sum_const_zero]
  have hlpZ : ∀ y, y ∉ (extChartAt I c).target → lp y = 0 := by
    intro y hy
    dsimp only [lp]
    rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hy (hφU hs).1), mul_zero]
  have hEint : (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
      ∫ y, en y ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hEZ).symm.trans
      (hE.2.trans ((integral_congr_ae hEn).symm.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero henZ)))
  have hLint : (∫ p, lap p * f p ∂rm) = ∫ y, lp y ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hLZ).symm.trans
      (hL.2.trans ((integral_congr_ae hLp).symm.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hlpZ)))
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hEi hEZ,
    IntegrableOn.integrable_of_forall_notMem_eq_zero hLi hLZ,
    hEint.trans (hi.2.2.trans (congrArg Neg.neg hLint.symm))⟩

/-- Every original representative of the completed input works, including
the representative selected before the boundary and interior constructions. -/
theorem representative_green (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
      (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x →
      let rm := Pointwise.riemannianMeasure I μ b
      let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
      ∀ (c : M) (f : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I c).source ∩ I.interior M →
        Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) rm ∧
        Integrable (fun p ↦ lap p * f p) rm ∧
        (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
          -(∫ p, lap p * f p ∂rm) := by
  intro g instMetric instContinuous x u hu rm lap c f hf hfc hfs
  obtain ⟨v, hv, H⟩ := completed_green I μ b F rho δ hE C hrho hpos x
  have hi := H c f hf hfc hfs
  have hg := CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq
    I μ b C F rho δ hE hrho.measurable hpos v u (hv.trans hu.symm)
  have he : (fun p ↦ (InvariantWeakW22T.raw I μ b v.1).gradient p (ContGrad.grad I f p)) =ᵐ[rm]
      (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) := by
    filter_upwards [hg] with p hp
    rw [hp]
  exact ⟨hi.1.congr he, hi.2.1, (integral_congr_ae he).symm.trans hi.2.2⟩

end SteklovLean.InteriorPhysicalGreen

/-- info: 'SteklovLean.InteriorPhysicalGreen.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalGreen.energy_eq

/-- info: 'SteklovLean.InteriorPhysicalGreen.completed_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalGreen.completed_green

/-- info: 'SteklovLean.InteriorPhysicalGreen.representative_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalGreen.representative_green
