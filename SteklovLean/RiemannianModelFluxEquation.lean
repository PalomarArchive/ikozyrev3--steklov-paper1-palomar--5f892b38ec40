module

public import SteklovLean.RiemannianBoundaryWeakPoissonTransport
public import SteklovLean.RiemannianWeakFluxL2

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianModelFluxEquation
open RiemannianChartArea RiemannianChartFlux DirichletEnergySeminorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (c : M) [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The intrinsic physical Poisson equation has the literal flux form on the
whole model space for tests compactly supported in the honest chart. -/
theorem equation (ρ : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hweak : ∀ v : Test I (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (fn I (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ ρ p * fn I (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, G p (ContGrad.grad I
          (fn I (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, ρ p * fn I (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b))
    (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ClosableManifold.chartU I c) :
    Integrable (fun z ↦ ∑ i, RiemannianWeakFluxL2.flux I b c G i z *
      fderiv ℝ φ z (b i)) μ ∧
    Integrable (fun z ↦ area I b c ((extChartAt I c).symm z) *
      ρ ((extChartAt I c).symm z) * φ z) μ ∧
    (∫ z, ∑ i, RiemannianWeakFluxL2.flux I b c G i z *
      fderiv ℝ φ z (b i) ∂μ) =
      ∫ z, area I b c ((extChartAt I c).symm z) *
        ρ ((extChartAt I c).symm z) * φ z ∂μ := by
  let U := (extChartAt I c).target
  have hcompact : IsCompact (tsupport φ ∩ range I) := hc.inter_right I.isClosed_range
  have htarget : tsupport φ ∩ range I ⊆ U :=
    fun z hz ↦ ChartBridge.chartU_subset_target'' I c (hs hz.1)
  have hzero : ∀ z ∈ frontier (range I), φ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzs
    have hi : z ∈ interior (range I) := (hs hzs).2
    exact (Set.disjoint_left.1 (disjoint_interior_frontier (s := range I))) hi hz
  obtain ⟨hAi, hBi, he⟩ :=
    RiemannianBoundaryWeakPoissonTransport.coordinate_equation
      I μ b c ρ G Hweak φ hφ.contDiffOn hcompact htarget hzero
  let A := fun z ↦ ∑ i, RiemannianWeakFluxL2.flux I b c G i z *
    fderiv ℝ φ z (b i)
  let B := fun z ↦ area I b c ((extChartAt I c).symm z) *
    ρ ((extChartAt I c).symm z) * φ z
  let Aw := fun z ↦ area I b c ((extChartAt I c).symm z) *
    ∑ i, ∑ j, (chartGram I b c ((extChartAt I c).symm z))⁻¹ i j *
      G ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) (b j)) *
      fderivWithin ℝ φ (range I) z (b i)
  have hderiv (z : E) (hz : z ∈ U) (i : Fin 2) :
      fderivWithin ℝ φ (range I) z (b i) = fderiv ℝ φ z (b i) := by
    by_cases hzs : z ∈ tsupport φ
    · rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hs hzs).2)]
    · have hw := (HasFDerivWithinAt.of_notMem_tsupport ℝ hzs
          (s := range I)).fderivWithin (I.uniqueDiffOn z
            (extChartAt_target_subset_range c hz))
      rw [hw, fderiv_of_notMem_tsupport ℝ hzs]
  have hAeq : A =ᵐ[μ.restrict U] Aw := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target c)] with z hz
    dsimp only [A, Aw]
    rw [RiemannianWeakFluxL2.contraction I b c G z
      (fun i ↦ fderiv ℝ φ z (b i))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hderiv z hz i]
  have hAs : Function.support A ⊆ U := by
    intro z hz
    by_contra hzu
    have hzs : z ∉ tsupport φ := fun h ↦ hzu
      (ChartBridge.chartU_subset_target'' I c (hs h))
    have hd (i : Fin 2) : fderiv ℝ φ z (b i) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ hzs]
      rfl
    exact hz (by simp [A, hd])
  have hBs : Function.support B ⊆ U := by
    intro z hz
    by_contra hzu
    have hzs : z ∉ tsupport φ := fun h ↦ hzu
      (ChartBridge.chartU_subset_target'' I c (hs h))
    exact hz (by simp [B, image_eq_zero_of_notMem_tsupport hzs])
  have hA : Integrable A μ :=
    (integrableOn_iff_integrable_of_support_subset hAs).mp (hAi.congr hAeq.symm)
  have hB : Integrable B μ :=
    (integrableOn_iff_integrable_of_support_subset hBs).mp hBi
  refine ⟨hA, hB, ?_⟩
  have heA : (∫ z in U, A z ∂μ) = ∫ z, A z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz ↦ not_ne_iff.mp (fun hn ↦ hz (hAs hn)))
  have heB : (∫ z in U, B z ∂μ) = ∫ z, B z ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz ↦ not_ne_iff.mp (fun hn ↦ hz (hBs hn)))
  exact heA.symm.trans ((integral_congr_ae hAeq).trans (he.trans heB))

end SteklovLean.RiemannianModelFluxEquation

/-- info: 'SteklovLean.RiemannianModelFluxEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianModelFluxEquation.equation
