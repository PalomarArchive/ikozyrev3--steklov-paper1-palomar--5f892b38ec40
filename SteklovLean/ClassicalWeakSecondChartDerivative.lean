module

public import SteklovLean.ClassicalWeakChartDerivative

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.ClassicalWeakSecondChartDerivative
open ClosableManifold WeakDeriv ClassicalWeakChartDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Local C2 regularity survives the actual chart representative and its zero extension. -/
theorem contDiffAt_chartRep (c : M) {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) {y : E} (hy : y ∈ modelDomain I c S) :
    ContDiffAt ℝ 2 (chartRep I c r) y := by
  have ht : (extChartAt I c).target ∈ 𝓝 y :=
    mem_of_superset ((isOpen_chartU I c).mem_nhds hy.1) (chartU_subset_target I c)
  have hi : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I c).symm y :=
    (contMDiffWithinAt_extChartAt_symm_target c (chartU_subset_target I c hy.1)).contMDiffAt ht
  have hF := (hr _ hy.2).contMDiffAt (hS.mem_nhds hy.2)
  exact (hF.comp y hi).contDiffAt.congr_of_eventuallyEq (chartRep_eventuallyEq I c r hy.1)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Differentiating a genuine local C2 representative gives a second weak witness;
compact-local L2 follows from continuity, without a weighted Sobolev assumption. -/
theorem hasWeakSecond_chartRep (c : M) {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) (v w : E) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c r)
      (fun y ↦ fderiv ℝ (chartRep I c r) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c r) z v) y w)
      v w (modelDomain I c S) := by
  have hfirst := hasWeakLineDeriv_chartRep I μ c hS (hr.of_le (by norm_num)) v
  have hc (y : E) (hy : y ∈ modelDomain I c S) :
      ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (chartRep I c r) z v) y :=
    ((contDiffAt_chartRep I c hS hr hy).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hval : ContinuousOn (fun y ↦ fderiv ℝ (chartRep I c r) y v) (modelDomain I c S) :=
    fun y hy ↦ (hc y hy).continuousAt.continuousWithinAt
  have hder : ContinuousOn
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c r) z v) y w)
      (modelDomain I c S) := fun y hy ↦
    ((hc y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      |>.continuousWithinAt
  refine ⟨⟨hfirst.1, hasWeakLineDerivAtOn_of_differentiableOn
    (isOpen_modelDomain I c hS) w
    (fun y hy ↦ (hc y hy).differentiableAt one_ne_zero) hval hder⟩, ?_⟩
  intro K hK hKU
  exact ⟨(hfirst.2 K hK hKU).1, (hfirst.2 K hK hKU).2,
    SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hder.mono hKU)⟩

/-- The original ordered weak coefficients are forced to be the first and second
classical derivatives on any open subpatch where the scalar has this C2 representative.
Only scalar AE equality is assumed; neither derivative equality is an input. -/
theorem coefficients_eq (c : M) {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) {V : Set E} (hV : IsOpen V)
    (hVS : V ⊆ modelDomain I c S) {f g h : E → ℝ} (v w : E)
    (hw : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w V)
    (he : ∀ᵐ y ∂μ, y ∈ V → f y = chartRep I c r y) :
    (∀ᵐ y ∂μ, y ∈ V → g y = fderiv ℝ (chartRep I c r) y v) ∧
    (∀ᵐ y ∂μ, y ∈ V → h y =
      fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c r) z v) y w) := by
  have hw1 : HasWeakLineDerivAtOnLocallyL2 μ f g v V :=
    ⟨hw.1.1, fun K hK hKV ↦ ⟨(hw.2 K hK hKV).1, (hw.2 K hK hKV).2.1⟩⟩
  have hw2 : HasWeakLineDerivAtOnLocallyL2 μ g h w V :=
    ⟨hw.1.2, fun K hK hKV ↦ ⟨(hw.2 K hK hKV).2.1, (hw.2 K hK hKV).2.2⟩⟩
  have hc := (hasWeakSecond_chartRep I μ c hS hr v w).restrict hVS
  have hc1 : HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c r)
      (fun y ↦ fderiv ℝ (chartRep I c r) y v) v V :=
    ⟨hc.1.1, fun K hK hKV ↦ ⟨(hc.2 K hK hKV).1, (hc.2 K hK hKV).2.1⟩⟩
  have hc2 : HasWeakLineDerivAtOnLocallyL2 μ
      (fun y ↦ fderiv ℝ (chartRep I c r) y v)
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartRep I c r) z v) y w) w V :=
    ⟨hc.1.2, fun K hK hKV ↦ ⟨(hc.2 K hK hKV).2.1, (hc.2 K hK hKV).2.2⟩⟩
  have hg := (hw1.congr_ae_on he (.of_forall fun _ _ ↦ rfl)).unique_on hV hc1
  exact ⟨hg, (hw2.congr_ae_on hg (.of_forall fun _ _ ↦ rfl)).unique_on hV hc2⟩


/-- The second weak/classical identification holds in the physical measure with
any density, on the original chart source. Scalar AE equality is supplied in
physical area; chart transfer and both derivative identifications are proved. -/
theorem physical_coefficients_eq (b : Module.Basis (Fin 2) ℝ E) (c : M)
    {S : Set M} (hS : IsOpen S) {f r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S)
    (he : f =ᵐ[(Pointwise.riemannianMeasure I μ b).restrict S] r)
    {T : Set E} (hT : IsOpen T) {g h : E → ℝ} (v z : E)
    (hw : HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c f) g h v z T)
    (weight : M → ℝ≥0∞) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity weight).restrict
      (extChartAt I c).source, p ∈ S → extChartAt I c p ∈ T →
      g (extChartAt I c p) = fderiv ℝ (chartRep I c r) (extChartAt I c p) v ∧
      h (extChartAt I c p) =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I c r) y v) (extChartAt I c p) z := by
  have hec := BoundaryWeakScalarClasses.ae_chart_of_ae_riemannian I μ b c
    ((ae_restrict_iff' hS.measurableSet).mp he)
  have hscalar : ∀ᵐ y ∂μ, y ∈ T ∩ modelDomain I c S →
      chartRep I c f y = chartRep I c r y := by
    filter_upwards [hec] with y hy hyV
    rw [chartRep_eq_of_mem I c f hyV.2.1, chartRep_eq_of_mem I c r hyV.2.1]
    exact hy (chartU_subset_target I c hyV.2.1) hyV.2.2
  have hc := coefficients_eq I μ c hS hr (hT.inter (isOpen_modelDomain I c hS))
    inter_subset_right v z (hw.restrict inter_subset_left) hscalar
  apply BoundaryWeakUniqueness.ae_weighted_source_of_ae_interior_chart I μ b c weight
  filter_upwards [hc.1, hc.2] with y hy1 hy2 hyU hpS hpT
  have hright := (extChartAt I c).right_inv (chartU_subset_target I c hyU)
  rw [hright] at hpT ⊢
  exact ⟨hy1 ⟨hpT, hyU, hpS⟩, hy2 ⟨hpT, hyU, hpS⟩⟩

end SteklovLean.ClassicalWeakSecondChartDerivative

/-- info: 'SteklovLean.ClassicalWeakSecondChartDerivative.contDiffAt_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakSecondChartDerivative.contDiffAt_chartRep

/-- info: 'SteklovLean.ClassicalWeakSecondChartDerivative.hasWeakSecond_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakSecondChartDerivative.hasWeakSecond_chartRep

/-- info: 'SteklovLean.ClassicalWeakSecondChartDerivative.coefficients_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakSecondChartDerivative.coefficients_eq

/-- info: 'SteklovLean.ClassicalWeakSecondChartDerivative.physical_coefficients_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakSecondChartDerivative.physical_coefficients_eq
