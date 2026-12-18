module

public import SteklovLean.BoundaryWeakScalarClasses
public import SteklovLean.CoordinateWeakD1

@[expose] public section

/-! # Local classical witnesses for the original weak chart derivatives
C1 regularity is required only on an open part of the original manifold.
The classical derivative supplies an independent local weak witness there;
scalar almost-everywhere equality then determines the weak derivative by
distributional uniqueness. No global smooth representative is presumed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ClassicalWeakChartDerivative
open ClosableManifold WeakDeriv SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The honest interior chart restricted to the specified original open set. -/
def modelDomain (c : M) (S : Set M) : Set E :=
  chartU I c ∩ (extChartAt I c).symm ⁻¹' S

theorem isOpen_modelDomain (c : M) {S : Set M} (hS : IsOpen S) :
    IsOpen (modelDomain I c S) :=
  ((continuousOn_extChartAt_symm c).mono (chartU_subset_target I c)).isOpen_inter_preimage
    (isOpen_chartU I c) hS

/-- Local manifold C1 regularity gives actual C1 chart representatives,
including the repository's unchanged zero extension outside chartU. -/
theorem contDiffAt_chartRep (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) {y : E} (hy : y ∈ modelDomain I c S) :
    ContDiffAt ℝ 1 (chartRep I c f) y := by
  have ht : (extChartAt I c).target ∈ 𝓝 y :=
    mem_of_superset ((isOpen_chartU I c).mem_nhds hy.1) (chartU_subset_target I c)
  have hi : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I c).symm y :=
    (contMDiffWithinAt_extChartAt_symm_target c (chartU_subset_target I c hy.1)).contMDiffAt ht
  have hF := (hf _ hy.2).contMDiffAt (hS.mem_nhds hy.2)
  exact (hF.comp y hi).contDiffAt.congr_of_eventuallyEq (chartRep_eventuallyEq I c f hy.1)

/-- The actual chart derivative reads the actual manifold differential;
the scalar function may be C1 only on the specified open set. -/
theorem fderiv_chartRep_reading (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) {y : E} (hy : y ∈ modelDomain I c S) (v : E) :
    fderiv ℝ (chartRep I c f) y v =
      mvfderiv I f ((extChartAt I c).symm y)
        (SteklovLean.chartFrame I c ((extChartAt I c).symm y) v) := by
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    have ht := (extChartAt I c).map_target (chartU_subset_target I c hy.1)
    rwa [extChartAt_source] at ht
  have hright := (extChartAt I c).right_inv (chartU_subset_target I c hy.1)
  have hF := ((hf _ hy.2).contMDiffAt (hS.mem_nhds hy.2)).mdifferentiableAt (by norm_num)
  rw [fderiv_chartRep I c f hy.1,
    ← fderivWithin_of_mem_nhds (range_mem_nhds_of_mem_chartU I hy.1)]
  simpa only [hright] using ChartDerivComp.fderivWithin_comp_chart_apply I hp hF v

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The true derivative is independently a compact-locally-L2 weak witness.
All local integrability follows from the local C1 source regularity. -/
theorem hasWeakLineDeriv_chartRep (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) (v : E) :
    HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c f)
      (fun y ↦ fderiv ℝ (chartRep I c f) y v) v (modelDomain I c S) := by
  have hc (y : E) (hy : y ∈ modelDomain I c S) := contDiffAt_chartRep I c hS hf hy
  have hval : ContinuousOn (chartRep I c f) (modelDomain I c S) :=
    fun y hy ↦ (hc y hy).continuousAt.continuousWithinAt
  have hder : ContinuousOn (fun y ↦ fderiv ℝ (chartRep I c f) y v) (modelDomain I c S) :=
    fun y hy ↦ ((hc y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      |>.continuousWithinAt
  refine ⟨hasWeakLineDerivAtOn_of_differentiableOn (isOpen_modelDomain I c hS) v
    (fun y hy ↦ (hc y hy).differentiableAt one_ne_zero) hval hder, ?_⟩
  intro K hK hKU
  exact ⟨memLp_restrict_compact_of_continuousOn hK (hval.mono hKU),
    memLp_restrict_compact_of_continuousOn hK (hder.mono hKU)⟩

/-- A weak coefficient of a scalar a.e.-equal to a local C1 representative
is forced to equal that representative's classical derivative a.e. -/
theorem weakCoefficient_eq_fderiv (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) {g q : E → ℝ} (v : E)
    (hw : HasWeakLineDerivAtOnLocallyL2 μ g q v (modelDomain I c S))
    (he : ∀ᵐ y ∂μ, y ∈ modelDomain I c S → g y = chartRep I c f y) :
    ∀ᵐ y ∂μ, y ∈ modelDomain I c S → q y = fderiv ℝ (chartRep I c f) y v :=
  (hw.congr_ae_on he (Eventually.of_forall fun _ _ ↦ rfl)).unique_on
    (isOpen_modelDomain I c hS) (hasWeakLineDeriv_chartRep I μ c hS hf v)

end SteklovLean.ClassicalWeakChartDerivative

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.modelDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.modelDomain

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.isOpen_modelDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.isOpen_modelDomain

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.contDiffAt_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.contDiffAt_chartRep

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.fderiv_chartRep_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.fderiv_chartRep_reading

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.hasWeakLineDeriv_chartRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.hasWeakLineDeriv_chartRep

/-- info: 'SteklovLean.ClassicalWeakChartDerivative.weakCoefficient_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ClassicalWeakChartDerivative.weakCoefficient_eq_fderiv
