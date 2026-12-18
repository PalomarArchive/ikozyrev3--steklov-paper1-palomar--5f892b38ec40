module

public import SteklovLean.GlobalConnection
public import SteklovLean.TangentContorsion

@[expose] public section

open Bundle Set
open scoped Manifold Topology ContDiff
noncomputable section
namespace SteklovLean.GlobalLeviCandidate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] [IsManifold I ∞ M]

def ofPartition (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    CovariantDerivative I E (fun p : M ↦ TangentSpace I p) :=
  TangentContorsion.tangentMetricTorsionFreeConnection
    (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)

set_option linter.unusedSectionVars false in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
theorem ofPartition_metric (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    TangentContorsion.TangentMetricCompatible (ofPartition I chi hsub hlf hsum) := by
  exact TangentContorsion.tangentMetricTorsionFreeConnection_metric
    (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
theorem ofPartition_torsion_eq_zero (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (ofPartition I chi hsub hlf hsum).torsion = 0 := by
  exact TangentContorsion.tangentMetricTorsionFreeConnection_torsion_eq_zero
    (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
/-- The chart-assembled metric/torsion-free candidate has the Levi--Civita uniqueness property
available in Mathlib: it agrees at a point with every other metric-compatible torsion-free
connection on every section differentiable at that point. This is not literal equality of the
bundled functions on arbitrary nondifferentiable sections, and it supplies no regularity or
paper `W^(2,2)` closure. -/
theorem ofPartition_agree_at
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {x : M} {σ : (x : M) → TangentSpace I x} (hσ : MDiffAt (T% σ) x) :
    ofPartition I chi hsub hlf hsum σ x = cov' σ x := by
  exact TangentContorsion.tangentMetricTorsionFree_agree_at
    (ofPartition I chi hsub hlf hsum) cov'
    (ofPartition_metric I chi hsub hlf hsum) hmetric'
    (ofPartition_torsion_eq_zero I chi hsub hlf hsum) htorsion' hσ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
/-- The chart-assembled metric/torsion-free candidate is `C^0` when the assembled input and both
correction actions meet their displayed regularity obligations. This is a conditional closure:
it does not establish either action obligation. The preceding theorem already gives the exact
section-action Levi--Civita uniqueness available in Mathlib, but no named canonical connection
or paper `W^(2,2)` closure follows. -/
theorem ofPartition_contMDiffCovariantDerivative_zero_of_action (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    (ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0 := by
  exact TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action
    0 (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)
    (GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_zero
      I chi hcont hsub hlf hsum)
    hmetric hcontorsion

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The compiled smooth-frame bridge now discharges the metric-action half of the concrete
order-zero regularity closure.  The contorsion action remains an explicit independent premise;
therefore this is not unconditional regularity, a constructed Levi--Civita connection, or a
Hessian theorem. -/
theorem ofPartition_contMDiffCovariantDerivative_zero_of_contorsion_action (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))) :
    (ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0 := by
  exact ofPartition_contMDiffCovariantDerivative_zero_of_action I chi hcont hsub hlf hsum
    (TangentContorsion.tangentMetricCorrectionActionContMDiff_zero_of_smooth
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)
      (GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_zero
        I chi hcont hsub hlf hsum)) hcontorsion

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The smooth-frame bridges discharge both order-zero correction actions for the concrete
partition candidate.  Thus this supplied chart partition produces a `C⁰` metric-compatible,
torsion-free tangent connection.  This does not promote the connection to `C¹`, construct a
Hessian, or close any Paper 1 `W^(2,2)`, Laplace, or end-regularity obligation. -/
theorem ofPartition_contMDiffCovariantDerivative_zero_of_smooth (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0 := by
  let cov := GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum
  have hcov : cov.ContMDiffCovariantDerivative 0 :=
    GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_zero
      I chi hcont hsub hlf hsum
  have hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0 cov :=
    TangentContorsion.tangentMetricCorrectionActionContMDiff_zero_of_smooth cov hcov
  have hcorrected : (TangentContorsion.tangentMetricCorrection cov).ContMDiffCovariantDerivative 0 :=
    TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_action 0 cov hcov hmetric
  exact ofPartition_contMDiffCovariantDerivative_zero_of_action I chi hcont hsub hlf hsum hmetric
    (TangentContorsion.contorsionActionContMDiff_zero_of_smooth
      (TangentContorsion.tangentMetricCorrection cov) hcorrected)

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- At order `C¹`, the chart-assembled base connection's proved torsion-freeness removes the
three base-torsion coordinate families from the contorsion regularity input.  The remaining six
metric-coordinate families also imply the metric-correction action premise, so no duplicate
action hypothesis is required.  This still does not establish any of those six coordinate
families or the `C⁰` premise needed by the current Gate C trace bridge. -/
theorem ofPartition_contMDiffCovariantDerivative_one_of_local_metric_coordinates
    (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hcoords : ∀ ⦃σ : Π x : M, TangentSpace I x⦄,
      CMDiff[Set.univ] 2 (T% σ) → ∀ x,
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
        (τ : Trivialization E (π E (fun x : M ↦ TangentSpace I x))) (_ : τ.IsLinear ℝ)
        (_ : MemTrivializationAtlas τ) (fb : Module.Basis ι ℝ E) (tb : Module.Basis κ ℝ E),
        x ∈ τ.baseSet ∧ ∀ j,
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (σ y) (RiemannianGradient.frame τ fb i y)
                (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
                (RiemannianGradient.frame τ fb i y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (RiemannianGradient.frame τ fb i y)
                (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y) (σ y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (σ y) (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
                (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)
                (σ y) (RiemannianGradient.frame τ fb i y)) x ∧
          ContMDiffAt I 𝓘(ℝ, ι → ℝ) 1
            (fun y i ↦ (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum).derivMetricTensor
              y (RiemannianGradient.frame τ fb i y) (σ y)
              (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j y)) x) :
    (ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 1 := by
  letI : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 1
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum) := by
    exact @MetricConnection.correctionActionContMDiff_of_local_frame_coordinates
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance inferInstance inferInstance
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum) (by
        intro σ hσ x
        rcases hcoords hσ x with ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, hcoord⟩
        letI : Fintype ι := hι
        letI : DecidableEq ι := hδι
        letI : Fintype κ := hκ
        letI : DecidableEq κ := hδκ
        letI : τ.IsLinear ℝ := hτlin
        letI : MemTrivializationAtlas τ := hτatlas
        refine ⟨ι, κ, hι, hδι, hκ, hδκ, τ, hτlin, hτatlas, fb, tb, hx, ?_⟩
        intro j
        exact MetricConnection.contMDiffAt_const_smul_pi ((2 : ℝ)⁻¹) (hcoord j).1)
  apply TangentContorsion.tangentMetricTorsionFreeConnection_contMDiffCovariantDerivative_of_action
    1 (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)
  · exact GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_one
      I chi hcont hsub hlf hsum
  · exact hmetric
  · exact TangentContorsion.contorsionActionContMDiff_tangentMetricCorrection_of_torsion_eq_zero_and_local_metric_coordinates
        (I := I) (by norm_num)
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)
        (GlobalConnection.globalFlatConnectionOfPartition_torsion_eq_zero I chi hsub hlf hsum)
        hcoords

/- The six metric-coordinate families are obtained for the actual partition-assembled C¹
connection from the generic scalar differentiated-metric germ theorem.  The C² bundle hypotheses
are explicit; this closes neither the paper's W²² domain nor any end asymptotic input. -/
set_option maxHeartbeats 1000000 in
theorem ofPartition_contMDiffCovariantDerivative_one_of_smooth
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) :
    (ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 1 := by
  letI : IsManifold I (1 + 1) M := by norm_num; infer_instance
  letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
  letI : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  letI : IsContMDiffRiemannianBundle I (1 + 1) E (fun p : M ↦ TangentSpace I p) := by
    norm_num
    infer_instance
  let cov := GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum
  apply ofPartition_contMDiffCovariantDerivative_one_of_local_metric_coordinates
    I chi hcont hsub hlf hsum
  intro σ hσ x
  let τ := trivializationAt E (TangentSpace I) x
  let fb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let tb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hx : x ∈ τ.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hcov := GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_one
    I chi hcont hsub hlf hsum
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% σ) := by
    rw [← contMDiffOn_univ]
    exact hσ
  refine ⟨Fin (Module.finrank ℝ E), Fin (Module.finrank ℝ E), inferInstance, inferInstance,
    inferInstance, inferInstance, τ, inferInstance, inferInstance, fb, tb, hx, ?_⟩
  intro j
  have htarget : ∀ i, ∃ F : Π y : M, TangentSpace I y,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% F) ∧
        ∀ᶠ y in nhds x, RiemannianGradient.frame τ fb i y = F y := fun i ↦
    RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
      τ fb I hx i
  rcases RiemannianGradient.exists_contMDiff_global_germ_frame_of_mem (n := (∞ : ℕ∞ω))
    (trivializationAt E (TangentSpace I) x) tb I
    (mem_baseSet_trivializationAt E (TangentSpace I) x) j with ⟨T, hT, hTeq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov σ (RiemannianGradient.frame τ fb i) σ F
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j) T x
      hσ' (hF.of_le (by norm_num)) (hT.of_le (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq hTeq)
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j)
        (RiemannianGradient.frame τ fb i) T F σ σ x
      (hT.of_le (by norm_num)) (hF.of_le (by norm_num)) (hσ'.of_le (by norm_num))
      hTeq hFeq (Filter.Eventually.of_forall fun _ ↦ rfl))
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov (RiemannianGradient.frame τ fb i)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j) F T σ σ x
      (hF.of_le (by norm_num)) (hT.of_le (by norm_num)) (hσ'.of_le (by norm_num))
      hFeq hTeq (Filter.Eventually.of_forall fun _ ↦ rfl))
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov σ
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j) σ T
        (RiemannianGradient.frame τ fb i) F x
      hσ' (hT.of_le (by norm_num)) (hF.of_le (by norm_num))
      (Filter.Eventually.of_forall fun _ ↦ rfl) hTeq hFeq)
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j) σ T σ
        (RiemannianGradient.frame τ fb i) F x
      (hT.of_le (by norm_num)) hσ' (hF.of_le (by norm_num))
      hTeq (Filter.Eventually.of_forall fun _ ↦ rfl) hFeq)
  · apply contMDiffAt_pi_space.2
    intro i
    rcases htarget i with ⟨F, hF, hFeq⟩
    simpa only [cov] using (@MetricConnection.contMDiffAt_derivMetricTensor_apply_of_eventuallyEq
      E inferInstance inferInstance H inferInstance I M inferInstance inferInstance
      E inferInstance inferInstance (fun x ↦ TangentSpace I x) inferInstance
      (fun x ↦ Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x)
      (fun x ↦ Bundle.instInnerProductSpaceReal x) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      1 inferInstance cov hcov (RiemannianGradient.frame τ fb i) σ F σ
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I) x) tb j) T x
      (hF.of_le (by norm_num)) hσ' (hT.of_le (by norm_num))
      hFeq (Filter.Eventually.of_forall fun _ ↦ rfl) hTeq)

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A smooth finite-dimensional Riemannian manifold admits a concrete metric-compatible,
torsion-free tangent connection with `C¹` section-action regularity.  The same construction is
unique on differentiable tangent sections among all metric-compatible torsion-free connections.
This is the strongest abstract Levi--Civita existence/uniqueness bridge available from the
current section-action API; it still does not identify the connection with the paper's induced
surface geometry or construct its weighted `W^(2,2)_delta` completion. -/
theorem exists_metricCompatible_torsionFree_connection_of_smooth
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I] :
    ∃ cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p),
      cov.ContMDiffCovariantDerivative 1 ∧
      TangentContorsion.TangentMetricCompatible cov ∧
      cov.torsion = 0 ∧
      ∀ (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)),
        TangentContorsion.TangentMetricCompatible cov' →
        cov'.torsion = 0 →
        ∀ {x : M} {σ : (x : M) → TangentSpace I x},
          MDiffAt (T% σ) x → cov σ x = cov' σ x := by
  obtain ⟨chi, hcont, hnonneg, hleone, hsub, hlf, hsum⟩ :=
    PartGlue.exists_chartPartition (M := M) I
  let cov := ofPartition I chi hsub hlf hsum
  refine ⟨cov, ?_, ?_, ?_, ?_⟩
  · exact ofPartition_contMDiffCovariantDerivative_one_of_smooth
      I chi hcont hsub hlf hsum
  · exact ofPartition_metric I chi hsub hlf hsum
  · exact ofPartition_torsion_eq_zero I chi hsub hlf hsum
  · intro cov' hmetric' htorsion' x σ hσ
    exact ofPartition_agree_at I chi hsub hlf hsum cov' hmetric' htorsion' hσ

end SteklovLean.GlobalLeviCandidate

section AxiomCheck

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_metric

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_torsion_eq_zero

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_agree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_agree_at

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_contorsion_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_contorsion_action

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_one_of_local_metric_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_one_of_local_metric_coordinates

/-- info: 'SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_one_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_one_of_smooth

/-- info: 'SteklovLean.GlobalLeviCandidate.exists_metricCompatible_torsionFree_connection_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalLeviCandidate.exists_metricCompatible_torsionFree_connection_of_smooth

end AxiomCheck
