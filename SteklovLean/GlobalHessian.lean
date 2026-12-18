module

public import SteklovLean.GlobalLeviCandidate
public import SteklovLean.CovariantHessian
public import SteklovLean.SecondOrderPre

@[expose] public section

open MeasureTheory Bundle Set
open scoped Manifold Topology ContDiff
noncomputable section
/-!
# Global Hessian candidate from chart data

This module instantiates `CovariantHessian` with the concrete metric-compatible torsion-free
candidate assembled from the chart partition.

## Limitations

The candidate is not yet proved regular or uniquely Levi--Civita; consequently these definitions
do not establish the paper's Hessian, W22 domain, or a bounded Laplacian.
-/

namespace SteklovLean.GlobalHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] [IsManifold I ∞ M]

def hessianOfPartition (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  CovariantHessian.hessian I (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f x

def laplacianOfPartition (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) (f : M → ℝ) (x : M) : ℝ :=
  CovariantHessian.laplacian I (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f x

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/- The chart-assembled C⁰ closure is now consumed by the invariant Hessian section API.  The
   result is still relative to the displayed smooth bundle hypotheses and makes no paper-domain
   or Levi--Civita identification. -/
theorem hessianOfPartition_contMDiff_zero_of_smooth
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    let hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ⟨x, hessianOfPartition I chi hsub hlf hsum f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0 hess := by
  have hcov0 :
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0 := by
    exact GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum
  simpa only [hessianOfPartition] using
    CovariantHessian.hessian_contMDiff_zero I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hcov0
      (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] in
/-- On the differentiable-gradient smooth core, the chart-assembled Hessian agrees pointwise
with every supplied metric-compatible torsion-free tangent connection.  This is an agreement
theorem only: it neither constructs that connection nor proves regularity of the assembled
candidate or a paper `W^{2,2}` realization. -/
theorem hessianOfPartition_eq_hessian_of_metric_torsionFree
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hgrad : MDiffAt (T% (ContGrad.grad I f)) x) :
    hessianOfPartition I chi hsub hlf hsum f x = CovariantHessian.hessian I cov' f x := by
  simpa only [hessianOfPartition, CovariantHessian.hessian] using
      (GlobalLeviCandidate.ofPartition_agree_at I chi hsub hlf hsum cov' hmetric' htorsion' hgrad)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- A `C²` scalar has the same chart-assembled Hessian as every explicitly supplied
metric-compatible torsion-free tangent connection.  This is a smooth-core pointwise
identification; it does not construct the geometric Levi--Civita connection or a paper weak
Hessian. -/
theorem hessianOfPartition_eq_hessian_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    hessianOfPartition I chi hsub hlf hsum f x = CovariantHessian.hessian I cov' f x := by
  exact hessianOfPartition_eq_hessian_of_metric_torsionFree I chi hsub hlf hsum cov'
    hmetric' htorsion' ((ContGrad.contMDiff_grad_of_contMDiff_two I hf x).mdifferentiableAt
      one_ne_zero)

/-- Any two metric-compatible torsion-free tangent connections have the same covariant Hessian
of a `C²` scalar field.  This is the connection-level uniqueness step needed before interpreting
the supplied trace-Hessian as the geometric Levi--Civita Laplacian; it still does not construct
that connection or identify a weighted Sobolev domain. -/
theorem hessian_eq_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (cov cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric : TangentContorsion.TangentMetricCompatible cov)
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion : cov.torsion = 0) (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    CovariantHessian.hessian I cov f x = CovariantHessian.hessian I cov' f x := by
  simpa only [CovariantHessian.hessian] using
    TangentContorsion.tangentMetricTorsionFree_agree_at cov cov' hmetric hmetric'
      htorsion htorsion' ((ContGrad.contMDiff_grad_of_contMDiff_two I hf x).mdifferentiableAt
        one_ne_zero)

/-- The corresponding geometer-sign trace-Hessian is independent of the chosen
metric-compatible torsion-free connection on the `C²` core. -/
theorem laplacian_eq_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (cov cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric : TangentContorsion.TangentMetricCompatible cov)
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion : cov.torsion = 0) (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    CovariantHessian.laplacian I cov f x = CovariantHessian.laplacian I cov' f x := by
  unfold CovariantHessian.laplacian
  rw [hessian_eq_of_metric_torsionFree_of_contMDiff_two I cov cov' hmetric hmetric'
    htorsion htorsion' hf]

/-- The smooth-core Hilbert--Schmidt Hessian density is independent of the supplied
metric-compatible torsion-free tangent connection.  This is the norm-level consequence of
the pointwise Hessian uniqueness theorem; it still does not identify a paper weak Hessian or
prove the paper's weighted `W^{2,2}` domain. -/
theorem hessianHilbertSchmidtNorm_eq_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (hE : Module.finrank ℝ E = 2)
    (cov cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric : TangentContorsion.TangentMetricCompatible cov)
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion : cov.torsion = 0) (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    SecondOrderPre.hessianHilbertSchmidtNorm I hE cov f =
      SecondOrderPre.hessianHilbertSchmidtNorm I hE cov' f := by
  funext x
  unfold SecondOrderPre.hessianHilbertSchmidtNorm
    CovariantHessian.hessianFrameNorm CovariantHessian.hessianFrameSq
  have hess := hessian_eq_of_metric_torsionFree_of_contMDiff_two I cov cov' hmetric hmetric'
    htorsion htorsion' (x := x) hf
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hess]

/-- The corresponding weighted `L²` Hessian term is independent of the supplied connection on
the `C²` core.  The measure and weight remain the explicitly supplied ones, so this theorem is
not a finiteness or paper-Sobolev assertion. -/
theorem hessianHilbertSchmidtTerm_eq_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (cov cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric : TangentContorsion.TangentMetricCompatible cov)
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion : cov.torsion = 0) (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    SecondOrderPre.hessianHilbertSchmidtTerm I μ b rho δ hE cov f =
      SecondOrderPre.hessianHilbertSchmidtTerm I μ b rho δ hE cov' f := by
  unfold SecondOrderPre.hessianHilbertSchmidtTerm
  rw [hessianHilbertSchmidtNorm_eq_of_metric_torsionFree_of_contMDiff_two I hE cov cov'
    hmetric hmetric' htorsion htorsion' hf]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The chart-assembled supplied Hessian vanishes outside the topological support of a scalar
field whenever its metric gradient is differentiable there.  This is the concrete Hessian
locality used by compact smooth-core estimates; it is not a weak Hessian or a Levi--Civita claim. -/
theorem hessianOfPartition_eq_zero_of_notMem_tsupport
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) {f : M → ℝ} {x : M}
    (hgrad : MDiffAt (T% (ContGrad.grad I f)) x) (hx : x ∉ tsupport f) :
    hessianOfPartition I chi hsub hlf hsum f x = 0 := by
  exact CovariantHessian.hessian_eq_zero_of_notMem_tsupport I
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hgrad hx

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compactly supported `C²` scalar has a finite local-frame Hessian slot for the concrete
chart-assembled candidate once the displayed `C²` bundle hypotheses discharge its `C⁰`
connection closure.  This removes separate correction-action premises from this smooth-core
consumer, but it remains a supplied-connection estimate rather than a paper `W^{2,2}` theorem. -/
theorem memLp_hessianFrameNorm_of_contMDiff_two_of_smooth_hasCompactSupport
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) (tsupport f))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.hessianFrameNorm I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f frame) 2
      (MS.mu2 I μ b rho δ) := by
  exact SecondOrderPre.memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) frame
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum)
    hf hfsupp hframe hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compactly supported `C²` scalar gives the concrete chart-assembled candidate a global
invariant Hilbert--Schmidt Hessian `MemLp` slot: compactness supplies a finite cover by tangent
trivialization pieces, while the explicit C² bundle hypotheses supply the candidate's C⁰ closure.
This is a supplied smooth-core carrier only; it does not identify the candidate with
Levi--Civita or construct the paper's completed `W^{2,2}` space. -/
theorem memHessianHilbertSchmidtLp_of_contMDiff_two_of_smooth_hasCompactSupport
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hE : Module.finrank ℝ E = 2)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    SecondOrderPre.MemHessianHilbertSchmidtLp I μ b rho δ
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f := by
  rcases SecondOrderPre.exists_finite_compact_gramSchmidtCover_of_hasCompactSupport I hfsupp with
    ⟨t, K, hK, hKbase, hcover⟩
  exact SecondOrderPre.memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover
    I μ b rho δ (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum)
    (fun i : t ↦ (i.1 : M))
    (fun _ ↦ (Module.finBasis ℝ E).reindex (Fin.castOrderIso hE)) K hK hKbase hcover hE
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum) hf hrho hrhop

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] in
/-- The chart-assembled trace-Hessian agrees on the differentiable-gradient smooth core with
the trace of every supplied metric-compatible torsion-free tangent connection.  It does not
construct a Levi--Civita connection, a completed `W^{2,2}` space, or the paper's bounded map. -/
theorem laplacianOfPartition_eq_laplacian_of_metric_torsionFree
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hgrad : MDiffAt (T% (ContGrad.grad I f)) x) :
    laplacianOfPartition I chi hsub hlf hsum f x = CovariantHessian.laplacian I cov' f x := by
  unfold laplacianOfPartition CovariantHessian.laplacian
  exact congrArg (fun hess : TangentSpace I x →L[ℝ] TangentSpace I x ↦
    LinearMap.trace ℝ (TangentSpace I x) hess.toLinearMap)
      (hessianOfPartition_eq_hessian_of_metric_torsionFree I chi hsub hlf hsum cov'
        hmetric' htorsion' hgrad)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The corresponding smooth-core trace-Laplacian equality holds pointwise for every explicitly
supplied metric-compatible torsion-free connection.  It is only an algebraic identification on
`C²` scalars and does not establish the paper's geometric Laplace--Beltrami operator. -/
theorem laplacianOfPartition_eq_laplacian_of_metric_torsionFree_of_contMDiff_two
    [IsManifold I 2 M]
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    laplacianOfPartition I chi hsub hlf hsum f x = CovariantHessian.laplacian I cov' f x := by
  exact laplacianOfPartition_eq_laplacian_of_metric_torsionFree I chi hsub hlf hsum cov'
    hmetric' htorsion' ((ContGrad.contMDiff_grad_of_contMDiff_two I hf x).mdifferentiableAt
      one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The chart-assembled supplied trace-Hessian vanishes outside the topological support of a
scalar field whose metric gradient is differentiable there. -/
theorem laplacianOfPartition_eq_zero_of_notMem_tsupport
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) {f : M → ℝ} {x : M}
    (hgrad : MDiffAt (T% (ContGrad.grad I f)) x) (hx : x ∉ tsupport f) :
    laplacianOfPartition I chi hsub hlf hsum f x = 0 := by
  exact CovariantHessian.laplacian_eq_zero_of_notMem_tsupport I
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hgrad hx

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [T2Space M] in
theorem laplacianOfPartition_sq_le_two_hilbertSchmidt
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1) (f : M → ℝ) (x : M)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    |laplacianOfPartition I chi hsub hlf hsum f x| ^ 2 ≤
      2 * ∑ i, ‖hessianOfPartition I chi hsub hlf hsum f x (b i)‖ ^ 2 := by
  simpa only [laplacianOfPartition, hessianOfPartition] using
    (CovariantHessian.laplacian_sq_le_two_hilbertSchmidt I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f x b)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] [T2Space M] in
/-- Under the two explicit correction-action obligations, the trace Hessian for the concrete
chart-assembled candidate is continuous whenever the metric gradient is `C¹`.  This remains a
conditional supplied-connection statement, not a construction of the paper's Laplace--Beltrami
operator or its `W^{2,2}` domain. -/
theorem laplacianOfPartition_continuous_of_action (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    Continuous (laplacianOfPartition I chi hsub hlf hsum f) := by
  exact CovariantHessian.laplacian_continuous I
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum)
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion)
    hgrad

set_option linter.unusedSectionVars false in
/-- For the concrete chart-assembled candidate, a `C²` scalar test function supplies the `C¹`
metric-gradient premise required for continuity of the trace expression.  The two correction
action hypotheses remain explicit, so this neither proves unconditional regularity of the
candidate nor identifies it with the paper's Levi--Civita Laplacian. -/
theorem laplacianOfPartition_continuous_of_action_of_contMDiff_two (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    Continuous (laplacianOfPartition I chi hsub hlf hsum f) :=
  laplacianOfPartition_continuous_of_action I chi hcont hsub hlf hsum hmetric hcontorsion
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/- The chart-assembled Hessian inherits every order for which the candidate connection and its
   metric gradient are supplied.  This is a section-level consumer of the generic covariant
   Hessian theorem; it does not manufacture the missing gradient regularity from a Sobolev
   hypothesis or identify the candidate with the paper's Levi--Civita Hessian. -/
theorem hessianOfPartition_contMDiff_of_gradient (n : ℕ∞ω)
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hcov : (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative n)
    {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) (n + 1)
      (T% (ContGrad.grad I f))) :
    let hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ⟨x, hessianOfPartition I chi hsub hlf hsum f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n hess := by
  simpa only [hessianOfPartition] using
    CovariantHessian.hessian_contMDiff I n
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hcov hgrad

/- This is the direct smooth-scalar consumer of the two order-parametrized regularity bridges.
   Hessian order `n` correctly requires scalar order `n + 2`; both the candidate connection and
   the Riemannian metric regularity remain explicit inputs. -/
theorem hessianOfPartition_contMDiff_of_contMDiff_succ (n : ℕ∞ω)
    (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hcov : (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative n)
    [IsManifold I (n + 1 + 1) M]
    [IsContMDiffRiemannianBundle I (n + 1) E (fun p : M ↦ TangentSpace I p)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1 + 1) f) :
    let hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ⟨x, hessianOfPartition I chi hsub hlf hsum f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n hess := by
  exact hessianOfPartition_contMDiff_of_gradient I n chi hsub hlf hsum hcov
    (ContGrad.contMDiff_grad_of_contMDiff_succ I (n := n + 1) hf)

set_option maxHeartbeats 1000000 in
set_option linter.unusedSectionVars false in
/- The smooth chart-partition candidate's proved C¹ connection closure is now consumed by the
   Hessian section API.  This is a regularity result for a C³ smooth core only; it does not
   construct the paper's weak W^(2,2) Hessian or identify a completed Laplace map. -/
theorem hessianOfPartition_contMDiff_one_of_contMDiff_three_of_smooth
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 3 f) :
    let hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ⟨x, hessianOfPartition I chi hsub hlf hsum f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1 hess := by
  letI : IsManifold I (2 + 1) M := by norm_num; infer_instance
  letI : IsManifold I (1 + 1 + 1) M := by norm_num; infer_instance
  letI : IsContMDiffRiemannianBundle I (1 + 1) E
      (fun p : M ↦ TangentSpace I p) := by
    norm_num
    infer_instance
  letI : ContMDiffVectorBundle 2 E (TangentSpace I (M := M)) I :=
    TangentBundle.contMDiffVectorBundle
  exact hessianOfPartition_contMDiff_of_contMDiff_succ I 1 chi hsub hlf hsum
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_one_of_smooth
      I chi hcont hsub hlf hsum) hf

set_option linter.unusedSectionVars false in
/-- For a supplied smooth chart partition, a `C²` scalar has a continuous trace expression for
the concrete `C⁰` metric-compatible torsion-free candidate.  This uses the compiled order-zero
connection closure, but neither defines a `W^(2,2)` domain nor proves a bounded Laplace map. -/
theorem laplacianOfPartition_continuous_of_contMDiff_two_of_smooth (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    Continuous (laplacianOfPartition I chi hsub hlf hsum f) := by
  exact CovariantHessian.laplacian_continuous I
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum)
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum)
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/-- On a compact set, the concrete candidate trace has the exact shifted paper-weighted `L²`
slot once both correction actions are supplied as `C⁰`, the metric gradient is `C¹`, and the
weight is continuous and positive.  This is only a compact-restricted target-slot bridge; it
neither produces a global finite Hessian slot nor defines paper `W^{2,2}`. -/
theorem memLp_laplacianOfPartition_restrict_compact_of_action
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      ((MS.mu0 I μ b rho (δ + 2)).restrict K) := by
  change MemLp
    (CovariantHessian.laplacian I (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
    ((MS.mu0 I μ b rho (δ + 2)).restrict K)
  exact SecondOrderPre.memLp_laplacian_restrict_compact_of_continuous I μ b rho δ
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hK
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_action
      I chi hcont hsub hlf hsum hmetric hcontorsion)
    hgrad hrho hrhop

/-- A `C²` test scalar has a finite compact-restricted trace slot for the concrete chart
candidate in the exact target measure `μ₀(δ+2)`, provided the two correction actions are `C⁰`.
This is the direct smooth-core specialization of the preceding theorem; it supplies neither a
global finite Hessian norm nor a paper `W^{2,2}` domain. -/
theorem memLp_laplacianOfPartition_restrict_compact_of_action_of_contMDiff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      ((MS.mu0 I μ b rho (δ + 2)).restrict K) :=
  memLp_laplacianOfPartition_restrict_compact_of_action I μ b rho δ chi hcont hsub hlf hsum
    hmetric hcontorsion hK (ContGrad.contMDiff_grad_of_contMDiff_two I hf) hrho hrhop

/-- A compactly supported `C²` test scalar has the exact target `L²` trace slot on its entire
topological support for the concrete chart candidate.  The conclusion is global only over that
compact support (the displayed measure remains restricted to it); it does not assert a finite
unrestricted paper norm or a `W^{2,2}` domain. -/
theorem memLp_laplacianOfPartition_restrict_tsupport_of_action_of_contMDiff_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      ((MS.mu0 I μ b rho (δ + 2)).restrict (tsupport f)) :=
  memLp_laplacianOfPartition_restrict_compact_of_action_of_contMDiff_two I μ b rho δ chi
    hcont hsub hlf hsum hmetric hcontorsion hfsupp hf hrho hrhop

/-- A compactly supported `C²` test scalar has a finite *unrestricted* exact target `L²` trace
slot for the concrete chart candidate.  The proof uses locality to show the trace vanishes off
`tsupport f`; this is a smooth-core finite-norm fact only, not a paper `W^{2,2}` domain or a
claim that the candidate is the paper's Levi--Civita Laplacian. -/
theorem memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    (hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0
      (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum))
    (hcontorsion : TangentContorsion.ContorsionActionContMDiff 0
      (TangentContorsion.tangentMetricCorrection
        (GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum)))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  have hgrad := ContGrad.contMDiff_grad_of_contMDiff_two I hf
  have hzero : ∀ x, x ∉ tsupport f → laplacianOfPartition I chi hsub hlf hsum f x = 0 := by
    intro x hx
    exact laplacianOfPartition_eq_zero_of_notMem_tsupport I chi hsub hlf hsum
      (hgrad.mdifferentiableAt one_ne_zero) hx
  have hindicator : (tsupport f).indicator (laplacianOfPartition I chi hsub hlf hsum f) =
      laplacianOfPartition I chi hsub hlf hsum f := by
    funext x
    by_cases hx : x ∈ tsupport f
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [← hindicator]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet.nullMeasurableSet).2
    (memLp_laplacianOfPartition_restrict_tsupport_of_action_of_contMDiff_two I μ b rho δ chi
      hcont hsub hlf hsum hmetric hcontorsion hf hfsupp hrho hrhop)

set_option linter.unusedSectionVars false in
/-- A smooth chart partition supplies both correction-action regularity through the proved
smooth-frame construction, so a compactly supported `C²` scalar has the same unrestricted target
slot for the concrete metric-compatible torsion-free candidate without action hypotheses.  This
is still a smooth-core trace statement, not the paper's completed `W^(2,2)` Laplace map. -/
theorem memLp_laplacianOfPartition_of_contMDiff_two_of_smooth_hasCompactSupport
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  let cov := GlobalConnection.globalFlatConnectionOfPartition I chi hsub hlf hsum
  have hcov : cov.ContMDiffCovariantDerivative 0 :=
    GlobalConnection.globalFlatConnectionOfPartition_contMDiffCovariantDerivative_zero
      I chi hcont hsub hlf hsum
  have hmetric : TangentContorsion.TangentMetricCorrectionActionContMDiff 0 cov :=
    TangentContorsion.tangentMetricCorrectionActionContMDiff_zero_of_smooth cov hcov
  have hcorrected : (TangentContorsion.tangentMetricCorrection cov).ContMDiffCovariantDerivative 0 :=
    TangentContorsion.tangentMetricCorrection_contMDiffCovariantDerivative_of_action 0 cov hcov hmetric
  exact memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport I μ b rho δ chi
    hcont hsub hlf hsum hmetric
    (TangentContorsion.contorsionActionContMDiff_zero_of_smooth
      (TangentContorsion.tangentMetricCorrection cov) hcorrected)
    hf hfsupp hrho hrhop

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- A compactly supported `C²` scalar supplies both concrete smooth-core slots needed at second
order: the global invariant Hilbert--Schmidt Hessian `MemLp` carrier and the exact shifted
trace-Laplacian `MemLp` carrier.  This package deliberately stops before a bounded map on a
completed paper `W^{2,2}` space or a Levi--Civita identification. -/
theorem exists_smoothCore_hessianHilbertSchmidtLp_and_laplacian
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hE : Module.finrank ℝ E = 2)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    SecondOrderPre.MemHessianHilbertSchmidtLp I μ b rho δ
        (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f ∧
      MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
        (MS.mu0 I μ b rho (δ + 2)) := by
  refine ⟨memHessianHilbertSchmidtLp_of_contMDiff_two_of_smooth_hasCompactSupport
      I μ b rho δ chi hcont hsub hlf hsum hE hf hfsupp hrho hrhop, ?_⟩
  exact memLp_laplacianOfPartition_of_contMDiff_two_of_smooth_hasCompactSupport
    I μ b rho δ chi hcont hsub hlf hsum hf hfsupp hrho hrhop

set_option linter.unusedSectionVars false in
/- A named strong-pre-carrier consumer now exposes the exact shifted trace slot for the concrete
   chart-partition candidate.  Smoothness of the partition supplies the candidate's order-zero
   regularity; the strong datum supplies the invariant Hessian slot and its gradient regularity.
   This remains below the paper W^(2,2) completion and Levi--Civita identification. -/
theorem memLp_laplacianOfPartition_of_strongHilbertSchmidtData_at_shift_two
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ}
    (D : SecondOrderPre.StrongHilbertSchmidtData I μ b rho δ
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  change MemLp (CovariantHessian.laplacian I
    (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
    (MS.mu0 I μ b rho (δ + 2))
  exact SecondOrderPre.StrongHilbertSchmidtData.memLaplacianLp_at_shift_two
    I μ b rho δ (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) D
    (GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum)

/- The abstract invariant Hessian pre-carrier now has a direct chart-assembled trace consumer.
   This is an interface composition theorem: the supplied connection regularity and the
   differentiable-gradient regularity remain explicit, and the result is still not a paper
   `W^(2,2)` map or a Levi--Civita identification. -/
theorem memLp_laplacianOfPartition_of_memHessianHilbertSchmidtLp_at_shift_two
    [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ}
    (hcov : (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum).ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hf : SecondOrderPre.MemHessianHilbertSchmidtLp I μ b rho δ
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
      (MS.mu0 I μ b rho (δ + 2)) := by
  exact SecondOrderPre.memLaplacianLp_of_continuous_memHessianHilbertSchmidtLp_at_shift_two
    I μ b rho δ (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) hf hcov hgrad

/- The same chart-assembled trace operator has the exact seminorm estimate in the paper's shifted
   target measure.  This is a concrete consumer of the invariant Hilbert--Schmidt density; it is
   still a pointwise supplied-connection estimate and does not extend to a completed paper W22
   operator or identify the candidate with Levi--Civita. -/
theorem eLpNorm_laplacianOfPartition_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hE : Module.finrank ℝ E = 2)
    (hm : AEStronglyMeasurable (laplacianOfPartition I chi hsub hlf hsum f)
      (MS.mu0 I μ b rho (δ + 2))) :
    eLpNorm (laplacianOfPartition I chi hsub hlf hsum f) 2
        (MS.mu0 I μ b rho (δ + 2)) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (SecondOrderPre.hessianHilbertSchmidtNorm I hE
          (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
          (MS.mu0 I μ b rho (δ + 2)) := by
  change eLpNorm (CovariantHessian.laplacian I
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
      (MS.mu0 I μ b rho (δ + 2)) ≤
    ENNReal.ofReal (Real.sqrt 2) *
      eLpNorm (SecondOrderPre.hessianHilbertSchmidtNorm I hE
        (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
        (MS.mu0 I μ b rho (δ + 2))
  exact SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two
    I μ b rho δ hE (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f hm

set_option linter.unusedSectionVars false in
/- The strong supplied-connection datum now has one bundled trace consumer: its exact shifted
   `MemLp` slot and the independent dimension-two seminorm estimate are exposed together.  This
   is a smooth/strong-core package only; the two assertions still do not construct the paper
   completion, identify the candidate with Levi--Civita, or populate `Paper1AnalyticInput.lap`. -/
theorem strongHilbertSchmidtData_laplacian_memLp_and_eLpNorm_le_sqrt_two_mul
    [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]
    [ContMDiffVectorBundle 2 E (fun p : M ↦ TangentSpace I p) I]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (chi : M → M → ℝ)
    (hcont : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi i))
    (hsub : ∀ i, tsupport (chi i) ⊆ (chartAt H i).source)
    (hlf : LocallyFinite (fun i ↦ Function.support (chi i)))
    (hsum : ∀ x, ∑ᶠ i, chi i x = 1)
    {f : M → ℝ} (hE : Module.finrank ℝ E = 2)
    (D : SecondOrderPre.StrongHilbertSchmidtData I μ b rho δ
      (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) :
    MemLp (laplacianOfPartition I chi hsub hlf hsum f) 2
        (MS.mu0 I μ b rho (δ + 2)) ∧
      eLpNorm (laplacianOfPartition I chi hsub hlf hsum f) 2
          (MS.mu0 I μ b rho (δ + 2)) ≤
        ENNReal.ofReal (Real.sqrt 2) *
          eLpNorm (SecondOrderPre.hessianHilbertSchmidtNorm I hE
            (GlobalLeviCandidate.ofPartition I chi hsub hlf hsum) f) 2
            (MS.mu0 I μ b rho (δ + 2)) := by
  have hmem := memLp_laplacianOfPartition_of_strongHilbertSchmidtData_at_shift_two
    I μ b rho δ chi hcont hsub hlf hsum D
  refine ⟨hmem, ?_⟩
  exact eLpNorm_laplacianOfPartition_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two
      I μ b rho δ chi hsub hlf hsum hE hmem.aestronglyMeasurable

end SteklovLean.GlobalHessian

section AxiomCheck

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_zero_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_zero_of_smooth

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_of_gradient

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_of_contMDiff_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_of_contMDiff_succ

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_one_of_contMDiff_three_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_contMDiff_one_of_contMDiff_three_of_smooth

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_eq_zero_of_notMem_tsupport

/-- info: 'SteklovLean.GlobalHessian.memLp_hessianFrameNorm_of_contMDiff_two_of_smooth_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_hessianFrameNorm_of_contMDiff_two_of_smooth_hasCompactSupport

/-- info: 'SteklovLean.GlobalHessian.memHessianHilbertSchmidtLp_of_contMDiff_two_of_smooth_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memHessianHilbertSchmidtLp_of_contMDiff_two_of_smooth_hasCompactSupport

/-- info: 'SteklovLean.GlobalHessian.exists_smoothCore_hessianHilbertSchmidtLp_and_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.exists_smoothCore_hessianHilbertSchmidtLp_and_laplacian

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_memHessianHilbertSchmidtLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_memHessianHilbertSchmidtLp_at_shift_two

/-- info: 'SteklovLean.GlobalHessian.eLpNorm_laplacianOfPartition_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.eLpNorm_laplacianOfPartition_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two

/-- info: 'SteklovLean.GlobalHessian.strongHilbertSchmidtData_laplacian_memLp_and_eLpNorm_le_sqrt_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.strongHilbertSchmidtData_laplacian_memLp_and_eLpNorm_le_sqrt_two_mul

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_strongHilbertSchmidtData_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_strongHilbertSchmidtData_at_shift_two

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_eq_hessian_of_metric_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_eq_hessian_of_metric_torsionFree

/-- info: 'SteklovLean.GlobalHessian.hessianOfPartition_eq_hessian_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianOfPartition_eq_hessian_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.hessian_eq_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessian_eq_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.laplacian_eq_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacian_eq_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.hessianHilbertSchmidtNorm_eq_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianHilbertSchmidtNorm_eq_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.hessianHilbertSchmidtTerm_eq_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.hessianHilbertSchmidtTerm_eq_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_eq_laplacian_of_metric_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_eq_laplacian_of_metric_torsionFree

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_eq_laplacian_of_metric_torsionFree_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_eq_laplacian_of_metric_torsionFree_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_eq_zero_of_notMem_tsupport

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_sq_le_two_hilbertSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_sq_le_two_hilbertSchmidt

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_action

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_action_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_action_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_contMDiff_two_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.laplacianOfPartition_continuous_of_contMDiff_two_of_smooth

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_compact_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_compact_of_action

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_compact_of_action_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_compact_of_action_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_tsupport_of_action_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_restrict_tsupport_of_action_of_contMDiff_two

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_action_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_contMDiff_two_of_smooth_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalHessian.memLp_laplacianOfPartition_of_contMDiff_two_of_smooth_hasCompactSupport

end AxiomCheck
