module

public import SteklovLean.CovariantHessian
public import SteklovLean.MeasureFinite
public import SteklovLean.SobolevW12

@[expose] public section

open MeasureTheory Bundle
open scoped Manifold
noncomputable section

/-!
# A deliberately incomplete second-order pre-carrier

This file records the finite Hessian slot needed for the paper's weighted second-order space.
It is deliberately **not** called `W22` and is not made a `Submodule`: for a merely supplied
covariant derivative the package has no theorem that the Hessian operator norm is measurable.
The explicit measurability hypotheses in the closure lemmas are therefore real pending analytic
obligations, not placeholders.
-/

namespace SteklovLean.SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

/-- Finiteness of the supplied covariant Hessian in the paper's `j = 2` weighted L2 slot. -/
def MemHessianLp (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) : Prop :=
  MemLp (CovariantHessian.hessianOpNorm I cov f) 2 (MS.mu2 I μ b rho δ)

/-- The finite Hilbert--Schmidt Hessian slot read in a supplied continuous local two-frame.
For an orthonormal frame this is the paper's pointwise Hessian density.  It is only a local-frame
carrier: no global frame, transition equivalence, or identification with `MemHessianLp` is claimed. -/
def MemHessianFrameLp (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (frame : ∀ x : M, Fin 2 → TangentSpace I x) : Prop :=
  MemLp (CovariantHessian.hessianFrameNorm I cov f frame) 2 (MS.mu2 I μ b rho δ)

/-- The finite Hilbert--Schmidt Hessian slot, stated without committing to a particular
pointwise orthonormal two-frame.  Its frame-independence is proved below, so the existential is
an invariant density carrier rather than an arbitrary choice of coordinates.  It still records
only a supplied-connection strong Hessian slot: it is not a weak or atlas-glued `W^(2,2)` space. -/
def MemHessianHilbertSchmidtLp (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) : Prop :=
  ∃ frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x),
    MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ frame x i)

/-- A Hilbert--Schmidt Hessian slot implies the existing operator-norm slot once the latter's
measurability is supplied explicitly.  The pointwise comparison is genuine finite-dimensional
algebra; the measurable operator-norm premise is intentionally not inferred from a supplied
connection or from a merely pointwise choice of frames. -/
theorem memHessianLp_of_memHessianHilbertSchmidtLp
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hHS : MemHessianHilbertSchmidtLp I μ b rho δ cov f)
    (hmeas : AEStronglyMeasurable (CovariantHessian.hessianOpNorm I cov f)
      (MS.mu2 I μ b rho δ)) :
    MemHessianLp I μ b rho δ cov f := by
  rcases hHS with ⟨frame, hframe⟩
  unfold MemHessianLp
  refine MemLp.of_le hframe hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hop_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov f x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov f x)
  have hframe_nonneg : 0 ≤
      CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x := by
    unfold CovariantHessian.hessianFrameNorm
    exact Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hop_nonneg, Real.norm_of_nonneg hframe_nonneg]
  exact CovariantHessian.hessianOpNorm_le_hessianFrameNorm I cov f frame x

/-- At the exact surface dimension, every tangent fibre has a pointwise orthonormal basis indexed
by `Fin 2`.  This is choice fibre-by-fibre, not a continuous local frame and not a tangent-bundle
trivialization; it is sufficient for the pointwise trace estimate and removes an arbitrary basis
parameter from the supplied-connection Laplace bridge. -/
noncomputable def pointwiseOrthonormalBasisFin2 (hE : Module.finrank ℝ E = 2) :
    ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := fun x ↦ by
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  let hfin : Module.finrank ℝ (TangentSpace I x) = 2 :=
    (VectorBundle.finrank_eq ℝ E (TangentSpace I) x).trans hE
  exact (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (Fin.castOrderIso hfin)

/-- The paper's pointwise Hilbert--Schmidt Hessian density in surface dimension, read in the
fibrewise orthonormal basis selected by `pointwiseOrthonormalBasisFin2`.  The basis selection is
not claimed measurable or continuous.  Frame-independence below proves that the resulting scalar
is independent of this selection, but does not itself establish measurability of the scalar. -/
noncomputable def hessianHilbertSchmidtNorm (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : M → ℝ :=
  CovariantHessian.hessianFrameNorm I cov f
    (fun x i ↦ pointwiseOrthonormalBasisFin2 I hE x i)

/-- Extend the continuous Gram--Schmidt basis of one tangent trivialization to a pointwise
orthonormal basis on the whole manifold.  Away from the trivialization base set the extension
uses the existing fibrewise choice basis.  No global continuity or measurability is claimed for
this extension; it is used only when a scalar Hessian is known to vanish off a compact subset of
that base set. -/
noncomputable def gramSchmidtOrthonormalExtension
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2) :
    ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := by
  classical
  intro x
  exact if hx : x ∈ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet then
    RiemannianGradient.gramSchmidtOrthonormalBasisFin2
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb hx
  else pointwiseOrthonormalBasisFin2 I hE x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- On the actual trivialization base set, the extended basis is exactly the local
Gram--Schmidt frame. -/
theorem gramSchmidtOrthonormalExtension_apply_of_mem
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2)
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (i : Fin 2) :
    gramSchmidtOrthonormalExtension I x₀ eb hE x i =
      RiemannianGradient.gramSchmidtFrameFin2
        (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x := by
  rw [gramSchmidtOrthonormalExtension, dite_eq_left hx]
  exact RiemannianGradient.gramSchmidtOrthonormalBasisFin2_apply
    (trivializationAt E (TangentSpace I (M := M)) x₀) eb hx i

/-- A function carrying exactly the already available first-order data and a finite Hessian slot.
This is data, not a weak-Sobolev space and not a completion. -/
structure Data (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : Prop where
  hasDiffGrad : ContGrad.HasDiffGrad I f
  memW12 : Pointwise.MemW12Pointwise I μ b rho δ f
  memHessian : MemHessianLp I μ b rho δ cov f

theorem memHessianLp_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    MemHessianLp I μ b rho δ cov (0 : M → ℝ) := by
  rw [MemHessianLp, CovariantHessian.hessianOpNorm_zero]
  exact MemLp.zero'

/-- The Hessian slot is precisely an L2 slot at shifted weight `delta + 2`. -/
theorem memHessianLp_eq_shift_two (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} :
    MemHessianLp I μ b rho δ cov f ↔
      MemLp (CovariantHessian.hessianOpNorm I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) := by
  rw [MemHessianLp, MS.mu2_eq_mu0_shift_two]

/-- Addition preserves the finite Hessian slot once measurability of the resulting Hessian norm
is supplied.  Deriving that measurability from connection regularity remains open. -/
theorem MemHessianLp.add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : MemHessianLp I μ b rho δ cov f)
    (hg : MemHessianLp I μ b rho δ cov g) (hdf : ContGrad.HasDiffGrad I f)
    (hdg : ContGrad.HasDiffGrad I g)
    (hmeas : AEStronglyMeasurable (CovariantHessian.hessianOpNorm I cov (f + g))
      (MS.mu2 I μ b rho δ)) :
    MemHessianLp I μ b rho δ cov (f + g) := by
  unfold MemHessianLp at hf hg ⊢
  have hsum : MemLp
      (CovariantHessian.hessianOpNorm I cov f + CovariantHessian.hessianOpNorm I cov g)
      2 (MS.mu2 I μ b rho δ) := by
    exact MeasureTheory.MemLp.add hf hg
  refine MemLp.of_le hsum hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hfg_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov (f + g) x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov (f + g) x)
  have hf_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov f x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov f x)
  have hg_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov g x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov g x)
  have hleft : ‖CovariantHessian.hessianOpNorm I cov (f + g) x‖ =
      CovariantHessian.hessianOpNorm I cov (f + g) x := Real.norm_of_nonneg hfg_nonneg
  have hright : ‖(CovariantHessian.hessianOpNorm I cov f +
      CovariantHessian.hessianOpNorm I cov g) x‖ =
      CovariantHessian.hessianOpNorm I cov f x + CovariantHessian.hessianOpNorm I cov g x := by
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg hf_nonneg hg_nonneg)]
  rw [hleft, hright]
  exact CovariantHessian.hessianOpNorm_add_le I cov hdf hdg x

/-- Scalar multiplication preserves the finite Hessian slot once measurability of the resulting
Hessian norm is supplied. -/
theorem MemHessianLp.smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : MemHessianLp I μ b rho δ cov f)
    (hdf : ContGrad.HasDiffGrad I f)
    (hmeas : AEStronglyMeasurable (CovariantHessian.hessianOpNorm I cov (c • f))
      (MS.mu2 I μ b rho δ)) :
    MemHessianLp I μ b rho δ cov (c • f) := by
  refine MemLp.of_le (hf.const_smul c) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖CovariantHessian.hessianOpNorm I cov (c • f) x‖ ≤
    ‖c * CovariantHessian.hessianOpNorm I cov f x‖
  have hcf_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov (c • f) x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov (c • f) x)
  have hf_nonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov f x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov f x)
  have hleft : ‖CovariantHessian.hessianOpNorm I cov (c • f) x‖ =
      CovariantHessian.hessianOpNorm I cov (c • f) x := Real.norm_of_nonneg hcf_nonneg
  have hright : ‖c * CovariantHessian.hessianOpNorm I cov f x‖ =
      |c| * CovariantHessian.hessianOpNorm I cov f x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nonneg]
  rw [hleft, hright]
  exact CovariantHessian.hessianOpNorm_smul_le I cov c hdf x

/-- The explicitly supplied second-order pre-carrier contains the zero function.  This remains
data rather than a `W²,²` space: the global Hessian-norm measurability issue is irrelevant only
for this zero witness. -/
theorem Data.zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Data I μ b rho δ cov (0 : M → ℝ) :=
  ⟨ContGrad.HasDiffGrad.zero I, Pointwise.MemW12Pointwise.zero I μ b δ,
    memHessianLp_zero I μ b rho δ cov⟩

/-- Addition closes the explicitly supplied second-order pre-carrier when the resulting
operator-norm Hessian has the stated measurability.  The premise is retained rather than
pretending that a Hom-bundle norm calculus or a global `W²,²` carrier has been constructed. -/
theorem Data.add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : Data I μ b rho δ cov f) (hg : Data I μ b rho δ cov g)
    (hmeas : AEStronglyMeasurable (CovariantHessian.hessianOpNorm I cov (f + g))
      (MS.mu2 I μ b rho δ)) :
    Data I μ b rho δ cov (f + g) := by
  have hdiff : ContGrad.HasDiffGrad I (f + g) := hf.hasDiffGrad.add I hg.hasDiffGrad
  refine ⟨hdiff, ?_, ?_⟩
  · exact Pointwise.MemW12Pointwise.add I μ b hf.memW12 hg.memW12
      (fun x ↦ hf.hasDiffGrad.1.1 x)
      (fun x ↦ hg.hasDiffGrad.1.1 x)
      (hdiff.1.measurable_dfNorm I).aestronglyMeasurable
  · exact MemHessianLp.add I μ b rho δ cov hf.memHessian hg.memHessian
      hf.hasDiffGrad hg.hasDiffGrad hmeas

/-- Real scalar multiplication closes the explicitly supplied second-order pre-carrier when the
resulting operator-norm Hessian has the stated measurability.  This is not a claim that the
pre-carrier is a completed Sobolev module. -/
theorem Data.smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : Data I μ b rho δ cov f)
    (hmeas : AEStronglyMeasurable (CovariantHessian.hessianOpNorm I cov (c • f))
      (MS.mu2 I μ b rho δ)) :
    Data I μ b rho δ cov (c • f) := by
  refine ⟨hf.hasDiffGrad.const_smul I c, ?_,
    MemHessianLp.smul I μ b rho δ cov c hf.memHessian hf.hasDiffGrad hmeas⟩
  refine ⟨hf.memW12.1.const_smul c, ?_⟩
  have hpt : Pointwise.dfNorm I (c • f) = |c| • Pointwise.dfNorm I f := by
    funext x
    have hcf : (c • f) = fun y ↦ c * f y := rfl
    rw [hcf, MS.dfNorm_smul I c (hf.hasDiffGrad.1.1 x)]
    rfl
  rw [hpt]
  exact hf.memW12.2.const_smul _

/-- The trace-Laplacian lies in the same shifted L2 slot when the Hessian does, provided its
measurability and a pointwise orthonormal basis are supplied.  This is the analytic estimate
behind the desired map to W02 at parameter delta plus two, but does not construct W22. -/
theorem memLaplacianLp (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : MemHessianLp I μ b rho δ cov f)
    (hbasis : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hmeas : AEStronglyMeasurable (CovariantHessian.laplacian I cov f)
      (MS.mu2 I μ b rho δ)) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) := by
  unfold MemHessianLp at hf
  refine MemLp.of_le (hf.const_smul (2 : ℝ)) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖CovariantHessian.laplacian I cov f x‖ ≤
    ‖(2 : ℝ) * CovariantHessian.hessianOpNorm I cov f x‖
  have hnonneg : 0 ≤ CovariantHessian.hessianOpNorm I cov f x := by
    unfold CovariantHessian.hessianOpNorm
    exact norm_nonneg (CovariantHessian.hessian I cov f x)
  have hleft : ‖CovariantHessian.laplacian I cov f x‖ =
      |CovariantHessian.laplacian I cov f x| := Real.norm_eq_abs _
  have hright : ‖(2 : ℝ) * CovariantHessian.hessianOpNorm I cov f x‖ =
      2 * CovariantHessian.hessianOpNorm I cov f x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)]
  rw [hleft, hright]
  exact CovariantHessian.abs_laplacian_le_two_opNorm I cov f x (hbasis x)

/-- The measurability premise in `memLaplacianLp` is automatic for a `C⁰` supplied connection
and a `C¹` metric gradient.  The corresponding premise for the **Hessian operator norm** remains
open: this theorem uses only the scalar trace, whose local coordinate expression is invariant under
conjugation. -/
theorem laplacian_aestronglyMeasurable
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    AEStronglyMeasurable (CovariantHessian.laplacian I cov f) (MS.mu2 I μ b rho δ) :=
  (CovariantHessian.laplacian_continuous I cov hcov hgrad).aestronglyMeasurable

/-- For a `C⁰` supplied connection and a `C¹` metric gradient, the finite Hessian slot implies the
finite shifted L2 Laplacian slot without an extra measurability hypothesis. -/
theorem memLaplacianLp_of_continuous
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : MemHessianLp I μ b rho δ cov f)
    (hbasis : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) :=
  memLaplacianLp I μ b rho δ cov hf hbasis
    (laplacian_aestronglyMeasurable I μ b rho δ cov hcov hgrad)

/-- A continuous local two-frame makes the frame Hilbert--Schmidt density automatically strongly
measurable for every weight measure used by the pre-carrier. -/
theorem hessianFrameNorm_aestronglyMeasurable
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hframe : ∀ i, Continuous (fun x ↦ TotalSpace.mk' E x (frame x i))) :
    AEStronglyMeasurable (CovariantHessian.hessianFrameNorm I cov f frame)
      (MS.mu2 I μ b rho δ) :=
  (CovariantHessian.hessianFrameNorm_continuous I cov hcov hgrad frame hframe).aestronglyMeasurable

/- A continuous scalar density is locally in every finite Lp slot.  The restriction is explicit:
this lemma does not promote local finiteness to global integrability. -/
omit [SecondCountableTopology M] in
set_option linter.style.haveILetI false in
theorem memLp_restrict_compact_of_continuousOn
    {ν : Measure M} [T2Space M] [IsFiniteMeasureOnCompacts ν] {K : Set M} {g : M → ℝ}
    (hK : IsCompact K) (hg : ContinuousOn g K) :
    MemLp g 2 (ν.restrict K) := by
  haveI : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aemeasurable hK.measurableSet).aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ hC x hx)

omit [TopologicalSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- A nonnegative scalar density which vanishes outside a finite measurable cover is globally
`L²` as soon as it is `L²` on every member of that cover.  The proof is by the sum of the
indicators, so overlaps only improve the domination estimate.  This is a measure-theoretic
finite-cover lemma: it supplies no cover, no frame compatibility, and no Sobolev completion. -/
theorem memLp_of_nonneg_of_finite_measurable_cover
    {κ : Type*} [Fintype κ] {ν : Measure M} {g : M → ℝ} {K : κ → Set M}
    (hKmeas : ∀ i, MeasurableSet (K i)) (hnonneg : ∀ x, 0 ≤ g x)
    (hzero : ∀ x, x ∉ ⋃ i, K i → g x = 0)
    (hmem : ∀ i, MemLp g 2 (ν.restrict (K i))) : MemLp g 2 ν := by
  classical
  let U : Set M := ⋃ i, K i
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion hKmeas
  let G : M → ℝ := fun x ↦ ∑ i : κ, (K i).indicator g x
  have hG : MemLp G 2 ν := by
    simpa only [G, Finset.mem_univ, forall_true_left] using
      (memLp_finsetSum (p := 2) (μ := ν) Finset.univ
        (fun i _ ↦ (memLp_indicator_iff_restrict (hKmeas i).nullMeasurableSet).2 (hmem i)))
  have hGnonneg : ∀ x, 0 ≤ G x := by
    intro x
    apply Finset.sum_nonneg
    intro i _
    by_cases hxi : x ∈ K i
    · simpa only [Set.indicator_of_mem hxi] using hnonneg x
    · rw [Set.indicator_of_notMem hxi]
  have hmeasU : AEStronglyMeasurable g (ν.restrict U) := by
    exact AEStronglyMeasurable.iUnion fun i ↦ (hmem i).aestronglyMeasurable
  have hU : MemLp g 2 (ν.restrict U) := by
    refine hG.restrict U |>.of_le hmeasU ?_
    filter_upwards [ae_restrict_mem hUmeas] with x hx
    rw [Real.norm_of_nonneg (hnonneg x), Real.norm_of_nonneg (hGnonneg x)]
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    calc
      g x = (K i).indicator g x := by simp only [Set.indicator_of_mem hxi]
      _ ≤ ∑ j : κ, (K j).indicator g x := by
        exact Finset.single_le_sum (f := fun j : κ ↦ (K j).indicator g x)
          (fun j _ ↦ by
            by_cases hxj : x ∈ K j
            · simpa only [Set.indicator_of_mem hxj] using hnonneg x
            · rw [Set.indicator_of_notMem hxj])
          (Finset.mem_univ i)
      _ = G x := rfl
  have hzeroAE : g =ᵐ[ν.restrict Uᶜ] (0 : M → ℝ) := by
    filter_upwards [ae_restrict_mem hUmeas.compl] with x hx
    apply hzero x
    change x ∉ U
    exact hx
  have hmeasUc : AEStronglyMeasurable g (ν.restrict Uᶜ) :=
    aestronglyMeasurable_zero.congr hzeroAE.symm
  have hUc : MemLp g 2 (ν.restrict Uᶜ) :=
    (MemLp.zero : MemLp (0 : M → ℝ) 2 (ν.restrict Uᶜ)).congr_norm hmeasUc
      (hzeroAE.symm.mono fun x hx ↦ congrArg norm hx)
  simpa only [Set.piecewise_same] using MemLp.piecewise hUmeas.nullMeasurableSet hU hUc

set_option linter.style.haveILetI false in
/-- A `C⁰` supplied connection and a `C¹` metric gradient give a genuinely finite local
`W^{0,2}_{δ+2}` Laplace slot on every compact set.  The conclusion uses the exact target
weight `μ₀(δ + 2)`, but is only a compact-restricted integrability statement: it neither
constructs a global `W^{2,2}_δ` carrier nor identifies the supplied connection with
Levi--Civita. -/
theorem memLp_laplacian_restrict_compact_of_continuous
    [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    {K : Set M} (hK : IsCompact K) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.laplacian I cov f) 2
      ((MS.mu0 I μ b rho (δ + 2)).restrict K) := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho (δ + 2)) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho (δ + 2) hrho hrhop
  exact memLp_restrict_compact_of_continuousOn hK
    (CovariantHessian.laplacian_continuous I cov hcov hgrad).continuousOn

set_option linter.style.haveILetI false in
/-- A `C²` scalar test function supplies the `C¹` metric gradient required by the compact
Laplace bridge when the metric is `C¹`.  Thus every compact set has a genuinely finite target
`L²` slot at the exact shifted weight.  This is still only a restriction-level statement for a
supplied `C⁰` connection: it neither proves global Hessian integrability nor constructs paper
`W^{2,2}_δ` or the Levi--Civita operator. -/
theorem memLp_laplacian_restrict_compact_of_contMDiff_two
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    {K : Set M} (hK : IsCompact K) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.laplacian I cov f) 2
      ((MS.mu0 I μ b rho (δ + 2)).restrict K) :=
  memLp_laplacian_restrict_compact_of_continuous I μ b rho δ cov hK hcov
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf) hrho hrhop

/- The local frame density therefore has a finite restricted weighted L2 slot on every compact
set once the supplied connection and gradient provide its restriction-level continuity. -/
theorem memLp_hessianFrameNorm_restrict_compact_of_continuousOn
    [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    {K : Set M} (hK : IsCompact K) (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) K)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.hessianFrameNorm I cov f frame) 2
      ((MS.mu2 I μ b rho δ).restrict K) :=
  letI : IsFiniteMeasureOnCompacts (MS.mu2 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu2 I μ b rho δ hrho hrhop
  memLp_restrict_compact_of_continuousOn hK
    (CovariantHessian.hessianFrameNorm_continuousOn I cov hcov hgrad frame hframe)

set_option linter.style.haveILetI false in
/-- The same `C²` test core has a finite compact local Hessian-frame density when the supplied
connection is `C⁰` and the chosen frame is continuous on that compact set.  The frame need not
be orthonormal here, so this is deliberately not presented as the paper's globally glued
Hilbert--Schmidt `W^{2,2}` norm. -/
theorem memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    {K : Set M} (hK : IsCompact K) (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) K)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.hessianFrameNorm I cov f frame) 2
      ((MS.mu2 I μ b rho δ).restrict K) :=
  memLp_hessianFrameNorm_restrict_compact_of_continuousOn I μ b rho δ cov hK frame hcov
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf) hframe hrho hrhop

/-- A compactly supported `C²` scalar has a finite unrestricted local-frame Hessian slot when
that frame is continuous on its topological support.  This is not a global frame construction or
the paper's invariant Hilbert--Schmidt `W^{2,2}` norm. -/
theorem memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) (tsupport f))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.hessianFrameNorm I cov f frame) 2 (MS.mu2 I μ b rho δ) := by
  have hgrad := ContGrad.contMDiff_grad_of_contMDiff_two I hf
  have hzero : ∀ x, x ∉ tsupport f → CovariantHessian.hessianFrameNorm I cov f frame x = 0 := by
    intro x hx
    exact CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport I cov frame
      (hgrad.mdifferentiableAt one_ne_zero) hx
  have hindicator : (tsupport f).indicator (CovariantHessian.hessianFrameNorm I cov f frame) =
      CovariantHessian.hessianFrameNorm I cov f frame := by
    funext x
    by_cases hx : x ∈ tsupport f
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [← hindicator]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet.nullMeasurableSet).2
    (memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two I μ b rho δ cov hfsupp frame
      hcov hf hframe hrho hrhop)

/- A fixed tangent-bundle trivialization supplies the concrete local frame used by the compact
restricted bridge.  The model basis is intentionally arbitrary: without a separate
orthonormalization theorem this is a coordinate-frame density, not yet the paper's
Hilbert--Schmidt density. -/
theorem memLp_hessianFrameNorm_restrict_compact_of_trivialization
    [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) {K : Set M} (hK : IsCompact K)
    (hKbase : K ⊆ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp
        (CovariantHessian.hessianFrameNorm I cov f
          (fun x i ↦ RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x))
        2 ((MS.mu2 I μ b rho δ).restrict K) := by
  refine memLp_hessianFrameNorm_restrict_compact_of_continuousOn I μ b rho δ cov hK
    (fun x i ↦ RiemannianGradient.frame
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x) hcov hgrad ?_ hrho hrhop
  intro i
  exact (RiemannianGradient.continuousOn_frame
    (trivializationAt E (TangentSpace I (M := M)) x₀) eb i).mono hKbase

/-- A tangent-bundle trivialization can now be Gram--Schmidt orthonormalized continuously on its
base set.  Thus the compact finite slot below is the actual local Hilbert--Schmidt density, not
merely a coordinate-frame density.  It remains restricted to a compact subset of one chart base
set and asserts neither overlap gluing nor a global `W^{2,2}` carrier. -/
theorem memLp_hessianFrameNorm_restrict_compact_of_gramSchmidtTrivialization
    [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) {K : Set M} (hK : IsCompact K)
    (hKbase : K ⊆ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp
        (CovariantHessian.hessianFrameNorm I cov f
          (fun x i ↦ RiemannianGradient.gramSchmidtFrameFin2
            (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x))
        2 ((MS.mu2 I μ b rho δ).restrict K) := by
  refine memLp_hessianFrameNorm_restrict_compact_of_continuousOn I μ b rho δ cov hK
    (fun x i ↦ RiemannianGradient.gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x) hcov hgrad ?_ hrho hrhop
  intro i
  exact (RiemannianGradient.continuousOn_gramSchmidtFrameFin2
    (trivializationAt E (TangentSpace I (M := M)) x₀) eb i).mono hKbase

set_option linter.style.haveILetI false in
/-- On any compact piece contained in one tangent-trivialization base set, the globally indexed
pointwise Gram--Schmidt extension has a finite Hilbert--Schmidt Hessian slot.  Its continuity is
used only through its equality with the local Gram--Schmidt frame on that piece.  This is the
local finite-cover ingredient; it does not yet glue a cover, produce global integrability from
local pieces, or construct the paper's `W^(2,2)_δ`. -/
theorem memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two_gramSchmidtExtension
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2)
    {K : Set M} (hK : IsCompact K)
    (hKbase : K ⊆ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.hessianFrameNorm I cov f
      (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i)) 2
      ((MS.mu2 I μ b rho δ).restrict K) := by
  let localFrame : ∀ x : M, Fin 2 → TangentSpace I x := fun x i ↦
    RiemannianGradient.gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x
  have hlocal : MemLp (CovariantHessian.hessianFrameNorm I cov f localFrame) 2
      ((MS.mu2 I μ b rho δ).restrict K) := by
    exact memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two I μ b rho δ cov hK
      localFrame hcov hf
      (fun i ↦ (RiemannianGradient.continuousOn_gramSchmidtFrameFin2
        (trivializationAt E (TangentSpace I (M := M)) x₀) eb i).mono hKbase)
      hrho hrhop
  have heq : (CovariantHessian.hessianFrameNorm I cov f
      (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i)) =ᵐ[
      (MS.mu2 I μ b rho δ).restrict K]
      CovariantHessian.hessianFrameNorm I cov f localFrame := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    unfold CovariantHessian.hessianFrameNorm CovariantHessian.hessianFrameSq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    change CovariantHessian.hessian I cov f x
      (gramSchmidtOrthonormalExtension I x₀ eb hE x i) =
      CovariantHessian.hessian I cov f x
        (RiemannianGradient.gramSchmidtFrameFin2
          (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x)
    rw [gramSchmidtOrthonormalExtension_apply_of_mem I x₀ eb hE (hKbase hx) i]
  exact hlocal.congr_norm (hlocal.aestronglyMeasurable.congr heq.symm)
    (heq.symm.mono fun x hx ↦ congrArg norm hx)

set_option linter.style.haveILetI false in
/-- A finite compact cover by tangent-trivialization pieces supplies a global invariant
Hilbert--Schmidt Hessian slot for a `C²` scalar.  On every piece the chosen global pointwise
orthonormal basis is compared to that piece's Gram--Schmidt extension; the finite measurable
cover lemma then glues only the nonnegative scalar density.  The cover, its compactness, and its
base-set placement are explicit hypotheses.  This is still a supplied-connection smooth-core
result, not overlap compatibility of weak representatives, a completed `W^(2,2)_δ`, or a
Levi--Civita construction. -/
theorem memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {κ : Type*} [Fintype κ]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : κ → M) (eb : κ → Module.Basis (Fin 2) ℝ E)
    (K : κ → Set M) (hK : ∀ i, IsCompact (K i))
    (hKbase : ∀ i, K i ⊆
      (trivializationAt E (TangentSpace I (M := M)) (x₀ i)).baseSet)
    (hcover : tsupport f ⊆ ⋃ i, K i) (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov f := by
  let frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    pointwiseOrthonormalBasisFin2 I hE
  refine ⟨frame, ?_⟩
  refine memLp_of_nonneg_of_finite_measurable_cover (κ := κ)
    (ν := MS.mu2 I μ b rho δ)
    (g := CovariantHessian.hessianFrameNorm I cov f (fun x j ↦ frame x j)) (K := K)
    ?_ ?_ ?_ ?_
  · intro i
    exact (hK i).measurableSet
  · intro x
    unfold CovariantHessian.hessianFrameNorm
    exact Real.sqrt_nonneg _
  · intro x hx
    exact CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport I cov
      (fun y i ↦ frame y i)
      ((ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt one_ne_zero)
      (fun hxf ↦ hx (hcover hxf))
  · intro i
    have hlocal : MemLp (CovariantHessian.hessianFrameNorm I cov f
        (fun x j ↦ gramSchmidtOrthonormalExtension I (x₀ i) (eb i) hE x j)) 2
        ((MS.mu2 I μ b rho δ).restrict (K i)) :=
      memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two_gramSchmidtExtension
        I μ b rho δ cov (x₀ i) (eb i) hE (hK i) (hKbase i) hcov hf hrho hrhop
    change MemLp (CovariantHessian.hessianFrameNorm I cov f (fun x j ↦ frame x j)) 2
      ((MS.mu2 I μ b rho δ).restrict (K i))
    rw [CovariantHessian.hessianFrameNorm_eq_of_orthonormalBases I cov f frame
      (fun x ↦ gramSchmidtOrthonormalExtension I (x₀ i) (eb i) hE x)]
    exact hlocal

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- Compact support alone supplies the finite compact tangent-trivialization cover required by
the preceding bridge.  At each support point local compactness shrinks its open tangent base set
to a compact neighbourhood, and compactness of `tsupport f` extracts finitely many such pieces.
This is a topological cover construction only: it does not provide weak-representative overlap
compatibility, a completed Sobolev carrier, or a Levi--Civita connection. -/
theorem exists_finite_compact_gramSchmidtCover_of_hasCompactSupport
    [T2Space M] [IsManifold I 2 M] {f : M → ℝ}
    (hfsupp : HasCompactSupport f) :
    ∃ (t : Finset (tsupport f)) (K : t → Set M),
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆
        (trivializationAt E (TangentSpace I (M := M)) (i.1 : M)).baseSet) ∧
      tsupport f ⊆ ⋃ i, K i := by
  classical
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose K hKcompact hKinterior hKbase using fun x : tsupport f ↦
    exists_compact_between (K := ({(x : M)} : Set M)) (U :=
      (trivializationAt E (TangentSpace I (M := M)) x).baseSet)
      isCompact_singleton
      (trivializationAt E (TangentSpace I (M := M)) x).open_baseSet
      (by
        rintro y rfl
        exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (x : M))
  obtain ⟨t, ht⟩ := hfsupp.isCompact.elim_nhds_subcover'
    (fun x hx ↦ K ⟨x, hx⟩)
    (fun x hx ↦ mem_interior_iff_mem_nhds.mp (hKinterior ⟨x, hx⟩ (by simp)))
  refine ⟨t, fun i ↦ K i.1, ?_, ?_, ?_⟩
  · intro i
    exact hKcompact i.1
  · intro i
    exact hKbase i.1
  · intro x hx
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨y, hyt, hxy⟩
    exact Set.mem_iUnion.mpr ⟨⟨y, hyt⟩, hxy⟩

set_option linter.style.haveILetI false in
/-- The finite compact tangent cover is automatic for a compactly supported `C²` scalar, so its
supplied-connection Hessian has a global invariant Hilbert--Schmidt `L²` slot.  This remains a
smooth-core fact; it neither defines a weak `W^(2,2)_δ` completion nor identifies the supplied
connection with the paper's Levi--Civita connection. -/
theorem memHessianHilbertSchmidtLp_of_contMDiff_two_hasCompactSupport
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov f := by
  obtain ⟨t, K, hK, hKbase, hcover⟩ :=
    exists_finite_compact_gramSchmidtCover_of_hasCompactSupport I hfsupp
  exact memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover
    I μ b rho δ cov (fun i : t ↦ (i.1 : M))
    (fun _ ↦ (Module.finBasis ℝ E).reindex (Fin.castOrderIso hE)) K hK hKbase hcover hE
    hcov hf hrho hrhop

/-- A compactly supported smooth scalar whose support lies in one tangent-trivialization base
set has a finite **global** Hilbert--Schmidt Hessian slot in a pointwise orthonormal frame.  The
frame is the continuous local Gram--Schmidt frame on that base set and an arbitrary pointwise
orthonormal extension away from it.  The two densities agree on the support and both vanish off
it, so no false global-frame continuity is used.  This is a genuine smooth-core finite Hessian
slot relative to the supplied connection, not an atlas-glued `W^(2,2)` construction or a
Levi--Civita result. -/
theorem memHessianFrameLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2)
    (hfsupp : HasCompactSupport f)
    (hbase : tsupport f ⊆ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemHessianFrameLp I μ b rho δ cov f
      (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i) := by
  let localFrame : ∀ x : M, Fin 2 → TangentSpace I x := fun x i ↦
    RiemannianGradient.gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x
  have hlocal : MemLp (CovariantHessian.hessianFrameNorm I cov f localFrame) 2
      (MS.mu2 I μ b rho δ) := by
    refine memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport I μ b rho δ cov
      localFrame hcov hf hfsupp ?_ hrho hrhop
    intro i
    exact (RiemannianGradient.continuousOn_gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x₀) eb i).mono hbase
  have hgrad := ContGrad.contMDiff_grad_of_contMDiff_two I hf
  have heq : CovariantHessian.hessianFrameNorm I cov f
      (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i) =
      CovariantHessian.hessianFrameNorm I cov f localFrame := by
    funext x
    by_cases hx : x ∈ tsupport f
    · unfold CovariantHessian.hessianFrameNorm CovariantHessian.hessianFrameSq
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      change CovariantHessian.hessian I cov f x
        (gramSchmidtOrthonormalExtension I x₀ eb hE x i) =
        CovariantHessian.hessian I cov f x
          (RiemannianGradient.gramSchmidtFrameFin2
            (trivializationAt E (TangentSpace I (M := M)) x₀) eb i x)
      rw [gramSchmidtOrthonormalExtension_apply_of_mem I x₀ eb hE (hbase hx) i]
    · rw [CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport I cov
        (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i)
        (hgrad.mdifferentiableAt one_ne_zero) hx,
        CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport I cov localFrame
          (hgrad.mdifferentiableAt one_ne_zero) hx]
  change MemLp (CovariantHessian.hessianFrameNorm I cov f
    (fun x i ↦ gramSchmidtOrthonormalExtension I x₀ eb hE x i)) 2 (MS.mu2 I μ b rho δ)
  rw [heq]
  exact hlocal

/-- The local finite Hilbert--Schmidt slot is exactly independent of a chosen pointwise
orthonormal two-frame.  This is a pointwise invariance result only: it does not supply a global
frame, local trivializations, or the still-missing overlap/gluing construction for paper W22. -/
theorem memHessianFrameLp_iff_of_orthonormalBases
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (b₁ b₂ : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ b₁ x i) ↔
      MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ b₂ x i) := by
  change MemLp (CovariantHessian.hessianFrameNorm I cov f (fun x i ↦ b₁ x i)) 2
      (MS.mu2 I μ b rho δ) ↔
    MemLp (CovariantHessian.hessianFrameNorm I cov f (fun x i ↦ b₂ x i)) 2
      (MS.mu2 I μ b rho δ)
  rw [CovariantHessian.hessianFrameNorm_eq_of_orthonormalBases I cov f b₁ b₂]

/-- The invariant Hilbert--Schmidt Hessian carrier can be read in any supplied pointwise
orthonormal two-frame.  This removes the accidental frame choice from the weighted `j = 2` slot,
but creates neither a continuous frame nor a global weak-Sobolev construction. -/
theorem memHessianHilbertSchmidtLp_iff_memHessianFrameLp
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov f ↔
      MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ frame x i) := by
  constructor
  · rintro ⟨other, hother⟩
    exact (memHessianFrameLp_iff_of_orthonormalBases I μ b rho δ cov f other frame).mp hother
  · intro hframe
    exact ⟨frame, hframe⟩

/-- The invariant finite Hilbert--Schmidt slot is exactly `L²` membership of the explicit
fibrewise-basis density.  This equivalence removes the existential witness from subsequent
finite-dimensional statements, while retaining the real missing issue: no global measurability
of the chosen basis or a weak `W^(2,2)` completion is supplied. -/
theorem memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov f ↔
      MemLp (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ) := by
  simpa only [MemHessianFrameLp, hessianHilbertSchmidtNorm] using
    (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov f
      (pointwiseOrthonormalBasisFin2 I hE))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The explicit fibrewise-basis density agrees with the density read in every pointwise
orthonormal two-frame.  This is a scalar equality, not a claim that either frame is a measurable
global trivialization. -/
theorem hessianHilbertSchmidtNorm_eq_hessianFrameNorm
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    hessianHilbertSchmidtNorm I hE cov f =
      CovariantHessian.hessianFrameNorm I cov f (fun x i ↦ frame x i) := by
  exact CovariantHessian.hessianFrameNorm_eq_of_orthonormalBases I cov f
    (pointwiseOrthonormalBasisFin2 I hE) frame

/- The dimension-two trace estimate can be read directly against the invariant density.  This
   removes only the presentation-level frame witness; it does not construct a Levi--Civita
   connection or a paper `W^(2,2)` domain. -/
theorem abs_laplacian_le_sqrt_two_hessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) (x : M) :
    |CovariantHessian.laplacian I cov f x| ≤
      Real.sqrt 2 * hessianHilbertSchmidtNorm I hE cov f x := by
  rw [hessianHilbertSchmidtNorm_eq_hessianFrameNorm I hE cov f
    (pointwiseOrthonormalBasisFin2 I hE)]
  exact CovariantHessian.abs_laplacian_le_sqrt_two_hessianFrameNorm I cov f
    (pointwiseOrthonormalBasisFin2 I hE) x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The intrinsic squared Hilbert--Schmidt density satisfies the pointwise parallelogram law on
the exact differentiable-gradient domain.  This is the algebraic Hilbert identity needed before
any honest second-order pre-Hilbert completion can be introduced. -/
theorem hessianHilbertSchmidtNorm_sq_parallelogram
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f g : M → ℝ}
    (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g) (x : M) :
    hessianHilbertSchmidtNorm I hE cov (f + g) x ^ 2 +
        hessianHilbertSchmidtNorm I hE cov (f - g) x ^ 2 =
      2 * hessianHilbertSchmidtNorm I hE cov f x ^ 2 +
        2 * hessianHilbertSchmidtNorm I hE cov g x ^ 2 := by
  let frame : ∀ y : M, Fin 2 → TangentSpace I y :=
    fun y i ↦ pointwiseOrthonormalBasisFin2 I hE y i
  have hnonneg (u : M → ℝ) : ∀ y, 0 ≤ CovariantHessian.hessianFrameSq I cov u frame y := by
    intro y
    unfold CovariantHessian.hessianFrameSq
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  simp only [hessianHilbertSchmidtNorm, CovariantHessian.hessianFrameNorm]
  rw [Real.sq_sqrt (hnonneg (f + g) x), Real.sq_sqrt (hnonneg (f - g) x),
    Real.sq_sqrt (hnonneg f x), Real.sq_sqrt (hnonneg g x)]
  exact CovariantHessian.hessianFrameSq_parallelogram I cov hf hg frame x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The invariant Hilbert--Schmidt density satisfies the triangle inequality on the
differentiable-gradient domain.  This removes the accidental pointwise-frame choice from the
third slot of a future strong second-order graph norm; it does not create a weak or completed
Sobolev space. -/
theorem hessianHilbertSchmidtNorm_add_le
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f g : M → ℝ}
    (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g) (x : M) :
    hessianHilbertSchmidtNorm I hE cov (f + g) x ≤
      hessianHilbertSchmidtNorm I hE cov f x + hessianHilbertSchmidtNorm I hE cov g x := by
  exact CovariantHessian.hessianFrameNorm_add_le I cov hf hg
    (fun y i ↦ pointwiseOrthonormalBasisFin2 I hE y i) x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The invariant Hilbert--Schmidt density is absolutely homogeneous on the
differentiable-gradient domain.  It is a pointwise supplied-connection fact only. -/
theorem hessianHilbertSchmidtNorm_smul
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (x : M) :
    hessianHilbertSchmidtNorm I hE cov (c • f) x =
      |c| * hessianHilbertSchmidtNorm I hE cov f x := by
  exact CovariantHessian.hessianFrameNorm_smul I cov c hf
    (fun y i ↦ pointwiseOrthonormalBasisFin2 I hE y i) x

/-- The exact weighted `L²` size of the invariant Hessian density in the paper's third slot.
It is defined only as a scalar term; the surrounding carrier hypotheses ensure its finiteness
when this term is used in a norm. -/
def hessianHilbertSchmidtTerm (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : ℝ :=
  (eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ)).toReal

theorem hessianHilbertSchmidtTerm_nonneg (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
    0 ≤ hessianHilbertSchmidtTerm I μ b rho δ hE cov f := ENNReal.toReal_nonneg

/-- The third weighted `L²` slot has the Minkowski estimate on the strong differentiable-gradient
carrier.  It uses the invariant pointwise triangle inequality and the actual `MemLp` witnesses;
it does not assert a completed Sobolev norm. -/
theorem hessianHilbertSchmidtTerm_add_le [IsManifold I 2 M]
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f g : M → ℝ}
    (hf : MemHessianHilbertSchmidtLp I μ b rho δ cov f)
    (hg : MemHessianHilbertSchmidtLp I μ b rho δ cov g)
    (hdf : ContGrad.HasDiffGrad I f) (hdg : ContGrad.HasDiffGrad I g)
    (hsum : AEStronglyMeasurable (hessianHilbertSchmidtNorm I hE cov (f + g))
      (MS.mu2 I μ b rho δ)) :
    hessianHilbertSchmidtTerm I μ b rho δ hE cov (f + g) ≤
      hessianHilbertSchmidtTerm I μ b rho δ hE cov f +
        hessianHilbertSchmidtTerm I μ b rho δ hE cov g := by
  have hflp := (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I μ b rho δ hE cov f).mp hf
  have hglp := (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I μ b rho δ hE cov g).mp hg
  have h0 : eLpNorm (hessianHilbertSchmidtNorm I hE cov (f + g)) 2
      (MS.mu2 I μ b rho δ) ≤
      eLpNorm (hessianHilbertSchmidtNorm I hE cov f +
        hessianHilbertSchmidtNorm I hE cov g) 2 (MS.mu2 I μ b rho δ) := by
    apply eLpNorm_mono_real hsum
    intro x
    rw [Real.norm_of_nonneg (by
      unfold hessianHilbertSchmidtNorm CovariantHessian.hessianFrameNorm
      exact Real.sqrt_nonneg _)]
    exact hessianHilbertSchmidtNorm_add_le I hE cov hdf hdg x
  have h1 : eLpNorm (hessianHilbertSchmidtNorm I hE cov f +
      hessianHilbertSchmidtNorm I hE cov g) 2 (MS.mu2 I μ b rho δ) ≤
      eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ) +
        eLpNorm (hessianHilbertSchmidtNorm I hE cov g) 2 (MS.mu2 I μ b rho δ) :=
    eLpNorm_add_le (by norm_num)
  have hne : eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ) +
      eLpNorm (hessianHilbertSchmidtNorm I hE cov g) 2 (MS.mu2 I μ b rho δ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hflp.eLpNorm_ne_top, hglp.eLpNorm_ne_top⟩
  calc
    hessianHilbertSchmidtTerm I μ b rho δ hE cov (f + g) ≤ _ :=
      ENNReal.toReal_mono hne (h0.trans h1)
    _ = hessianHilbertSchmidtTerm I μ b rho δ hE cov f +
        hessianHilbertSchmidtTerm I μ b rho δ hE cov g :=
      ENNReal.toReal_add hflp.eLpNorm_ne_top hglp.eLpNorm_ne_top

/-- The third weighted `L²` slot is absolutely homogeneous on the differentiable-gradient
domain. -/
theorem hessianHilbertSchmidtTerm_smul
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f) :
    hessianHilbertSchmidtTerm I μ b rho δ hE cov (c • f) =
      |c| * hessianHilbertSchmidtTerm I μ b rho δ hE cov f := by
  have hpt : hessianHilbertSchmidtNorm I hE cov (c • f) =
      |c| • hessianHilbertSchmidtNorm I hE cov f := by
    funext x
    rw [hessianHilbertSchmidtNorm_smul I hE cov c hf x]
    rfl
  unfold hessianHilbertSchmidtTerm
  rw [hpt, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs]
  simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- With a `C⁰` supplied connection and `C¹` metric gradient, the explicit invariant
Hilbert--Schmidt density is continuous.  The proof works locally in each tangent trivialization,
compares the fibrewise-choice basis with its continuous Gram--Schmidt frame, and then uses frame
independence.  It proves no global continuous frame and does not identify this strong density
with weak Hessian representatives. -/
theorem hessianHilbertSchmidtNorm_continuous [IsManifold I 2 M]
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    Continuous (hessianHilbertSchmidtNorm I hE cov f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let eb : Module.Basis (Fin 2) ℝ E :=
    (Module.finBasis ℝ E).reindex (Fin.castOrderIso hE)
  let frame : ∀ y : M, Fin 2 → TangentSpace I y := fun y i ↦
    RiemannianGradient.gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x) eb i y
  let frameExt : ∀ y : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I y) :=
    gramSchmidtOrthonormalExtension I x eb hE
  have hframe : ∀ i, ContinuousOn (fun y ↦ TotalSpace.mk' E y (frame y i))
      (trivializationAt E (TangentSpace I (M := M)) x).baseSet := by
    intro i
    exact RiemannianGradient.continuousOn_gramSchmidtFrameFin2
      (trivializationAt E (TangentSpace I (M := M)) x) eb i
  have hcont : ContinuousOn (CovariantHessian.hessianFrameNorm I cov f frame)
      (trivializationAt E (TangentSpace I (M := M)) x).baseSet :=
    CovariantHessian.hessianFrameNorm_continuousOn I cov hcov hgrad frame hframe
  have heq : ∀ y ∈ (trivializationAt E (TangentSpace I (M := M)) x).baseSet,
      hessianHilbertSchmidtNorm I hE cov f y =
        CovariantHessian.hessianFrameNorm I cov f frame y := by
    intro y hy
    calc
      hessianHilbertSchmidtNorm I hE cov f y =
          CovariantHessian.hessianFrameNorm I cov f (fun z i ↦ frameExt z i) y :=
        congrFun (hessianHilbertSchmidtNorm_eq_hessianFrameNorm I hE cov f frameExt) y
      _ = CovariantHessian.hessianFrameNorm I cov f frame y := by
        unfold CovariantHessian.hessianFrameNorm CovariantHessian.hessianFrameSq
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        congr 1
        exact gramSchmidtOrthonormalExtension_apply_of_mem I x eb hE hy i
  have hx : x ∈ (trivializationAt E (TangentSpace I (M := M)) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I (M := M)) x
  refine hcont.continuousAt ((trivializationAt E (TangentSpace I (M := M)) x).open_baseSet.mem_nhds hx)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I (M := M)) x).open_baseSet.mem_nhds hx] with y hy
  exact heq y hy

/-- The explicit invariant density is automatically measurable in every weighted second-order
measure when the supplied connection is `C⁰` and the metric gradient is `C¹`.  This is a
strong-core regularity fact, not a finite-norm or weak-Sobolev conclusion. -/
theorem hessianHilbertSchmidtNorm_aestronglyMeasurable [IsManifold I 2 M]
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    AEStronglyMeasurable (hessianHilbertSchmidtNorm I hE cov f) (MS.mu2 I μ b rho δ) :=
  (hessianHilbertSchmidtNorm_continuous I hE cov hcov hgrad).aestronglyMeasurable

/-- The paper-shaped second-order data package: first-order weighted membership together with
the invariant finite Hilbert--Schmidt Hessian slot.  The Hessian is still that of an explicitly
supplied connection and the package has no weak-derivative closure or atlas gluing theorem, so
this is an invariant pre-carrier rather than paper `W^(2,2)_δ`. -/
structure HilbertSchmidtData (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) : Prop where
  hasDiffGrad : ContGrad.HasDiffGrad I f
  memW12 : Pointwise.MemW12Pointwise I μ b rho δ f
  memHessian : MemHessianHilbertSchmidtLp I μ b rho δ cov f

/-- The invariant Hilbert--Schmidt Hessian slot is closed under addition when the supplied
connection is `C⁰` and the resulting metric gradient is `C¹`.  The latter hypothesis is kept
explicit: this is closure of the strong supplied-connection slot, not a weak atlas-glued
`W^(2,2)` construction. -/
theorem MemHessianHilbertSchmidtLp.add [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) {f g : M → ℝ}
    (hf : MemHessianHilbertSchmidtLp I μ b rho δ cov f)
    (hg : MemHessianHilbertSchmidtLp I μ b rho δ cov g)
    (hdf : ContGrad.HasDiffGrad I f) (hdg : ContGrad.HasDiffGrad I g)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I (f + g)))) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov (f + g) := by
  let frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    pointwiseOrthonormalBasisFin2 I hE
  apply (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov (f + g) frame).mpr
  have hflp := (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov f frame).mp hf
  have hglp := (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov g frame).mp hg
  refine MemLp.of_le (hflp.add hglp) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [← hessianHilbertSchmidtNorm_eq_hessianFrameNorm I hE cov (f + g) frame]
    exact hessianHilbertSchmidtNorm_aestronglyMeasurable I μ b rho δ hE cov hcov hgrad
  · change ‖CovariantHessian.hessianFrameNorm I cov (f + g) (fun y i ↦ frame y i) x‖ ≤
      ‖CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x +
        CovariantHessian.hessianFrameNorm I cov g (fun y i ↦ frame y i) x‖
    have hpos (u : M → ℝ) : 0 ≤ CovariantHessian.hessianFrameNorm I cov u
        (fun y i ↦ frame y i) x := by
      unfold CovariantHessian.hessianFrameNorm
      exact Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (hpos (f + g)),
      Real.norm_of_nonneg (add_nonneg (hpos f) (hpos g))]
    exact CovariantHessian.hessianFrameNorm_add_le I cov hdf hdg (fun y i ↦ frame y i) x

/-- The invariant Hilbert--Schmidt Hessian slot is closed under real scalar multiplication under
the same `C⁰` supplied-connection and `C¹` resulting-gradient hypotheses.  This is not a
boundedness statement for the paper Laplacian or an identification of the connection as
Levi--Civita. -/
theorem MemHessianHilbertSchmidtLp.smul [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (c : ℝ) {f : M → ℝ}
    (hf : MemHessianHilbertSchmidtLp I μ b rho δ cov f)
    (hdf : ContGrad.HasDiffGrad I f)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I (c • f)))) :
    MemHessianHilbertSchmidtLp I μ b rho δ cov (c • f) := by
  let frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    pointwiseOrthonormalBasisFin2 I hE
  apply (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov (c • f) frame).mpr
  have hflp := (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov f frame).mp hf
  refine MemLp.of_le (hflp.const_smul c) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [← hessianHilbertSchmidtNorm_eq_hessianFrameNorm I hE cov (c • f) frame]
    exact hessianHilbertSchmidtNorm_aestronglyMeasurable I μ b rho δ hE cov hcov hgrad
  · change ‖CovariantHessian.hessianFrameNorm I cov (c • f) (fun y i ↦ frame y i) x‖ ≤
      ‖c * CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x‖
    have hpos : 0 ≤ CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x := by
      unfold CovariantHessian.hessianFrameNorm
      exact Real.sqrt_nonneg _
    rw [CovariantHessian.hessianFrameNorm_smul I cov c hdf (fun y i ↦ frame y i) x,
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg c) hpos), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hpos]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The `C¹` metric-gradient condition used by the strong Hessian slot is closed under addition.
This is section calculus for the tangent bundle; it does not identify a supplied connection with
the Levi--Civita connection. -/
theorem grad_contMDiff_add_of_hasDiffGrad [IsManifold I 2 M] {f g : M → ℝ}
    (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g)
    (hgf : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (hgg : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I g))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I (f + g))) := by
  have hgrad : ContGrad.grad I (f + g) = ContGrad.grad I f + ContGrad.grad I g := by
    funext x
    exact ContGrad.grad_add I hf.1.mdifferentiable hg.1.mdifferentiable x
  rw [hgrad]
  exact hgf.add_section hgg

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
/-- The same `C¹` metric-gradient condition is closed under real scalar multiplication. -/
theorem grad_contMDiff_smul_of_hasDiffGrad [IsManifold I 2 M] (c : ℝ) {f : M → ℝ}
    (hf : ContGrad.HasDiffGrad I f)
    (hgf : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I (c • f))) := by
  have hgrad : ContGrad.grad I (c • f) = c • ContGrad.grad I f := by
    funext x
    exact ContGrad.grad_smul I c hf.1.mdifferentiable x
  rw [hgrad]
  exact hgf.const_smul_section

/-- A linear strong pre-carrier: weighted first-order data, finite invariant Hessian `L²` slot,
and the explicit `C¹` metric-gradient regularity that makes its density measurable. It is not a
weak, atlas-glued, completed, or Levi--Civita `W^(2,2)` space. -/
structure StrongHilbertSchmidtData [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) : Prop where
  data : HilbertSchmidtData I μ b rho δ cov f
  grad_contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))

/-- The strong supplied-connection pre-carrier contains zero. -/
theorem StrongHilbertSchmidtData.zero [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) :
    StrongHilbertSchmidtData I μ b rho δ cov (0 : M → ℝ) := by
  let frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    pointwiseOrthonormalBasisFin2 I hE
  have hslot : MemHessianHilbertSchmidtLp I μ b rho δ cov (0 : M → ℝ) := by
    apply (memHessianHilbertSchmidtLp_iff_memHessianFrameLp I μ b rho δ cov (0 : M → ℝ) frame).mpr
    have hzero : CovariantHessian.hessianFrameNorm I cov (0 : M → ℝ)
        (fun x i ↦ frame x i) = 0 := by
      funext x
      unfold CovariantHessian.hessianFrameNorm CovariantHessian.hessianFrameSq
      rw [CovariantHessian.hessian_zero]
      simp
    unfold MemHessianFrameLp
    rw [hzero]
    exact MemLp.zero'
  refine ⟨⟨ContGrad.HasDiffGrad.zero I, Pointwise.MemW12Pointwise.zero I μ b δ, hslot⟩, ?_⟩
  have hgrad : ContGrad.grad I (0 : M → ℝ) = 0 := by
    funext x
    exact ContGrad.grad_const I 0 x
  rw [hgrad]
  exact contMDiff_zeroSection ℝ (TangentSpace I)

/-- The strong supplied-connection pre-carrier is closed under addition. -/
theorem StrongHilbertSchmidtData.add [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    {f g : M → ℝ} (hf : StrongHilbertSchmidtData I μ b rho δ cov f)
    (hg : StrongHilbertSchmidtData I μ b rho δ cov g) :
    StrongHilbertSchmidtData I μ b rho δ cov (f + g) := by
  have hdiff : ContGrad.HasDiffGrad I (f + g) := hf.data.hasDiffGrad.add I hg.data.hasDiffGrad
  refine ⟨⟨hdiff, ?_, ?_⟩, ?_⟩
  · exact Pointwise.MemW12Pointwise.add I μ b hf.data.memW12 hg.data.memW12
      (fun x ↦ hf.data.hasDiffGrad.1.1 x)
      (fun x ↦ hg.data.hasDiffGrad.1.1 x)
      (hdiff.1.measurable_dfNorm I).aestronglyMeasurable
  · exact MemHessianHilbertSchmidtLp.add I μ b rho δ cov hE
      hf.data.memHessian hg.data.memHessian hf.data.hasDiffGrad hg.data.hasDiffGrad hcov
      (grad_contMDiff_add_of_hasDiffGrad I hf.data.hasDiffGrad hg.data.hasDiffGrad
        hf.grad_contMDiff hg.grad_contMDiff)
  · exact grad_contMDiff_add_of_hasDiffGrad I hf.data.hasDiffGrad hg.data.hasDiffGrad
      hf.grad_contMDiff hg.grad_contMDiff

/-- The strong supplied-connection pre-carrier is closed under real scalar multiplication. -/
theorem StrongHilbertSchmidtData.smul [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (c : ℝ) {f : M → ℝ} (hf : StrongHilbertSchmidtData I μ b rho δ cov f) :
    StrongHilbertSchmidtData I μ b rho δ cov (c • f) := by
  have hdiff : ContGrad.HasDiffGrad I (c • f) := hf.data.hasDiffGrad.const_smul I c
  refine ⟨⟨hdiff, ?_, ?_⟩, ?_⟩
  · refine ⟨hf.data.memW12.1.const_smul c, ?_⟩
    have hpt : Pointwise.dfNorm I (c • f) = |c| • Pointwise.dfNorm I f := by
      funext x
      have hcf : (c • f) = fun y ↦ c * f y := rfl
      rw [hcf, MS.dfNorm_smul I c (hf.data.hasDiffGrad.1.1 x)]
      rfl
    rw [hpt]
    exact hf.data.memW12.2.const_smul _
  · exact MemHessianHilbertSchmidtLp.smul I μ b rho δ cov hE c
      hf.data.memHessian hf.data.hasDiffGrad hcov
      (grad_contMDiff_smul_of_hasDiffGrad I c hf.data.hasDiffGrad hf.grad_contMDiff)
  · exact grad_contMDiff_smul_of_hasDiffGrad I c hf.data.hasDiffGrad hf.grad_contMDiff

/-- With an exact surface-dimension witness and a `C⁰` supplied connection, the strong
pre-carrier is a real submodule. This packages only proven strong closure, not paper `W^(2,2)`. -/
def strongHilbertSchmidtDataSubmodule [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Submodule ℝ (M → ℝ) where
  carrier := {f | StrongHilbertSchmidtData I μ b rho δ cov f}
  zero_mem' := StrongHilbertSchmidtData.zero I μ b rho δ cov hE
  add_mem' := by
    intro f g hf hg
    exact StrongHilbertSchmidtData.add I μ b rho δ cov hE hcov hf hg
  smul_mem' := by
    intro c f hf
    exact StrongHilbertSchmidtData.smul I μ b rho δ cov hE hcov c hf

/-- The paper-compatible local Hilbert--Schmidt Hessian slot controls the shifted L2
trace-Laplacian slot in a supplied pointwise orthonormal two-frame.  This has no extra
Hessian-measurability premise, but still does not produce a global frame, a W22 space, or the
Levi--Civita Laplace--Beltrami operator. -/
theorem memLaplacianLp_of_memHessianFrameLp
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hf : MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ frame x i))
    (hmeas : AEStronglyMeasurable (CovariantHessian.laplacian I cov f)
      (MS.mu2 I μ b rho δ)) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) := by
  refine MemLp.of_le (hf.const_smul (Real.sqrt 2)) hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change |CovariantHessian.laplacian I cov f x| ≤
    |Real.sqrt 2 * CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x|
  have hnonneg : 0 ≤ Real.sqrt 2 *
      CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x :=
    mul_nonneg (Real.sqrt_nonneg _) (by
      unfold CovariantHessian.hessianFrameNorm
      exact Real.sqrt_nonneg _)
  rw [abs_of_nonneg hnonneg]
  exact CovariantHessian.abs_laplacian_le_sqrt_two_hessianFrameNorm I cov f frame x

/-- With a `C⁰` supplied connection and a `C¹` metric gradient, the local Hilbert--Schmidt
Hessian slot controls the shifted L2 trace-Laplacian slot without an extra measurability premise.
The conclusion remains local to the supplied pointwise orthonormal frame. -/
theorem memLaplacianLp_of_continuous_memHessianFrameLp
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hf : MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ frame x i))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) :=
  memLaplacianLp_of_memHessianFrameLp I μ b rho δ cov frame hf
    (laplacian_aestronglyMeasurable I μ b rho δ cov hcov hgrad)

/-- The same Laplace estimate stated in the target measure of Paper 1.  The equality of measures
is definitional arithmetic on the paper's rising weight exponents: the Hessian slot at `δ` is
exactly the zeroth slot at `δ + 2`.  This remains a supplied-connection estimate; it does not
construct the Levi--Civita Hessian or the abstract `W2 →L W0` field of `Paper1Input`. -/
theorem memLaplacianLp_of_continuous_memHessianFrameLp_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hf : MemHessianFrameLp I μ b rho δ cov f (fun x i ↦ frame x i))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) := by
  rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ]
  exact memLaplacianLp_of_continuous_memHessianFrameLp I μ b rho δ cov frame hf hcov hgrad

/-- The invariant Hilbert--Schmidt Hessian slot controls the exact Paper 1 shifted target slot.
The proof reads the invariant carrier in its witnessing frame and applies the finite-dimensional
trace estimate.  This remains a supplied-connection strong-core bridge, not a bounded map on a
completed weak `W^(2,2)_δ` space or a Levi--Civita identification. -/
theorem memLaplacianLp_of_continuous_memHessianHilbertSchmidtLp_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hf : MemHessianHilbertSchmidtLp I μ b rho δ cov f)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) := by
  rcases hf with ⟨frame, hframe⟩
  exact memLaplacianLp_of_continuous_memHessianFrameLp_at_shift_two I μ b rho δ cov frame
    hframe hcov hgrad

/-- The paper-shaped Hilbert--Schmidt pre-carrier has the exact shifted Laplace slot under the
same explicit supplied-connection and gradient-continuity hypotheses.  This composes existing
facts only; it does not claim that `HilbertSchmidtData` is paper `W^(2,2)_δ`. -/
theorem HilbertSchmidtData.memLaplacianLp_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (D : HilbertSchmidtData I μ b rho δ cov f)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  memLaplacianLp_of_continuous_memHessianHilbertSchmidtLp_at_shift_two I μ b rho δ cov
    D.memHessian hcov hgrad

/-- A strong supplied-connection Hessian datum has the exact shifted `L²` trace-Laplace slot.
Its `C¹` gradient field discharges the regularity premise of the existing Hilbert--Schmidt
bridge. This is neither a bounded operator on a completed weak space nor an identification with
the paper's Levi--Civita Laplacian. -/
theorem StrongHilbertSchmidtData.memLaplacianLp_at_shift_two [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (D : StrongHilbertSchmidtData I μ b rho δ cov f)
    (hcov : cov.ContMDiffCovariantDerivative 0) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  HilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov D.data hcov D.grad_contMDiff

set_option linter.style.haveILetI false in
/-- The explicit finite-cover Hessian bridge combines with the existing compact smooth
first-order core into `HilbertSchmidtData`.  The compact-support premise is retained for the
first-order weighted membership, while the cover controls the second-order density.  This is a
strong supplied-connection data package, not a weak/glued `W^(2,2)_δ` space. -/
theorem hilbertSchmidtData_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {κ : Type*} [Fintype κ]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : κ → M) (eb : κ → Module.Basis (Fin 2) ℝ E)
    (K : κ → Set M) (hK : ∀ i, IsCompact (K i))
    (hKbase : ∀ i, K i ⊆
      (trivializationAt E (TangentSpace I (M := M)) (x₀ i)).baseSet)
    (hcover : tsupport f ⊆ ⋃ i, K i) (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    HilbertSchmidtData I μ b rho δ cov f := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  exact ⟨ContGrad.hasDiffGrad_of_contMDiff_two I hf,
    (ContGrad.mem_C1d_of_contMDiff I μ b rho δ (hf.of_le (by norm_num)) hfsupp).2,
    memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover
      I μ b rho δ cov x₀ eb K hK hKbase hcover hE hcov hf hrho hrhop⟩

set_option linter.style.haveILetI false in
/-- The finite compact Gram--Schmidt cover therefore gives the exact shifted target `L²` slot
for the supplied trace-Laplacian.  The conclusion uses the existing invariant trace estimate and
the identity `μ₂(δ)=μ₀(δ+2)`; it still is not the geometer-sign Levi--Civita operator on a
completed paper `W^(2,2)_δ` domain. -/
theorem memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {κ : Type*} [Fintype κ]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : κ → M) (eb : κ → Module.Basis (Fin 2) ℝ E)
    (K : κ → Set M) (hK : ∀ i, IsCompact (K i))
    (hKbase : ∀ i, K i ⊆
      (trivializationAt E (TangentSpace I (M := M)) (x₀ i)).baseSet)
    (hcover : tsupport f ⊆ ⋃ i, K i) (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  HilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov
    (hilbertSchmidtData_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover
      I μ b rho δ cov x₀ eb K hK hKbase hcover hE hcov hf hfsupp hrho hrhop)
    hcov (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

set_option linter.style.haveILetI false in
/-- The automatic finite tangent-cover construction upgrades every compactly supported `C²`
scalar to the existing supplied-connection `HilbertSchmidtData` package.  The result is a strong
smooth-core datum only, not a weak or completed paper `W^(2,2)_δ` domain. -/
theorem hilbertSchmidtData_of_contMDiff_two_hasCompactSupport
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    HilbertSchmidtData I μ b rho δ cov f := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu0 I μ b rho δ hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I μ b rho δ) :=
    MS.isFiniteMeasureOnCompacts_mu1 I μ b rho δ hrho hrhop
  exact ⟨ContGrad.hasDiffGrad_of_contMDiff_two I hf,
    (ContGrad.mem_C1d_of_contMDiff I μ b rho δ (hf.of_le (by norm_num)) hfsupp).2,
    memHessianHilbertSchmidtLp_of_contMDiff_two_hasCompactSupport
      I μ b rho δ cov hE hcov hf hfsupp hrho hrhop⟩

set_option linter.style.haveILetI false in
/-- The compactly supported `C²` smooth core belongs to the strong supplied-connection
Hilbert--Schmidt pre-carrier.  The additional `C¹` gradient condition is obtained from the same
smooth scalar; this does not compare its strong Hessian with any weak chart representative or
construct a completed paper `W^(2,2)_δ` domain. -/
theorem strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    StrongHilbertSchmidtData I μ b rho δ cov f :=
  ⟨hilbertSchmidtData_of_contMDiff_two_hasCompactSupport
      I μ b rho δ cov hE hcov hf hfsupp hrho hrhop,
    ContGrad.contMDiff_grad_of_contMDiff_two I hf⟩

set_option linter.style.haveILetI false in
/-- Consequently every compactly supported `C²` scalar has the exact shifted weighted `L²` slot
for the supplied trace-Laplacian.  The proved trace estimate and `μ₂(δ)=μ₀(δ+2)` are used, but
the operator is not yet the paper's Levi--Civita Laplace map on a completed weak domain. -/
theorem memLaplacianLp_of_contMDiff_two_hasCompactSupport
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  HilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov
    (hilbertSchmidtData_of_contMDiff_two_hasCompactSupport
      I μ b rho δ cov hE hcov hf hfsupp hrho hrhop)
    hcov (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/-- The global smooth-core Hilbert--Schmidt slot obtained from one Gram--Schmidt
trivialization controls the exact shifted weighted trace-Laplace slot.  The pointwise
orthonormal extension is used only as an index for the already finite Hessian density; no global
frame regularity, atlas gluing, or Levi--Civita identification is added. -/
theorem memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization
    [T2Space M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (x₀ : M) (eb : Module.Basis (Fin 2) ℝ E) (hE : Module.finrank ℝ E = 2)
    (hfsupp : HasCompactSupport f)
    (hbase : tsupport f ⊆ (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) := by
  exact memLaplacianLp_of_continuous_memHessianFrameLp_at_shift_two I μ b rho δ cov
    (gramSchmidtOrthonormalExtension I x₀ eb hE)
    (memHessianFrameLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization
      I μ b rho δ cov x₀ eb hE hfsupp hbase hcov hf hrho hrhop)
    hcov (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/-- The pointwise trace inequality also yields an actual seminorm estimate in the same shifted
measure.  No measurability premise is needed for this monotonicity statement; using it as a finite
`L²` mapping still requires the separate carrier and regularity bridges above.  No global frame or
W²,² completion is inferred. -/
theorem eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hm : AEStronglyMeasurable (CovariantHessian.laplacian I cov f) (MS.mu2 I μ b rho δ)) :
    eLpNorm (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (CovariantHessian.hessianFrameNorm I cov f (fun x i ↦ frame x i)) 2
          (MS.mu2 I μ b rho δ) := by
  have hpoint : ∀ x : M,
      ‖CovariantHessian.laplacian I cov f x‖ ≤
        ‖(Real.sqrt 2) *
          CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x‖ := by
    intro x
    change |CovariantHessian.laplacian I cov f x| ≤
      |Real.sqrt 2 *
        CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x|
    have hframe_nonneg : 0 ≤
        CovariantHessian.hessianFrameNorm I cov f (fun y i ↦ frame y i) x := by
      unfold CovariantHessian.hessianFrameNorm
      exact Real.sqrt_nonneg _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hframe_nonneg]
    exact CovariantHessian.abs_laplacian_le_sqrt_two_hessianFrameNorm I cov f frame x
  have hmono :
      eLpNorm (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) ≤
        eLpNorm ((Real.sqrt 2) •
          (fun x ↦ CovariantHessian.hessianFrameNorm I cov f
            (fun y i ↦ frame y i) x)) 2 (MS.mu2 I μ b rho δ) := by
    apply eLpNorm_mono hm
    intro x
    simpa only [Pi.smul_apply, smul_eq_mul] using hpoint x
  exact hmono.trans (by
    simpa only [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)] using
      (eLpNorm_const_smul_le (μ := MS.mu2 I μ b rho δ)
        (c := Real.sqrt 2)
      (f := fun x ↦ CovariantHessian.hessianFrameNorm I cov f
          (fun y i ↦ frame y i) x)))

/-- The sharp trace estimate written directly in the canonical invariant Hilbert--Schmidt
density.  The fibrewise basis is only a presentation of the already frame-independent scalar;
this is not a bounded map on a weak `W^(2,2)` completion. -/
theorem eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (hm : AEStronglyMeasurable (CovariantHessian.laplacian I cov f) (MS.mu2 I μ b rho δ)) :
    eLpNorm (CovariantHessian.laplacian I cov f) 2 (MS.mu2 I μ b rho δ) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ) := by
  simpa only [hessianHilbertSchmidtNorm] using
    (eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame I μ b rho δ cov
      (pointwiseOrthonormalBasisFin2 I hE) hm)

/- The same seminorm inequality in the paper's target slot.  The only step is the proved weight
identity `mu₂(δ) = mu₀(δ+2)`; this still carries a supplied pointwise frame, not a global W²,² map. -/
theorem eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (frame : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hm : AEStronglyMeasurable (CovariantHessian.laplacian I cov f) (MS.mu0 I μ b rho (δ + 2))) :
    eLpNorm (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (CovariantHessian.hessianFrameNorm I cov f (fun x i ↦ frame x i)) 2
          (MS.mu0 I μ b rho (δ + 2)) := by
  rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ] at hm ⊢
  exact eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame I μ b rho δ cov frame hm

/- The invariant Hilbert--Schmidt presentation has the same exact target-slot estimate.  This is
   only the weight-shifted norm inequality for a supplied connection; it is not a bounded map on
   the paper's completed `W^(2,2)` space and does not identify that connection with Levi--Civita. -/
theorem eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two
    (hE : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (hm : AEStronglyMeasurable (CovariantHessian.laplacian I cov f) (MS.mu0 I μ b rho (δ + 2))) :
    eLpNorm (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2
          (MS.mu0 I μ b rho (δ + 2)) := by
  rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ] at hm ⊢
  exact eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm
    I μ b rho δ hE cov f hm

/- The operator-norm version is the direct bridge from the named finite Hessian slot used by
`Data` to the `W^{0,2}_{δ+2}` target.  The pointwise basis and the supplied-connection regularity
remain explicit; this is still not a bounded map on an abstract completed `W^(2,2)` space. -/
theorem memLaplacianLp_of_continuous_memHessianLp_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hf : MemHessianLp I μ b rho δ cov f)
    (hbasis : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) := by
  rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ]
  exact memLaplacianLp_of_continuous I μ b rho δ cov hf hbasis hcov hgrad

/-- On a two-dimensional model, the preceding supplied-connection target-slot bridge needs no
externally supplied pointwise basis: `pointwiseOrthonormalBasisFin2` provides one in every
tangent fibre.  The choice is deliberately not claimed continuous, so this remains neither a
global frame construction nor a bounded map on a completed paper `W^{2,2}` carrier. -/
theorem memLaplacianLp_of_continuous_memHessianLp_at_shift_two_of_finrank_eq_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hf : MemHessianLp I μ b rho δ cov f) (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  memLaplacianLp_of_continuous_memHessianLp_at_shift_two I μ b rho δ cov hf
    (pointwiseOrthonormalBasisFin2 I hE) hcov hgrad

/-- The same target-slot bridge consumes the named `Data` pre-carrier.  The extra `hgrad` premise
is intentional: `Data.hasDiffGrad` records pointwise differentiability of the gradient section,
whereas the continuity theorem for the supplied trace-Laplacian requires a genuine `C¹` section.
This is therefore an API composition lemma, not an identification of `Data` with paper `W²,²`. -/
theorem Data.memLaplacianLp_at_shift_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (D : Data I μ b rho δ cov f)
    (hbasis : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  memLaplacianLp_of_continuous_memHessianLp_at_shift_two I μ b rho δ cov D.memHessian
    hbasis hcov hgrad

/-- The `Data` target-slot bridge specialized to the surface dimension.  It removes only the
otherwise arbitrary pointwise orthonormal-basis argument; its supplied connection, continuity,
and pre-carrier hypotheses remain explicit. -/
theorem Data.memLaplacianLp_at_shift_two_of_finrank_eq_two
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (D : Data I μ b rho δ cov f) (hE : Module.finrank ℝ E = 2)
    (hcov : cov.ContMDiffCovariantDerivative 0)
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    MemLp (CovariantHessian.laplacian I cov f) 2 (MS.mu0 I μ b rho (δ + 2)) :=
  memLaplacianLp_of_continuous_memHessianLp_at_shift_two_of_finrank_eq_two
    I μ b rho δ cov D.memHessian hE hcov hgrad

end SteklovLean.SecondOrderPre

section AxiomCheck

/-- info: 'SteklovLean.SecondOrderPre.MemHessianLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianLp

/-- info: 'SteklovLean.SecondOrderPre.memHessianLp_of_memHessianHilbertSchmidtLp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianLp_of_memHessianHilbertSchmidtLp

/-- info: 'SteklovLean.SecondOrderPre.MemHessianFrameLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianFrameLp

/-- info: 'SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp

/-- info: 'SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm

/-- info: 'SteklovLean.SecondOrderPre.gramSchmidtOrthonormalExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.gramSchmidtOrthonormalExtension

/-- info: 'SteklovLean.SecondOrderPre.gramSchmidtOrthonormalExtension_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.gramSchmidtOrthonormalExtension_apply_of_mem

/-- info: 'SteklovLean.SecondOrderPre.memHessianLp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianLp_zero

/-- info: 'SteklovLean.SecondOrderPre.memHessianLp_eq_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianLp_eq_shift_two

/-- info: 'SteklovLean.SecondOrderPre.MemHessianLp.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianLp.add

/-- info: 'SteklovLean.SecondOrderPre.MemHessianLp.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianLp.smul

/-- info: 'SteklovLean.SecondOrderPre.Data.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.Data.zero

/-- info: 'SteklovLean.SecondOrderPre.Data.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.Data.add

/-- info: 'SteklovLean.SecondOrderPre.Data.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.Data.smul

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp

/-- info: 'SteklovLean.SecondOrderPre.laplacian_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.laplacian_aestronglyMeasurable

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous

/-- info: 'SteklovLean.SecondOrderPre.hessianFrameNorm_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianFrameNorm_aestronglyMeasurable

/-- info: 'SteklovLean.SecondOrderPre.memLp_restrict_compact_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_restrict_compact_of_continuousOn

/-- info: 'SteklovLean.SecondOrderPre.memLp_of_nonneg_of_finite_measurable_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_of_nonneg_of_finite_measurable_cover

/-- info: 'SteklovLean.SecondOrderPre.memLp_laplacian_restrict_compact_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_laplacian_restrict_compact_of_continuous

/-- info: 'SteklovLean.SecondOrderPre.memLp_laplacian_restrict_compact_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_laplacian_restrict_compact_of_contMDiff_two

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_continuousOn

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_trivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_trivialization

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_gramSchmidtTrivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_gramSchmidtTrivialization

/-- info: 'SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two_gramSchmidtExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLp_hessianFrameNorm_restrict_compact_of_contMDiff_two_gramSchmidtExtension

/-- info: 'SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_of_contMDiff_two_of_finite_gramSchmidtCover

/-- info: 'SteklovLean.SecondOrderPre.exists_finite_compact_gramSchmidtCover_of_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.exists_finite_compact_gramSchmidtCover_of_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.hilbertSchmidtData_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hilbertSchmidtData_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_finite_gramSchmidtCover

/-- info: 'SteklovLean.SecondOrderPre.hilbertSchmidtData_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hilbertSchmidtData_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongHilbertSchmidtData_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport

/-- info: 'SteklovLean.SecondOrderPre.memHessianFrameLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianFrameLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization

/-- info: 'SteklovLean.SecondOrderPre.memHessianFrameLp_iff_of_orthonormalBases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianFrameLp_iff_of_orthonormalBases

/-- info: 'SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_iff_memHessianFrameLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_iff_memHessianFrameLp

/-- info: 'SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_eq_hessianFrameNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_eq_hessianFrameNorm

/-- info: 'SteklovLean.SecondOrderPre.abs_laplacian_le_sqrt_two_hessianHilbertSchmidtNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.abs_laplacian_le_sqrt_two_hessianHilbertSchmidtNorm

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_sq_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_sq_parallelogram

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_add_le

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_smul

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_nonneg

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_add_le

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtTerm_smul

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_continuous

/-- info: 'SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.hessianHilbertSchmidtNorm_aestronglyMeasurable

/-- info: 'SteklovLean.SecondOrderPre.HilbertSchmidtData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.HilbertSchmidtData

/-- info: 'SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp.add

/-- info: 'SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.MemHessianHilbertSchmidtLp.smul

/-- info: 'SteklovLean.SecondOrderPre.grad_contMDiff_add_of_hasDiffGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.grad_contMDiff_add_of_hasDiffGrad

/-- info: 'SteklovLean.SecondOrderPre.grad_contMDiff_smul_of_hasDiffGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.grad_contMDiff_smul_of_hasDiffGrad

/-- info: 'SteklovLean.SecondOrderPre.StrongHilbertSchmidtData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongHilbertSchmidtData

/-- info: 'SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.zero

/-- info: 'SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.add

/-- info: 'SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.smul

/-- info: 'SteklovLean.SecondOrderPre.strongHilbertSchmidtDataSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongHilbertSchmidtDataSubmodule

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_memHessianFrameLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_memHessianFrameLp

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianFrameLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianFrameLp

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianFrameLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianFrameLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianHilbertSchmidtLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianHilbertSchmidtLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.HilbertSchmidtData.memLaplacianLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.HilbertSchmidtData.memLaplacianLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.memLaplacianLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongHilbertSchmidtData.memLaplacianLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_contMDiff_two_hasCompactSupport_of_gramSchmidtTrivialization

/-- info: 'SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame

/-- info: 'SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm

/-- info: 'SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianFrame_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianLp_at_shift_two_of_finrank_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.memLaplacianLp_of_continuous_memHessianLp_at_shift_two_of_finrank_eq_two

/-- info: 'SteklovLean.SecondOrderPre.Data.memLaplacianLp_at_shift_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.Data.memLaplacianLp_at_shift_two

/-- info: 'SteklovLean.SecondOrderPre.Data.memLaplacianLp_at_shift_two_of_finrank_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.Data.memLaplacianLp_at_shift_two_of_finrank_eq_two

end AxiomCheck
