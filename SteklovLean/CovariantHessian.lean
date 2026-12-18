module

public import SteklovLean.ContGrad
public import SteklovLean.HessianTrace
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

open Bundle Set
open scoped Manifold Topology BigOperators Bundle ContDiff
noncomputable section
/-!
# Hessian and Laplacian relative to a supplied connection

For a Riemannian manifold and an explicitly supplied tangent covariant derivative, this file
defines the covariant Hessian of a scalar function as the derivative of its metric gradient and
the trace Hessian.  The definitions are deliberately relative to the supplied connection.

## Limitations

No regularity, metric compatibility, torsion-freeness, Levi--Civita uniqueness, Sobolev mapping
property, or agreement with the paper's Laplace--Beltrami operator is asserted here.
-/

namespace SteklovLean.CovariantHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def hessian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov (ContGrad.grad I f) x

/-- Adding a tangent-valued one-form to a supplied connection changes the Hessian by the
one-form applied to the metric gradient.  This is the exact connection-correction formula; it
does not construct a Levi--Civita connection or identify either connection with the paper's
geometric one. -/
theorem hessian_addOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (f : M → ℝ) (x : M) :
    hessian I (cov.addOneForm A) f x =
      hessian I cov f x + A x (ContGrad.grad I f x) := by
  rfl

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A `C⁰` supplied connection sends a `C¹` gradient section to a continuous Hessian section.
This is a section-valued statement; it deliberately does not assert continuity or measurability of
the operator norm, whose Hom-bundle norm calculus is a separate missing ingredient. -/
theorem hessian_contMDiff_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    letI hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨x, hessian I cov f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0 hess := by
  apply contMDiffOn_univ.mp
  simpa only [hessian] using hcov.contMDiff.contMDiff hgrad.contMDiffOn

/- The preceding order-zero result is the first instance of the general section API.  Keeping
   the order parameter explicit is useful for the later C¹ chart-assembled connection work, while
   the regularity of the gradient remains an honest input rather than an inferred Sobolev fact. -/
theorem hessian_contMDiff (n : ℕ∞ω)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative n) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) (n + 1) (T% (ContGrad.grad I f))) :
    let hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨x, hessian I cov f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n hess := by
  apply contMDiffOn_univ.mp
  simpa only [hessian] using hcov.contMDiff.contMDiff hgrad.contMDiffOn

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A continuous Hessian section can be applied to any supplied continuous tangent section.
This is the bundle-valued application seam used by local coordinate reductions; it does not
assert continuity of the Hessian operator norm. -/
theorem hessian_continuousOn_apply_of_continuous_section
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    {v : ∀ x : M, TangentSpace I x} {s : Set M}
    (hv : ContinuousOn (fun x ↦ TotalSpace.mk' E x (v x)) s) :
    ContinuousOn
      (fun x ↦ TotalSpace.mk' E x (hessian I cov f x (v x))) s := by
  have hhess : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (hessian I cov f x)) :=
    hessian_contMDiff_zero I cov hcov hgrad
  exact hhess.continuous.continuousOn.clm_bundle_apply hv

/-- The covariant Hessian is additive once both gradients are differentiable sections. -/
theorem hessian_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (hdf : ∀ x, MDiffAt (T% (ContGrad.grad I f)) x)
    (hdg : ∀ x, MDiffAt (T% (ContGrad.grad I g)) x) (x : M) :
    hessian I cov (f + g) x = hessian I cov f x + hessian I cov g x := by
  unfold hessian
  have hgrad : ContGrad.grad I (f + g) = ContGrad.grad I f + ContGrad.grad I g := by
    funext y
    exact ContGrad.grad_add I hf hg y
  rw [hgrad]
  exact cov.isCovariantDerivativeOn.add (hdf x) (hdg x)

/-- The covariant Hessian is homogeneous under real scalar multiplication. -/
theorem hessian_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hdf : ∀ x, MDiffAt (T% (ContGrad.grad I f)) x) (x : M) :
    hessian I cov (c • f) x = c • hessian I cov f x := by
  unfold hessian
  have hgrad : ContGrad.grad I (c • f) = c • ContGrad.grad I f := by
    funext y
    exact ContGrad.grad_smul I c hf y
  rw [hgrad]
  exact cov.isCovariantDerivativeOn.smul_const c (hdf x)


/-- The globally scalar operator norm of a supplied covariant Hessian. -/
def hessianOpNorm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ := ‖hessian I cov f x‖

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Continuity of the Hessian operator norm reduces locally to continuity after an explicit
isometric coordinate conjugation.  The coordinate family and its continuity remain explicit
inputs; this is not a global frame or Sobolev measurability theorem. -/
theorem hessianOpNorm_continuousOn_of_isometricCoordinates
    [∀ x : M, FiniteDimensional ℝ (TangentSpace I x)]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {s : Set M}
    (e : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hcoord : ContinuousOn
      (fun x ↦ (e x).toContinuousLinearMap.comp
        ((hessian I cov f x).comp (e x).symm.toContinuousLinearMap)) s) :
    ContinuousOn (hessianOpNorm I cov f) s := by
  have hnorm : ContinuousOn
      (fun x ↦ ‖(e x).toContinuousLinearMap.comp
        ((hessian I cov f x).comp (e x).symm.toContinuousLinearMap)‖) s :=
    hcoord.norm
  have heq : ∀ x, ‖(e x).toContinuousLinearMap.comp
      ((hessian I cov f x).comp (e x).symm.toContinuousLinearMap)‖ =
      hessianOpNorm I cov f x := by
    intro x
    unfold hessianOpNorm
    calc
      ‖(e x).toContinuousLinearMap.comp
          ((hessian I cov f x).comp (e x).symm.toContinuousLinearMap)‖ =
          ‖(hessian I cov f x).comp (e x).symm.toContinuousLinearMap‖ := by
        exact ContinuousLinearMap.opNorm_linearIsometryEquiv_comp (e x)
          ((hessian I cov f x).comp (e x).symm.toContinuousLinearMap)
      _ = ‖hessian I cov f x‖ := by
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv
          (hessian I cov f x) (e x).symm
  exact hnorm.congr (fun x _ ↦ (heq x).symm)

/-- The square of the Hessian's Hilbert--Schmidt density read in a supplied two-frame.
When the frame is orthonormal, this is the usual pointwise Hilbert--Schmidt square.  The
definition is deliberately local/frame-parametrised: no global frame or frame-independence theorem
is asserted here. -/
def hessianFrameSq (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (frame : ∀ x : M, Fin 2 → TangentSpace I x) (x : M) : ℝ :=
  ∑ i, ‖hessian I cov f x (frame x i)‖ ^ 2

/-- The local Hilbert--Schmidt density of a Hessian, read in a supplied two-frame. -/
def hessianFrameNorm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (frame : ∀ x : M, Fin 2 → TangentSpace I x) (x : M) : ℝ :=
  Real.sqrt (hessianFrameSq I cov f frame x)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The supplied Hessian's operator norm is bounded by its pointwise two-frame
Hilbert--Schmidt density.  This is an algebraic comparison only; it does not establish
operator-norm measurability or a weighted Sobolev mapping theorem. -/
theorem hessianOpNorm_le_hessianFrameNorm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) (x : M) :
    hessianOpNorm I cov f x ≤ hessianFrameNorm I cov f (fun y i ↦ b y i) x := by
  simpa [hessianOpNorm, hessianFrameNorm, hessianFrameSq] using
    (HessianTrace.opNorm_le_sqrt_sum_norm_sq (b x) (hessian I cov f x))

/-- A continuous Hessian section has continuous squared Hilbert--Schmidt density in every
continuous local two-frame. -/
theorem hessianFrameSq_continuous (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hframe : ∀ i, Continuous (fun x ↦ TotalSpace.mk' E x (frame x i))) :
    Continuous (hessianFrameSq I cov f frame) := by
  have hhess : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (hessian I cov f x)) :=
    hessian_contMDiff_zero I cov hcov hgrad
  have hterm : ∀ i : Fin 2, Continuous (fun x ↦ ‖hessian I cov f x (frame x i)‖ ^ 2) := by
    intro i
    have happly : Continuous (fun x ↦ TotalSpace.mk' E x (hessian I cov f x (frame x i))) :=
      hhess.continuous.clm_bundle_apply (hframe i)
    simpa only [real_inner_self_eq_norm_sq] using happly.inner_bundle happly
  unfold hessianFrameSq
  fun_prop

/- A local frame on a set only gives continuity on that set.  This variant is kept separate from
the global theorem so a chart trivialization cannot be mistaken for a global frame. -/
theorem hessianFrameSq_continuousOn
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    {s : Set M} (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) s) :
    ContinuousOn (hessianFrameSq I cov f frame) s := by
  have hhess : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (hessian I cov f x)) :=
    hessian_contMDiff_zero I cov hcov hgrad
  have hterm : ∀ i : Fin 2,
      ContinuousOn (fun x ↦ ‖hessian I cov f x (frame x i)‖ ^ 2) s := by
    intro i
    have happly : ContinuousOn
        (fun x ↦ TotalSpace.mk' E x (hessian I cov f x (frame x i))) s :=
      hhess.continuous.continuousOn.clm_bundle_apply (hframe i)
    simpa only [real_inner_self_eq_norm_sq] using happly.inner_bundle happly
  unfold hessianFrameSq
  fun_prop

/-- A continuous Hessian section has continuous Hilbert--Schmidt density in every continuous
local two-frame. -/
theorem hessianFrameNorm_continuous (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hframe : ∀ i, Continuous (fun x ↦ TotalSpace.mk' E x (frame x i))) :
    Continuous (hessianFrameNorm I cov f frame) :=
  (hessianFrameSq_continuous I cov hcov hgrad frame hframe).sqrt

/- The corresponding restriction-level density statement is the honest API for a local chart
frame. -/
theorem hessianFrameNorm_continuousOn
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    {s : Set M} (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hframe : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (frame x i)) s) :
    ContinuousOn (hessianFrameNorm I cov f frame) s :=
  (hessianFrameSq_continuousOn I cov hcov hgrad frame hframe).sqrt

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- The squared local Hilbert--Schmidt density is independent of the chosen pointwise
orthonormal two-frame.  This is a pointwise result, so it does not manufacture a global frame or
an atlas/gluing theorem. -/
theorem hessianFrameSq_eq_of_orthonormalBases
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (b c : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) (x : M) :
    hessianFrameSq I cov f (fun y i ↦ b y i) x =
      hessianFrameSq I cov f (fun y i ↦ c y i) x := by
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  unfold hessianFrameSq
  calc
    (∑ i, ‖hessian I cov f x (b x i)‖ ^ 2) =
        ∑ i : Fin 2, inner ℝ (b x i)
          (((hessian I cov f x).adjoint ∘L hessian I cov f x) (b x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hessian I cov f x).apply_norm_sq_eq_inner_adjoint_right (b x i)
    _ = LinearMap.trace ℝ (TangentSpace I x)
        (((hessian I cov f x).adjoint ∘L hessian I cov f x).toLinearMap) :=
      (LinearMap.trace_eq_sum_inner
        (((hessian I cov f x).adjoint ∘L hessian I cov f x).toLinearMap) (b x)).symm
    _ = ∑ i : Fin 2, inner ℝ (c x i)
          (((hessian I cov f x).adjoint ∘L hessian I cov f x) (c x i)) :=
      LinearMap.trace_eq_sum_inner
        (((hessian I cov f x).adjoint ∘L hessian I cov f x).toLinearMap) (c x)
    _ = ∑ i, ‖hessian I cov f x (c x i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact ((hessian I cov f x).apply_norm_sq_eq_inner_adjoint_right (c x i)).symm

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The local Hilbert--Schmidt density is independent of the chosen pointwise orthonormal
two-frame.  This does not assert that such a frame exists globally. -/
theorem hessianFrameNorm_eq_of_orthonormalBases
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (b c : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    hessianFrameNorm I cov f (fun y i ↦ b y i) =
      hessianFrameNorm I cov f (fun y i ↦ c y i) := by
  funext x
  unfold hessianFrameNorm
  rw [hessianFrameSq_eq_of_orthonormalBases I cov f b c x]

/-- The squared two-frame Hessian density obeys the pointwise parallelogram identity on the
algebraic differentiable-gradient domain.  Orthonormality is not needed for this Hilbert-space
identity in the two output vectors; it is needed separately to read the density as intrinsic
Hilbert--Schmidt norm. -/
theorem hessianFrameSq_parallelogram
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {f g : M → ℝ}
    (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g)
    (frame : ∀ x : M, Fin 2 → TangentSpace I x) (x : M) :
    hessianFrameSq I cov (f + g) frame x + hessianFrameSq I cov (f - g) frame x =
      2 * hessianFrameSq I cov f frame x + 2 * hessianFrameSq I cov g frame x := by
  have hadd := hessian_add I cov hf.1.mdifferentiable hg.1.mdifferentiable hf.2 hg.2 x
  have hneg := hg.const_smul I (-1 : ℝ)
  have hsub : hessian I cov (f - g) x = hessian I cov f x - hessian I cov g x := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
    rw [hessian_add I cov hf.1.mdifferentiable hneg.1.mdifferentiable hf.2 hneg.2 x,
      hessian_smul I cov (-1 : ℝ) hg.1.mdifferentiable hg.2 x]
    simp [sub_eq_add_neg]
  unfold hessianFrameSq
  rw [hadd, hsub, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(hessian I cov f x) (frame x i) + (hessian I cov g x) (frame x i)‖ ^ 2 +
      ‖(hessian I cov f x) (frame x i) - (hessian I cov g x) (frame x i)‖ ^ 2 = _
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem hessian_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    hessian I cov (0 : M → ℝ) x = 0 := by
  unfold hessian
  have hgrad : ContGrad.grad I (0 : M → ℝ) = 0 := by
    funext y
    change ContGrad.grad I (fun _ : M ↦ 0) y = 0
    exact ContGrad.grad_const I 0 y
  rw [hgrad, cov.zero]
  simp

/-- A supplied covariant Hessian vanishes outside the topological support of a scalar field
whose metric gradient is differentiable there.  This is a locality consequence of the supplied
connection, not a claim about a Levi--Civita connection. -/
theorem hessian_eq_zero_of_notMem_tsupport
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {x : M} (hgrad : MDiffAt (T% (ContGrad.grad I f)) x)
    (hx : x ∉ tsupport f) :
    hessian I cov f x = 0 := by
  unfold hessian
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hgrad
    (mdifferentiableAt_zeroSection ..) (by simp)
    (ContGrad.grad_eventuallyEq_zero_of_notMem_tsupport I hx)]
  have hzero : cov (fun x : M ↦ (0 : TangentSpace I x)) = 0 := cov.zero
  rw [hzero]
  rfl

/-- Every supplied local-frame Hessian density vanishes outside the scalar field's topological
support once its metric gradient is differentiable there. -/
theorem hessianFrameNorm_eq_zero_of_notMem_tsupport
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {x : M} (frame : ∀ x : M, Fin 2 → TangentSpace I x)
    (hgrad : MDiffAt (T% (ContGrad.grad I f)) x) (hx : x ∉ tsupport f) :
    hessianFrameNorm I cov f frame x = 0 := by
  unfold hessianFrameNorm hessianFrameSq
  rw [hessian_eq_zero_of_notMem_tsupport I cov hgrad hx]
  simp

theorem hessianOpNorm_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    hessianOpNorm I cov (0 : M → ℝ) = 0 := by
  funext x
  change ‖hessian I cov (0 : M → ℝ) x‖ = (0 : ℝ)
  rw [hessian_zero]
  show ‖(0 : TangentSpace I x →L[ℝ] TangentSpace I x)‖ = 0
  exact ContinuousLinearMap.opNorm_zero

theorem hessianOpNorm_add_le (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g) (x : M) :
    hessianOpNorm I cov (f + g) x ≤ hessianOpNorm I cov f x + hessianOpNorm I cov g x := by
  change ‖hessian I cov (f + g) x‖ ≤ ‖hessian I cov f x‖ + ‖hessian I cov g x‖
  rw [hessian_add I cov hf.1.mdifferentiable hg.1.mdifferentiable hf.2 hg.2 x]
  exact norm_add_le (hessian I cov f x) (hessian I cov g x)

theorem hessianOpNorm_smul_le (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (x : M) :
    hessianOpNorm I cov (c • f) x ≤ |c| * hessianOpNorm I cov f x := by
  change ‖hessian I cov (c • f) x‖ ≤ |c| * ‖hessian I cov f x‖
  rw [hessian_smul I cov c hf.1.mdifferentiable hf.2 x]
  simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le c (hessian I cov f x)



def laplacian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (hessian I cov f x).toLinearMap

/-- The trace-Laplacian changes by the trace of the same one-form correction.  This is the
pointwise algebraic companion to `hessian_addOneForm`; it does not identify the resulting
operator with the Laplace--Beltrami operator. -/
theorem laplacian_addOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (f : M → ℝ) (x : M) :
    laplacian I (cov.addOneForm A) f x =
      laplacian I cov f x +
        LinearMap.trace ℝ (TangentSpace I x) (A x (ContGrad.grad I f x)).toLinearMap := by
  unfold laplacian
  rw [hessian_addOneForm]
  exact map_add (LinearMap.trace ℝ (TangentSpace I x)) _ _

/-- The supplied trace-Hessian is additive on scalar fields whose metric gradients are
differentiable sections.  This is only the pointwise algebra needed by a future operator on a
second-order carrier; it does not construct that carrier or identify `cov` with Levi--Civita. -/
theorem laplacian_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g) (x : M) :
    laplacian I cov (f + g) x = laplacian I cov f x + laplacian I cov g x := by
  unfold laplacian
  rw [hessian_add I cov hf.1.mdifferentiable hg.1.mdifferentiable hf.2 hg.2 x]
  exact map_add (LinearMap.trace ℝ (TangentSpace I x)) _ _

/-- The supplied trace-Hessian is homogeneous under real scalar multiplication on fields whose
metric gradients are differentiable sections.  No Sobolev boundedness is inferred here. -/
theorem laplacian_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (x : M) :
    laplacian I cov (c • f) x = c * laplacian I cov f x := by
  unfold laplacian
  rw [hessian_smul I cov c hf.1.mdifferentiable hf.2 x]
  exact map_smul (LinearMap.trace ℝ (TangentSpace I x)) c _

/-- The supplied trace-Hessian of the zero scalar field vanishes. -/
theorem laplacian_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    laplacian I cov (0 : M → ℝ) x = 0 := by
  unfold laplacian
  rw [hessian_zero]
  exact map_zero (LinearMap.trace ℝ (TangentSpace I x))

/-- The supplied trace-Hessian vanishes outside the topological support of a scalar field whose
metric gradient is differentiable there. -/
theorem laplacian_eq_zero_of_notMem_tsupport
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {x : M} (hgrad : MDiffAt (T% (ContGrad.grad I f)) x)
    (hx : x ∉ tsupport f) :
    laplacian I cov f x = 0 := by
  unfold laplacian
  rw [hessian_eq_zero_of_notMem_tsupport I cov hgrad hx]
  exact map_zero (LinearMap.trace ℝ (TangentSpace I x))

/-- The algebraic domain on which the supplied trace-Hessian is genuinely linear.  This is only
the differentiable-gradient predicate required by the covariant derivative; it has no Sobolev
norm, no completion, and no identification with the paper's `W²,²` space. -/
def hasDiffGradSubmodule : Submodule ℝ (M → ℝ) where
  carrier := {f | ContGrad.HasDiffGrad I f}
  zero_mem' := ContGrad.HasDiffGrad.zero I
  add_mem' := by
    intro f g hf hg
    exact hf.add I hg
  smul_mem' := by
    intro c f hf
    exact hf.const_smul I c

/-- The supplied trace-Hessian as an actual algebraic linear map on functions with a
differentiable metric gradient.  It is deliberately an unbounded/pre-completion map: neither a
Levi--Civita identification nor a `W²,² → W⁰,²` continuity claim is made here. -/
def laplacianLinearMap (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    hasDiffGradSubmodule (E := E) (H := H) (M := M) (I := I) →ₗ[ℝ] (M → ℝ) where
  toFun f := laplacian I cov f
  map_add' := by
    intro f g
    funext x
    exact laplacian_add I cov f.property g.property x
  map_smul' := by
    intro c f
    funext x
    change laplacian I cov (c • (f : M → ℝ)) x =
      c * laplacian I cov (f : M → ℝ) x
    exact laplacian_smul I cov c f.property x

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- A `C⁰` supplied connection and a `C¹` metric gradient give a continuous scalar trace Hessian.

Unlike the operator norm of a Hom-bundle section, this needs no Riemannian norm calculus: in a
local tangent trivialization the Hessian changes by conjugation, and `LinearMap.trace` is invariant
under conjugation.  This is still relative to the supplied connection, not an assertion about the
Levi--Civita Laplace--Beltrami operator. -/
theorem laplacian_continuous (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    Continuous (laplacian I cov f) := by
  rw [continuous_iff_continuousAt]
  intro x
  letI : TopologicalSpace (TotalSpace E (fun y : M ↦ TangentSpace I y)) := inferInstance
  letI : FiberBundle E (fun y : M ↦ TangentSpace I y) := inferInstance
  letI : VectorBundle ℝ E (fun y : M ↦ TangentSpace I y) := inferInstance
  let hess (x : M) : TotalSpace (E →L[ℝ] E)
      (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨x, hessian I cov f x⟩
  have hhess : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0 hess :=
    hessian_contMDiff_zero I cov hcov hgrad
  let e0 := trivializationAt E (fun x ↦ TangentSpace I x) x
  let e := e0.continuousLinearMap (RingHom.id ℝ) e0
  have hcoord : ContinuousAt (fun y ↦ (e (hess y)).2) x := by
    have he : hess x ∈ e.source := by
      change x ∈ e0.baseSet ∩ e0.baseSet
      exact ⟨mem_baseSet_trivializationAt E (fun x ↦ TangentSpace I x) x,
        mem_baseSet_trivializationAt E (fun x ↦ TangentSpace I x) x⟩
    have hc := (e.contMDiffAt_iff he).mp (hhess x)
    exact hc.2.continuousAt
  have htrace (y : M) (hy : y ∈ e0.baseSet) :
      laplacian I cov f y = LinearMap.trace ℝ E ((e (hess y)).2).toLinearMap := by
    unfold laplacian
    unfold e hess
    rw [Bundle.Trivialization.continuousLinearMap_apply]
    let ey := e0.continuousLinearEquivAt ℝ y hy
    rw [← e0.coe_continuousLinearEquivAt_eq' hy,
      ← e0.symm_continuousLinearEquivAt_eq' hy]
    change LinearMap.trace ℝ (TangentSpace I y) (hessian I cov f y).toLinearMap =
      LinearMap.trace ℝ E (ey.toLinearEquiv.conj (hessian I cov f y).toLinearMap)
    exact (LinearMap.trace_conj' (hessian I cov f y).toLinearMap ey.toLinearEquiv).symm
  let trE : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  have htrE : Continuous trE := trE.continuous_of_finiteDimensional
  have hcoordTrace : ContinuousAt (fun y ↦ trE ((e (hess y)).2)) x :=
    htrE.continuousAt.comp hcoord
  refine hcoordTrace.congr_of_eventuallyEq ?_
  filter_upwards [e0.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (fun x ↦ TangentSpace I x) x)] with y hy
  simpa [trE] using htrace y hy

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem laplacian_sq_le_two_hilbertSchmidt
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    |laplacian I cov f x| ^ 2 ≤ 2 * ∑ i, ‖hessian I cov f x (b i)‖ ^ 2 := by
  simpa [laplacian] using
    (HessianTrace.trace_sq_le_two_hilbertSchmidt b (hessian I cov f x).toLinearMap)

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
set_option linter.style.haveILetI false in
/-- In dimension two, the trace of the supplied Hessian is bounded by `√2` times its local
Hilbert--Schmidt density in any pointwise orthonormal two-frame.  The statement is pointwise and
does not supply a global frame. -/
theorem abs_laplacian_le_sqrt_two_hessianFrameNorm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ)
    (b : ∀ x : M, OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) (x : M) :
    |laplacian I cov f x| ≤ Real.sqrt 2 * hessianFrameNorm I cov f (fun y i ↦ b y i) x := by
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI : CompleteSpace (TangentSpace I x) :=
    FiniteDimensional.complete ℝ (TangentSpace I x)
  have hsq := laplacian_sq_le_two_hilbertSchmidt I cov f x (b x)
  have hframe_nonneg : 0 ≤ hessianFrameSq I cov f (fun y i ↦ b y i) x := by
    unfold hessianFrameSq
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  calc
    |laplacian I cov f x| ^ 2 ≤ 2 * hessianFrameSq I cov f (fun y i ↦ b y i) x := by
      simpa [hessianFrameSq] using hsq
    _ = (Real.sqrt 2 * hessianFrameNorm I cov f (fun y i ↦ b y i) x) ^ 2 := by
      unfold hessianFrameNorm
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hframe_nonneg]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem laplacian_sq_le_four_opNorm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    |laplacian I cov f x| ^ 2 ≤ 4 * ‖hessian I cov f x‖ ^ 2 := by
  let A := hessian I cov f x
  have hterm : ∀ i : Fin 2, ‖A (b i)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro i
    apply (sq_le_sq₀ (norm_nonneg (A (b i))) (norm_nonneg A)).2
    simpa using A.le_opNorm (b i)
  calc
    |laplacian I cov f x| ^ 2 ≤ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
      simpa only [A] using laplacian_sq_le_two_hilbertSchmidt I cov f x b
    _ ≤ 2 * ∑ _ : Fin 2, ‖A‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hterm i)) (by norm_num)
    _ = 4 * ‖A‖ ^ 2 := by simp; ring
    _ = 4 * ‖hessian I cov f x‖ ^ 2 := rfl

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- In dimension two, the trace of the supplied Hessian is bounded by twice its operator norm. -/
theorem abs_laplacian_le_two_opNorm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    |laplacian I cov f x| ≤ 2 * hessianOpNorm I cov f x := by
  change |laplacian I cov f x| ≤ 2 * ‖hessian I cov f x‖
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  calc
    |laplacian I cov f x| ^ 2 ≤ 4 * ‖hessian I cov f x‖ ^ 2 :=
      laplacian_sq_le_four_opNorm I cov f x b
    _ = (2 * ‖hessian I cov f x‖) ^ 2 := by ring

/-- The finite-frame Hessian density satisfies the pointwise triangle inequality on the exact
differentiable-gradient domain.  The proof packages the two frame evaluations as a genuine
`PiLp 2` vector and applies its norm triangle inequality.  It is an algebraic supplied-
connection fact only; it neither chooses a continuous frame nor constructs a weak or completed
second-order Sobolev space. -/
theorem hessianFrameNorm_add_le
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g)
    (frame : ∀ x : M, Fin 2 → TangentSpace I x) (x : M) :
    hessianFrameNorm I cov (f + g) frame x ≤
      hessianFrameNorm I cov f frame x + hessianFrameNorm I cov g frame x := by
  let F : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace I x) :=
    WithLp.toLp 2 (fun i ↦ hessian I cov f x (frame x i))
  let G : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace I x) :=
    WithLp.toLp 2 (fun i ↦ hessian I cov g x (frame x i))
  let FG : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace I x) :=
    WithLp.toLp 2 (fun i ↦ hessian I cov (f + g) x (frame x i))
  have hFG : FG = F + G := by
    apply PiLp.ext
    intro i
    change hessian I cov (f + g) x (frame x i) =
      hessian I cov f x (frame x i) + hessian I cov g x (frame x i)
    rw [hessian_add I cov hf.1.mdifferentiable hg.1.mdifferentiable hf.2 hg.2 x]
    rfl
  change √(∑ i, ‖hessian I cov (f + g) x (frame x i)‖ ^ 2) ≤
    √(∑ i, ‖hessian I cov f x (frame x i)‖ ^ 2) +
      √(∑ i, ‖hessian I cov g x (frame x i)‖ ^ 2)
  rw [← PiLp.norm_eq_of_L2 FG, ← PiLp.norm_eq_of_L2 F, ← PiLp.norm_eq_of_L2 G, hFG]
  exact norm_add_le F G

/-- Scalar multiplication acts on every finite-frame Hessian density by the absolute scalar.
This is the companion algebraic law for the strong second-order pre-carrier, not a bounded
operator statement on paper `W^(2,2)`. -/
theorem hessianFrameNorm_smul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f)
    (frame : ∀ x : M, Fin 2 → TangentSpace I x) (x : M) :
    hessianFrameNorm I cov (c • f) frame x =
      |c| * hessianFrameNorm I cov f frame x := by
  unfold hessianFrameNorm hessianFrameSq
  rw [hessian_smul I cov c hf.1.mdifferentiable hf.2 x]
  simp only [smul_apply, norm_smul]
  rw [Real.norm_eq_abs]
  have hsum : (∑ i, (|c| * ‖(hessian I cov f x) (frame x i)‖) ^ 2) =
      |c| ^ 2 * ∑ i, ‖(hessian I cov f x) (frame x i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (abs_nonneg c)]


end SteklovLean.CovariantHessian

section AxiomCheck

/-- info: 'SteklovLean.CovariantHessian.hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian

/-- info: 'SteklovLean.CovariantHessian.hessian_addOneForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_addOneForm

/-- info: 'SteklovLean.CovariantHessian.laplacian_addOneForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_addOneForm

/-- info: 'SteklovLean.CovariantHessian.hessian_contMDiff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_contMDiff_zero

/-- info: 'SteklovLean.CovariantHessian.hessian_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_contMDiff

/-- info: 'SteklovLean.CovariantHessian.laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian

/-- info: 'SteklovLean.CovariantHessian.laplacian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_add

/-- info: 'SteklovLean.CovariantHessian.laplacian_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_smul

/-- info: 'SteklovLean.CovariantHessian.laplacian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_zero
/-- info: 'SteklovLean.CovariantHessian.laplacian_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_eq_zero_of_notMem_tsupport

/-- info: 'SteklovLean.CovariantHessian.hasDiffGradSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hasDiffGradSubmodule

/-- info: 'SteklovLean.CovariantHessian.laplacianLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacianLinearMap

/-- info: 'SteklovLean.CovariantHessian.laplacian_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_continuous

/-- info: 'SteklovLean.CovariantHessian.laplacian_sq_le_two_hilbertSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_sq_le_two_hilbertSchmidt

/-- info: 'SteklovLean.CovariantHessian.hessian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_add
/-- info: 'SteklovLean.CovariantHessian.hessian_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_smul

/-- info: 'SteklovLean.CovariantHessian.laplacian_sq_le_four_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.laplacian_sq_le_four_opNorm

/-- info: 'SteklovLean.CovariantHessian.abs_laplacian_le_two_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.abs_laplacian_le_two_opNorm

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_add_le

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_smul

/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm

/-- info: 'SteklovLean.CovariantHessian.hessianFrameSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameSq

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm

/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm_le_hessianFrameNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm_le_hessianFrameNorm

/-- info: 'SteklovLean.CovariantHessian.hessianFrameSq_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameSq_continuous

/-- info: 'SteklovLean.CovariantHessian.hessianFrameSq_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameSq_continuousOn

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_continuous

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_continuousOn

/-- info: 'SteklovLean.CovariantHessian.hessianFrameSq_eq_of_orthonormalBases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameSq_eq_of_orthonormalBases

/-- info: 'SteklovLean.CovariantHessian.hessianFrameSq_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameSq_parallelogram

/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_eq_of_orthonormalBases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_eq_of_orthonormalBases

/-- info: 'SteklovLean.CovariantHessian.abs_laplacian_le_sqrt_two_hessianFrameNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.abs_laplacian_le_sqrt_two_hessianFrameNorm
/-- info: 'SteklovLean.CovariantHessian.hessian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_zero
/-- info: 'SteklovLean.CovariantHessian.hessian_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_eq_zero_of_notMem_tsupport
/-- info: 'SteklovLean.CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianFrameNorm_eq_zero_of_notMem_tsupport
/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm_zero
/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm_add_le
/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm_smul_le

/-- info: 'SteklovLean.CovariantHessian.hessianOpNorm_continuousOn_of_isometricCoordinates'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessianOpNorm_continuousOn_of_isometricCoordinates

/-- info: 'SteklovLean.CovariantHessian.hessian_continuousOn_apply_of_continuous_section'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CovariantHessian.hessian_continuousOn_apply_of_continuous_section

end AxiomCheck
