module

public import SteklovLean.RiemannianSmoothConormal
public import SteklovLean.ConformalBoundedDirichletOperator

@[expose] public section

/-! # Physical smooth normal trace for an explicitly supplied metric

The same metric determines both harmonicity and the outward unit conormal.
The output belongs to the actual coordinate-smooth boundary carrier.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalSmoothNormalTrace

open FullChartAffineWeakJet ConformalSmoothBoundaryData ConformalSmoothHarmonicSpace
open ConformalDirichletModelTransport ConformalBoundedDirichletOperator
open FinitePunctureConformalHarmonicity

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A literal scalar normal derivative with the metric supplied explicitly.
The representative is defined everywhere, with geometric meaning on the boundary. -/
def normalDerivativeRaw
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    [IsManifold I ∞ M]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace I q)) (f : M → ℝ) (q : M) : ℝ :=
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  mvfderiv I f q (RiemannianChartConormal.conormal I (halfSpaceBasis e) q q)

/-- Identifying the model transports the proved smoothness theorem together
with the explicit metric, rather than assuming smooth normal data. -/
theorem isSmoothBoundaryData_normalDerivativeRaw
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    [IsManifold I ∞ M]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace I q))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ConformalSmoothBoundaryExtension.IsSmoothBoundaryData e
      (normalDerivativeRaw I e g f) := by
  subst I
  letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact RiemannianSmoothConormal.isSmoothBoundaryData_normalDerivativeRaw e hf

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- Physical normal derivative on the literal boundary, for the given metric. -/
def normalDerivative
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (f : M → ℝ) (q : (𝓡∂ 2).boundary M) : ℝ :=
  normalDerivativeRaw (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _) g f q.1

/-- Every smooth scalar has a genuinely smooth physical normal trace. -/
theorem normalDerivative_mem
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    normalDerivative g f ∈ smoothBoundaryData := by
  have hs := isSmoothBoundaryData_normalDerivativeRaw (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm g hf
  letI : IsManifold ((𝓡∂ 2).transContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))) ∞ M := by
    rw [trans_refl_eq]
    infer_instance
  apply hs.congr (ContinuousLinearEquiv.refl ℝ _)
  rw [trans_refl_eq]
  intro q hq
  exact (zeroExtension_at_boundary (normalDerivative g f) ⟨q, hq⟩).symm

/-- Normal trace is linear on all actual smooth harmonic functions.
The metric here is exactly the one used to define their harmonicity. -/
def harmonicNormalTrace
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g) →ₗ[ℝ] smoothBoundaryData (M := M) where
  toFun u := ⟨normalDerivative g u.1, normalDerivative_mem g u.property.1⟩
  map_add' u v := by
    apply Subtype.ext
    funext q
    change normalDerivative g (u.1 + v.1) q = normalDerivative g u.1 q + normalDerivative g v.1 q
    unfold normalDerivative normalDerivativeRaw
    rw [mvfderiv_add (u.property.1.mdifferentiable (by simp) q.1)
      (v.property.1.mdifferentiable (by simp) q.1)]
    rfl
  map_smul' a u := by
    apply Subtype.ext
    funext q
    change normalDerivative g (a • u.1) q = a * normalDerivative g u.1 q
    unfold normalDerivative normalDerivativeRaw
    change (mvfderiv (𝓡∂ 2) ((fun _ : M ↦ a) * u.1) q.1) _ = _
    rw [mvfderiv_mul mdifferentiableAt_const (u.property.1.mdifferentiable (by simp) q.1),
      mvfderiv_const]
    simp

/-- Restriction of the physical normal trace to bounded harmonic functions. -/
def normalTrace
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) :
    boundedHarmonicSpace (metricAtOne g) →ₗ[ℝ] smoothBoundaryData (M := M) :=
  (harmonicNormalTrace g).comp (Submodule.inclusion inf_le_left)

@[simp] theorem normalTrace_apply
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (u : boundedHarmonicSpace (metricAtOne g)) (q : (𝓡∂ 2).boundary M) :
    (normalTrace g u).1 q = normalDerivative g u.1 q := rfl

end SteklovLean.ConformalSmoothNormalTrace

/-- info: 'SteklovLean.ConformalSmoothNormalTrace.normalDerivative_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothNormalTrace.normalDerivative_mem

/-- info: 'SteklovLean.ConformalSmoothNormalTrace.normalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothNormalTrace.normalTrace
