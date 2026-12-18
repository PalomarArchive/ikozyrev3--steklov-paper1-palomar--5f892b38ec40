module

public import SteklovLean.RiemannianNoncriticalMetricEquation
public import SteklovLean.BeltramiSameScalarSmooth
public import SteklovLean.SmoothWeakFluxDivergence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianSmoothNoncriticalEquation
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)



open RiemannianSmallBeltramiSolution TemperedDistribution


open RiemannianNoncriticalMetricEquation
theorem exists_smooth_noncritical_equation {x : E} (hx : x ∈ ClosableManifold.chartU I c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0)
      (t : ℝ) (m : 𝓢(ℂ,ℂ)) (h : PlaneL2) (g : ℂ →ᵇ ℂ) (U : Set ℂ)
      (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2) (u : ℂ → ℝ),
      0 < t ∧ t < ρ ∧ HasCompactSupport (m : ℂ → ℂ) ∧
      BeltramiH2Multiplication.bound m < 1 ∧
      MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume ∧
      ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z))) ∧
      IsOpen U ∧ (0:ℂ) ∈ U ∧
      (∀ z ∈ U, x+(normalizer I b c x h00).symm (t • z) ∈ ClosableManifold.chartU I c) ∧
      (∀ z ∈ U, m z=DetOneBeltrami.mu
        (FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c)
          x (x+(normalizer I b c x h00).symm (t • z)))) ∧
      HasCompactSupport (χ : ℂ → ℂ) ∧ (∀ z ∈ U,χ z=1) ∧
      smulLeftCLM ℂ (χ : ℂ → ℂ) (BeltramiTemperedPrimitive.primitive h) = Lp.toTemperedDistribution w ∧
      ContDiff ℝ 1 u ∧ (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u ∧
      (∀ z ∈ U,fderiv ℝ u z (1:ℂ)=1+(g z).re) ∧
      (∀ z ∈ U,0<fderiv ℝ u z (1:ℂ)) ∧ (∀ z ∈ U,fderiv ℝ u z ≠ 0) ∧
      (∀ z ∈ U,(matrix I b c x h00 t z).PosDef ∧ (matrix I b c x h00 t z).det=1) ∧
      (∀ i j : Fin 2,ContDiffOn ℝ ∞ (fun z ↦ matrix I b c x h00 t z i j) U) ∧
      (∀ φ : ℂ → ℝ,ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        Integrable (fun z ↦ ∑ i : Fin 2,
          (∑ j : Fin 2,matrix I b c x h00 t z i j *
            fderiv ℝ u z (ComplexPlaneWeakMatrixTransport.complexDirection j)) *
            fderiv ℝ φ z (ComplexPlaneWeakMatrixTransport.complexDirection i)) ∧
        (∫ z : ℂ,∑ i : Fin 2,
          (∑ j : Fin 2,matrix I b c x h00 t z i j *
            fderiv ℝ u z (ComplexPlaneWeakMatrixTransport.complexDirection j)) *
            fderiv ℝ φ z (ComplexPlaneWeakMatrixTransport.complexDirection i))=0) ∧ ContDiff ℝ ∞ u ∧
      (∀ z ∈ U, (∑ i : Fin 2, fderiv ℝ
        (fun y : ℂ ↦ ∑ j : Fin 2, matrix I b c x h00 t y i j *
          fderiv ℝ u y (ComplexPlaneWeakMatrixTransport.complexDirection j)) z
        (ComplexPlaneWeakMatrixTransport.complexDirection i)) = 0) := by
  obtain ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq⟩ :=
    RiemannianNoncriticalMetricEquation.exists_noncritical_equation I b c hx hρ
  have hu : ContDiff ℝ ∞ u :=
    BeltramiSameScalarSmooth.contDiff m hmc hbound h hh hsolve χ hχc w hw u huC.continuous haeu
  let flux : Fin 2 → ℂ → ℝ := fun i z ↦ ∑ j : Fin 2,
    matrix I b c x h00 t z i j * fderiv ℝ u z (ComplexPlaneWeakMatrixTransport.complexDirection j)
  have hflux (i : Fin 2) : ContDiffOn ℝ ∞ (flux i) U := by
    apply ContDiffOn.sum
    intro j _
    exact (hsmooth i j).mul
      ((hu.contDiffOn.fderiv_of_isOpen hUo (by simp)).clm_apply contDiffOn_const)
  have hdiv := SmoothWeakFluxDivergence.divergence_eq_zero
    ComplexPlaneWeakMatrixTransport.complexDirection hUo
    (fun i ↦ (hflux i).of_le (by simp))
    (fun φ hφ hc ht ↦ (heq φ hφ hc ht).2)
  exact ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq,hu,hdiv⟩
end SteklovLean.RiemannianSmoothNoncriticalEquation
/-- info: 'SteklovLean.RiemannianSmoothNoncriticalEquation.exists_smooth_noncritical_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothNoncriticalEquation.exists_smooth_noncritical_equation
