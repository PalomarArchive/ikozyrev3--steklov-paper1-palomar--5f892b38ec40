module

public import SteklovLean.DivergenceHarmonicConformalChart
public import SteklovLean.RiemannianSmoothNoncriticalEquation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianNormalizedConformalChart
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
theorem exists_normalized_conformal_chart {x : E} (hx : x ∈ ClosableManifold.chartU I c)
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
        (ComplexPlaneWeakMatrixTransport.complexDirection i)) = 0) ∧ ∃ (r : ℝ) (v : ℂ → ℝ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)),
      0 < r ∧ Metric.ball (0:ℂ) r ⊆ U ∧ (0:ℂ) ∈ e.source ∧
      e.source ⊆ Metric.ball (0:ℂ) r ∧ (∀ z, e z = (u z,v z)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z ∈ e.source,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm Complex.basisOneI
          (DivergenceHarmonicConformalChart.flux Complex.basisOneI (matrix I b c x h00 t) u) z) z ∧
        (∀ j : Fin 2, fderiv ℝ e z (Complex.basisOneI j) =
          (DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z 0 j,
           DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z 1 j)) ∧
        0 < (DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z).det ∧
        (DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z).det⁻¹ •
          (DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z *
            matrix I b c x h00 t z *
            (DivergenceHarmonicConformalChart.pairMatrix Complex.basisOneI u v z).transpose) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq,hu,hdiv⟩ :=
    RiemannianSmoothNoncriticalEquation.exists_smooth_noncritical_equation I b c hx hρ
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hb (i : Fin 2) : Complex.basisOneI i = ComplexPlaneWeakMatrixTransport.complexDirection i := by
    fin_cases i <;> simp [Complex.coe_basisOneI,ComplexPlaneWeakMatrixTransport.complexDirection]
  have hdiv' : ∀ z ∈ Metric.ball (0:ℂ) r,
      (∑ i : Fin 2, fderiv ℝ
        (DivergenceHarmonicConformalChart.flux Complex.basisOneI (matrix I b c x h00 t) u i)
        z (Complex.basisOneI i))=0 := by
    intro z hz
    have hf (i : Fin 2) :
        DivergenceHarmonicConformalChart.flux Complex.basisOneI (matrix I b c x h00 t) u i =
        (fun y : ℂ ↦ ∑ j : Fin 2, matrix I b c x h00 t y i j *
          fderiv ℝ u y (ComplexPlaneWeakMatrixTransport.complexDirection j)) := by
      funext y
      simp only [DivergenceHarmonicConformalChart.flux,hb]
    simp_rw [hf,hb]
    exact hdiv z (hsub hz)
  have hpos (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) r) (d : Fin 2 → ℝ) (hd : d ≠ 0) :
      0 < ∑ i, ∑ j, d i * matrix I b c x h00 t z i j * d j := by
    have H := (hp z (hsub hz)).1.dotProduct_mulVec_pos hd
    simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,star_trivial,mul_assoc] using H
  have hdz : (fun j ↦ fderiv ℝ u (0:ℂ) (Complex.basisOneI j)) ≠ 0 := by
    intro H
    have H0 := congrFun H (0:Fin 2)
    have Hpos := hdupos 0 h0U
    simp only [Complex.coe_basisOneI,Matrix.cons_val_zero,Pi.zero_apply] at H0
    linarith
  obtain ⟨v,e,hze,heball,he,hce,hci,hread⟩ :=
    DivergenceHarmonicConformalChart.exists_smooth_chart Complex.basisOneI
      Metric.isOpen_ball (convex_ball (0:ℂ) r)
      (fun i j ↦ (hsmooth i j).mono hsub) hu.contDiffOn
      (fun z hz ↦ by have H := (hp z (hsub hz)).1.isHermitian.apply 0 1; simpa using H)
      (fun z hz ↦ (hp z (hsub hz)).2) hpos hdiv'
      (Metric.mem_ball_self hr) hdz
  exact ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq,hu,hdiv,
    r,v,e,hr,hsub,hze,heball,he,hce,hci,hread⟩
end SteklovLean.RiemannianNormalizedConformalChart
/-- info: 'SteklovLean.RiemannianNormalizedConformalChart.exists_normalized_conformal_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNormalizedConformalChart.exists_normalized_conformal_chart
