module

public import SteklovLean.RiemannianSmallBeltramiSolution
public import SteklovLean.RiemannianPositiveDilation
public import SteklovLean.RiemannianNoncriticalScalar
public import SteklovLean.BeltramiC1MatrixEquation
public import SteklovLean.FrozenNormalizedMetric
public import SteklovLean.BeltramiL2Resolvent
public import SteklovLean.BeltramiDistributionCompatibility
public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.BeltramiLocalH1Potential
public import SteklovLean.RiemannianBeltramiCoefficient
public import SteklovLean.BasisPairJacobian
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianNoncriticalMetricEquation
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


/-- Literal normalized ORIGINAL coefficient at its exact rescaled affine point. -/
def matrix (x : E)
    (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0) (t : ℝ) (z : ℂ) :=
  FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c)
    x (x+(normalizer I b c x h00).symm (t • z))

/-- SAME noncritical classical scalar satisfies the literal normalized
ORIGINAL metric compact-test equation, retaining all geometric witnesses. -/
theorem exists_noncritical_equation {x : E} (hx : x ∈ ClosableManifold.chartU I c)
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
            fderiv ℝ φ z (ComplexPlaneWeakMatrixTransport.complexDirection i))=0) := by
  obtain ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe⟩ :=
    RiemannianNoncriticalScalar.exists_noncritical_scalar I b c hx hρ
  let L := normalizer I b c x h00
  let P : ℂ → E := fun z ↦ x+L.symm (t • z)
  have hsource (y : E) (hy : y ∈ ClosableManifold.chartU I c) :
      (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hy)
  have hp0 : 0 < RiemannianHarmonicConformalChart.coefficient I b c x 0 0 :=
    (RiemannianChartFlux.flux_posDef I b c _ (hsource x hx)).diag_pos
  have hp (z : ℂ) (hz : z ∈ U) :
      (matrix I b c x h00 t z).PosDef ∧ (matrix I b c x h00 t z).det=1 :=
    FrozenNormalizedMetric.properties _ _ hp0
      (RiemannianChartFlux.flux_posDef I b c _ (hsource _ (hchart z hz)))
      (RiemannianChartFlux.det_fluxMatrix I b c _ (hsource _ (hchart z hz)))
  have hP : ContDiff ℝ ∞ P := by unfold P; fun_prop
  have hsmooth (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z ↦ matrix I b c x h00 t z i j) U := by
    have hA (k l : Fin 2) : ContDiffOn ℝ ∞
        (fun z ↦ RiemannianHarmonicConformalChart.coefficient I b c (P z) k l) U :=
      (RiemannianHarmonicConformalChart.coefficient_smooth I b c k l).comp hP.contDiffOn hchart
    unfold matrix FrozenSmallBeltrami.normalized ConjugateMetricMatrix.boundaryNormalizedMatrix
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
    fun_prop
  have heq := BeltramiC1MatrixEquation.weak_equation_c1 m h hsolve χ w hUo hχU hw huC haeu
    (matrix I b c x h00 t) (fun i j ↦ (hsmooth i j).continuousOn) (fun z hz ↦ (hp z hz).1)
    (fun z hz ↦ by have hs := (hp z hz).1.isHermitian.apply 0 1; simpa using hs)
    (fun z hz ↦ (hp z hz).2) hmatch
  exact ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,hchart,hmatch,
    hχc,hχU,hw,huC,haeu,hdu,hdupos,hduNe,hp,hsmooth,heq⟩
end SteklovLean.RiemannianNoncriticalMetricEquation
/-- info: 'SteklovLean.RiemannianNoncriticalMetricEquation.exists_noncritical_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNoncriticalMetricEquation.exists_noncritical_equation
