module

public import SteklovLean.RiemannianFluxRegularity
public import SteklovLean.InvariantFieldChartLimits
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.HalfSpaceW22Extension

@[expose] public section

/-! Local L² flux on the full boundary chart for the same intrinsic metric. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianWeakFluxL2
open RiemannianChartFlux InvariantFieldChartLimits
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The coordinate flux of the actual intrinsic metric and physical covector. -/
def flux (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G j z

/-- This flux is precisely the integrand of the physical coordinate equation. -/
theorem contraction (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (z : E) (ξ : Fin 2 → ℝ) :
    (∑ i, flux I b c G i z * ξ i) =
      RiemannianChartArea.area I b c ((extChartAt I c).symm z) *
        ∑ i, ∑ j, (chartGram I b c ((extChartAt I c).symm z))⁻¹ i j *
          G ((extChartAt I c).symm z)
            (chartFrameFib I c ((extChartAt I c).symm z) (b j)) * ξ i := by
  simp only [flux, fluxCoeff, gradientFieldChartReading,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

variable [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Actual flux coefficients are continuous on the full target, including its boundary. -/
theorem continuousOn_coefficient (c : M) (i j : Fin 2) :
    ContinuousOn (fun y ↦ fluxCoeff I b c i j ((extChartAt I c).symm y))
      (extChartAt I c).target :=
  (RiemannianFluxRegularity.regular I b c i j).continuousOn

/-- Retained physical chart readings in L2 imply flux L2 on every compact
subset of the full chart target, even when the compact meets the boundary. -/
theorem on_compact (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hG : ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 (μ.restrict K))
    (i : Fin 2) : MemLp (flux I b c G i) 2 (μ.restrict K) := by
  have hj (j : Fin 2) := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    (hG j) hK ((continuousOn_coefficient I b c i j).mono hKT)
  change MemLp (fun z ↦ ∑ j, fluxCoeff I b c i j ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G j z) 2 (μ.restrict K)
  have hh := (hj 0).add (hj 1)
  change MemLp (fun z ↦ fluxCoeff I b c i 0 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 0 z + fluxCoeff I b c i 1 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 1 z) 2 (μ.restrict K) at hh
  simpa only [Fin.sum_univ_two] using hh

/-- A compact full-target localization of intrinsic flux has a genuine global
plane L2 reading under the actual centered affine map. No global raw-flux bound. -/
theorem localized (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hG : ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 (μ.restrict K))
    (ψ : E → ℝ) (hψ : Continuous ψ) (L : E ≃L[ℝ] HalfSpaceW22Extension.CoordinatePlane)
    (a : HalfSpaceW22Extension.CoordinatePlane) (i : Fin 2) :
    MemLp ((K.indicator (fun y ↦ ψ y * flux I b c G i y)) ∘
      (AffineHaarWeakTransport.affine L a).symm) 2 volume := by
  have hf := on_compact I μ b c G hK hKT hG i
  let u := hf.toLp (flux I b c G i)
  have hr := CompactAffineL2Convergence.reading_ae μ volume L a hK ψ hψ u hf.coeFn_toLp
  exact (Lp.memLp (CompactAffineL2Convergence.reading μ volume L a hK ψ hψ u)).ae_eq hr


end SteklovLean.RiemannianWeakFluxL2

/-- info: 'SteklovLean.RiemannianWeakFluxL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakFluxL2.on_compact

/-- info: 'SteklovLean.RiemannianWeakFluxL2.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakFluxL2.localized

/-- info: 'SteklovLean.RiemannianWeakFluxL2.contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakFluxL2.contraction
