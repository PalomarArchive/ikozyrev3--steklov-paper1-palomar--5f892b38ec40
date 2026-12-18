module

public import SteklovLean.OriginalWeakFluxL2
public import SteklovLean.OriginalCoordinateLoadL2
public import SteklovLean.HalfSpaceW22Extension
public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.BasisPairJacobian

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryWeakFluxL2
open ImmersionFluxDerivatives InvariantFieldChartLimits OriginalWeakFluxL2
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : ImmersionCoordinates.C2Immersion (M := M) I)

/-- Actual flux coefficients are continuous on the full target, including its boundary. -/
theorem continuousOn_coefficient (c : M) (i j : Fin 2) :
    ContinuousOn (fun y ↦ fluxCoeff F b c i j ((extChartAt I c).symm y))
      (extChartAt I c).target := by
  intro y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  exact (contMDiffAt_fluxCoeff F b c _ hp i j).continuousAt.comp_continuousWithinAt
    (continuousOn_extChartAt_symm c y hy)

/-- Retained original chart readings in L2 imply flux L2 on every compact
subset of the full chart target, even when the compact meets the boundary. -/
theorem on_compact (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hG : ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 (μ.restrict K))
    (i : Fin 2) : MemLp (flux b F c G i) 2 (μ.restrict K) := by
  have hj (j : Fin 2) := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    (hG j) hK ((continuousOn_coefficient b F c i j).mono hKT)
  change MemLp (fun z ↦ ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G j z) 2 (μ.restrict K)
  have hh := (hj 0).add (hj 1)
  change MemLp (fun z ↦ fluxCoeff F b c i 0 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 0 z + fluxCoeff F b c i 1 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 1 z) 2 (μ.restrict K) at hh
  simpa only [Fin.sum_univ_two] using hh

/-- A compact full-target localization of original flux has a genuine global
plane L2 reading under the actual centered affine map. No global raw-flux bound. -/
theorem localized (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hG : ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 (μ.restrict K))
    (ψ : E → ℝ) (hψ : Continuous ψ) (L : E ≃L[ℝ] HalfSpaceW22Extension.CoordinatePlane)
    (a : HalfSpaceW22Extension.CoordinatePlane) (i : Fin 2) :
    MemLp ((K.indicator (fun y ↦ ψ y * flux b F c G i y)) ∘
      (AffineHaarWeakTransport.affine L a).symm) 2 volume := by
  have hf := on_compact μ b F c G hK hKT hG i
  let u := hf.toLp (flux b F c G i)
  have hr := CompactAffineL2Convergence.reading_ae μ volume L a hK ψ hψ u hf.coeFn_toLp
  exact (Lp.memLp (CompactAffineL2Convergence.reading μ volume L a hK ψ hψ u)).ae_eq hr

/-- The original compact L2 load has the same global affine-coordinate
localization as the flux, including full-target boundary compacts. -/
theorem localized_load {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : Continuous ψ) (L : E ≃L[ℝ] HalfSpaceW22Extension.CoordinatePlane)
    (a : HalfSpaceW22Extension.CoordinatePlane) :
    MemLp ((K.indicator (fun y ↦ ψ y * (ImmersionChartFlux.area F b c ((extChartAt I c).symm y) *
      (S.indicator ρ) ((extChartAt I c).symm y)))) ∘
      (AffineHaarWeakTransport.affine L a).symm) 2 volume := by
  have hf := OriginalCoordinateLoadL2.on_compact μ b F hS hρ c hK hKT
  let u := hf.toLp _
  have hr := CompactAffineL2Convergence.reading_ae μ volume L a hK ψ hψ u hf.coeFn_toLp
  exact (Lp.memLp (CompactAffineL2Convergence.reading μ volume L a hK ψ hψ u)).ae_eq hr

end SteklovLean.BoundaryWeakFluxL2

/-- info: 'SteklovLean.BoundaryWeakFluxL2.continuousOn_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakFluxL2.continuousOn_coefficient

/-- info: 'SteklovLean.BoundaryWeakFluxL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakFluxL2.on_compact

/-- info: 'SteklovLean.BoundaryWeakFluxL2.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakFluxL2.localized

/-- info: 'SteklovLean.BoundaryWeakFluxL2.localized_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWeakFluxL2.localized_load
