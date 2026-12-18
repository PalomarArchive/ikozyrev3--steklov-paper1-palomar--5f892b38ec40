module

public import SteklovLean.WeakFirstChartSemantics
public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.BasisPairJacobian

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.OriginalWeakFluxL2
open ImmersionFluxDerivatives InvariantFieldChartLimits
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : ImmersionCoordinates.C2Immersion (M := M) I)

/-- Actual coordinate flux of a covector for the original induced metric. -/
def flux (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (z : E) : ℝ :=
  ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G j z

/-- Every original weak differential has locally L2 coordinate flux; coefficient
boundedness is derived from the actual C1 induced coefficients on each compact. -/
theorem on_compact {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (c : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c)
    (i : Fin 2) : MemLp (flux b F c G i) 2 (μ.restrict K) := by
  have hj (j : Fin 2) := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
    ((hG c j).2 K hK hKU).2 hK
    ((ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b c i j).continuousOn.mono hKU)
  change MemLp (fun z ↦ ∑ j, fluxCoeff F b c i j ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G j z) 2 (μ.restrict K)
  have hh := (hj 0).add (hj 1)
  change MemLp (fun z ↦ fluxCoeff F b c i 0 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 0 z + fluxCoeff F b c i 1 ((extChartAt I c).symm z) *
    gradientFieldChartReading I b c G 1 z) 2 (μ.restrict K) at hh
  simpa only [Fin.sum_univ_two] using hh

/-- A compact cutoff and the actual basis transport turn the original local flux
into a global plane L2 function, without global L2 assumptions on its raw reading. -/
theorem localized_pair {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    (hG : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)
    (c : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I c)
    (ψ : E → ℝ) (hψ : Continuous ψ) (i : Fin 2) :
    MemLp ((K.indicator (fun z ↦ ψ z * flux b F c G i z)) ∘
      (BasisPairJacobian.toPair b).symm) 2 (volume : Measure (ℝ × ℝ)) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have hf := on_compact μ b F hG c hK hKU i
  let u := hf.toLp (flux b F c G i)
  have hr := CompactAffineL2Convergence.reading_ae μ volume (BasisPairJacobian.toPair b)
    0 hK ψ hψ u hf.coeFn_toLp
  have hm := (Lp.memLp (CompactAffineL2Convergence.reading μ volume
    (BasisPairJacobian.toPair b) 0 hK ψ hψ u)).ae_eq hr
  simpa only [Function.comp_def, AffineHaarWeakTransport.affine_symm_apply, sub_zero] using hm

/-- Contracting this flux is exactly the area-weighted inverse-metric integrand
of the original coordinate equation. -/
theorem contraction (c : M) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (z : E) (ξ : Fin 2 → ℝ) :
    (∑ i, flux b F c G i z * ξ i) =
      ImmersionChartFlux.area F b c ((extChartAt I c).symm z) *
        ∑ i, ∑ j, (ImmersionChartFlux.gram F b c ((extChartAt I c).symm z))⁻¹ i j *
          G ((extChartAt I c).symm z)
            (chartFrameFib I c ((extChartAt I c).symm z) (b j)) * ξ i := by
  simp only [flux, fluxCoeff, gradientFieldChartReading,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

end SteklovLean.OriginalWeakFluxL2

/-- info: 'SteklovLean.OriginalWeakFluxL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalWeakFluxL2.on_compact

/-- info: 'SteklovLean.OriginalWeakFluxL2.localized_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalWeakFluxL2.localized_pair

/-- info: 'SteklovLean.OriginalWeakFluxL2.contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalWeakFluxL2.contraction
