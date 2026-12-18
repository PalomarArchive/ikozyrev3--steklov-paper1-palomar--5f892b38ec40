module

public import SteklovLean.OriginalWeakFluxL2
public import SteklovLean.CompactChartConvergence

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalCoordinateLoadL2
open ImmersionCoordinates ImmersionChartFlux
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I)

/-- The true area density is continuous on each compact chart piece. -/
theorem area_continuous (c : M) {K : Set E} (hKT : K ⊆ (extChartAt I c).target) :
    ContinuousOn (fun z ↦ area F b c ((extChartAt I c).symm z)) K := by
  intro z hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT hz)
  exact (contMDiffAt_area F b c _ hp).continuousAt.comp_continuousWithinAt
    (((continuousOn_extChartAt_symm c).mono hKT) z hz)

/-- Every original compact L2 load gives a locally L2 area-weighted coordinate source.
The indicator is the literal source used in the geometric Poisson solution. -/
theorem on_compact {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :
    MemLp (fun z ↦ area F b c ((extChartAt I c).symm z) *
      (S.indicator ρ) ((extChartAt I c).symm z)) 2 (μ.restrict K) := by
  have hglobal : MemLp (S.indicator ρ) 2 (Pointwise.riemannianMeasure I μ b) :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hρ
  have hl := hglobal.restrict (s := (extChartAt I c).symm '' K)
  have ht : Tendsto (fun _ : ℕ ↦ (eLpNorm (fun x ↦
      (S.indicator ρ) x - (S.indicator ρ) x) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))).toReal)
      atTop (𝓝 0) := by simp
  have hm := (CompactChartConvergence.original I μ b c hK hKT
    (fun _ : ℕ ↦ hl) hl ht).1
  exact WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hm hK
    (area_continuous b F c hKT)

/-- Cutoff and the actual basis conversion produce a global plane L2 source. -/
theorem localized_pair {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (c : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (ψ : E → ℝ) (hψ : Continuous ψ) :
    MemLp ((K.indicator (fun z ↦ ψ z * (area F b c ((extChartAt I c).symm z) *
      (S.indicator ρ) ((extChartAt I c).symm z)))) ∘ (BasisPairJacobian.toPair b).symm)
      2 (volume : Measure (ℝ × ℝ)) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have hf := on_compact μ b F hS hρ c hK hKT
  let u := hf.toLp _
  have hr := CompactAffineL2Convergence.reading_ae μ volume (BasisPairJacobian.toPair b)
    0 hK ψ hψ u hf.coeFn_toLp
  have hm := (Lp.memLp (CompactAffineL2Convergence.reading μ volume
    (BasisPairJacobian.toPair b) 0 hK ψ hψ u)).ae_eq hr
  simpa only [Function.comp_def, AffineHaarWeakTransport.affine_symm_apply, sub_zero] using hm

end SteklovLean.OriginalCoordinateLoadL2

/-- info: 'SteklovLean.OriginalCoordinateLoadL2.area_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCoordinateLoadL2.area_continuous

/-- info: 'SteklovLean.OriginalCoordinateLoadL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCoordinateLoadL2.on_compact

/-- info: 'SteklovLean.OriginalCoordinateLoadL2.localized_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCoordinateLoadL2.localized_pair
