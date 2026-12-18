module

public import SteklovLean.RiemannianInteriorEnergyEstimate
public import SteklovLean.LinearWeakSecondTransport
public import SteklovLean.LocalWeakSecondCutoff
public import SteklovLean.NestedInteriorCutoffs

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.RiemannianModelSecondWeak
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)



/-- Return the constructed pair-coordinate second weak derivative to the
intrinsic model chart. The scalar and first reading simplify exactly. -/
theorem on_region (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    {U : Set E} {J : ℝ × ℝ → ℝ} (i k : Fin 2)
    (H : WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 volume
      ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair b).symm)
      (RiemannianInteriorEnergyEstimate.raw_first I b c G i) J
      (BasisPairJacobian.toPair b (b i)) (BasisPairJacobian.toPair b (b k))
      (BasisPairJacobian.toPair b '' U)) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G i)
      (J ∘ BasisPairJacobian.toPair b) (b i) (b k) U := by
  have ht := LinearWeakSecondTransport.second volume μ (BasisPairJacobian.toPair b).symm H
  simpa only [RiemannianInteriorEnergyEstimate.raw_first, Function.comp_def,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ← Set.image_comp, Set.image_id'] using ht

/-- Actual compact localization of model-chart second weak data yields a
global L2 jet with both complete Leibniz correction terms. No global raw
integrability or global raw derivative identity is assumed. -/
theorem localized (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (H : ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 volume
      ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair b).symm)
      (RiemannianInteriorEnergyEstimate.raw_first I b c G i) (J i k)
      (BasisPairJacobian.toPair b (b i)) (BasisPairJacobian.toPair b (b k))
      (BasisPairJacobian.toPair b '' U))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (i k : Fin 2) :
    let f0 := ClosableManifold.chartRep I c f
    let g0 := InvariantFieldChartLimits.gradientFieldChartReading I b c G
    let h0 := J i k ∘ BasisPairJacobian.toPair b
    WeakDeriv.HasWeakSecondLineDerivAt μ (fun x ↦ ψ x*f0 x)
      (LocalWeakSecondCutoff.first ψ f0 (g0 i) (b i))
      (LocalWeakSecondCutoff.second ψ f0 (g0 i) (g0 k) h0 (b i) (b k)) (b i) (b k) ∧
    MemLp (fun x ↦ ψ x*f0 x) 2 μ ∧
    MemLp (LocalWeakSecondCutoff.first ψ f0 (g0 i) (b i)) 2 μ ∧
    MemLp (LocalWeakSecondCutoff.second ψ f0 (g0 i) (g0 k) h0 (b i) (b k)) 2 μ := by
  have Hmodel := fun i k ↦ on_region I b c μ i k (H i k)
  have Hw : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
      (InvariantFieldChartLimits.gradientFieldChartReading I b c G k) (b k) U :=
    ⟨(Hmodel k k).1.1, fun K hK hKU ↦
      ⟨((Hmodel k k).2 K hK hKU).1, ((Hmodel k k).2 K hK hKU).2.1⟩⟩
  exact LocalWeakSecondCutoff.global_jet hU (Hmodel i k) Hw hψ hc hs

/-- A cutoff and its global second weak jet are constructed for every
compact inner region. All three readings agree exactly with the original
model readings there; no cutoff or global regularity is supplied as a premise. -/
theorem exists_localized (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (H : ∀ i k, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 volume
      ((ClosableManifold.chartRep I c f) ∘ (BasisPairJacobian.toPair b).symm)
      (RiemannianInteriorEnergyEstimate.raw_first I b c G i) (J i k)
      (BasisPairJacobian.toPair b (b i)) (BasisPairJacobian.toPair b (b k))
      (BasisPairJacobian.toPair b '' U)) :
    let f0 := ClosableManifold.chartRep I c f
    let g0 := InvariantFieldChartLimits.gradientFieldChartReading I b c G
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ∀ i k : Fin 2,
        let h0 := J i k ∘ BasisPairJacobian.toPair b
        let f1 := fun x ↦ ψ x*f0 x
        let g1 := LocalWeakSecondCutoff.first ψ f0 (g0 i) (b i)
        let h1 := LocalWeakSecondCutoff.second ψ f0 (g0 i) (g0 k) h0 (b i) (b k)
        WeakDeriv.HasWeakSecondLineDerivAt μ f1 g1 h1 (b i) (b k) ∧
        MemLp f1 2 μ ∧ MemLp g1 2 μ ∧ MemLp h1 2 μ ∧
        EqOn f1 f0 K ∧ EqOn g1 (g0 i) K ∧ EqOn h1 h0 K := by
  obtain ⟨ψ, hψ, hc, hs, hone, _⟩ := NestedInteriorCutoffs.bounded hK hU hKU
  refine ⟨ψ, hψ, hc, hs, ?_⟩
  intro i k
  obtain ⟨hw, hf, hg, hh⟩ := localized I b c μ hU H hψ hc hs i k
  refine ⟨hw, hf, hg, hh, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [(hone x hx).eq_of_nhds, one_mul]
  · intro x hx
    exact LocalWeakSecondCutoff.first_eq_of_eventually_one _ _ _ (hone x hx)
  · intro x hx
    exact LocalWeakSecondCutoff.second_eq_of_eventually_one _ _ _ _ _ _ (hone x hx)

end SteklovLean.RiemannianModelSecondWeak

/-- info: 'SteklovLean.RiemannianModelSecondWeak.on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianModelSecondWeak.on_region

/-- info: 'SteklovLean.RiemannianModelSecondWeak.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianModelSecondWeak.localized

/-- info: 'SteklovLean.RiemannianModelSecondWeak.exists_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianModelSecondWeak.exists_localized
