module

public import SteklovLean.CompactChartL2Transport

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompactChartConvergence
open CompactChartL2Transport ChartTransport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Raw compact L2 convergence passes to the inverse chart in Haar L2.
Measurability only almost everywhere suffices for all representatives. -/
theorem weighted (c : M) {rho : M → ℝ} (hrho : Continuous rho)
    (hpos : ∀ p, 0 < rho p) (t : ℝ) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (((Pointwise.riemannianMeasure I μ b).withDensity
      (Pointwise.wt rho t)).restrict ((extChartAt I c).symm '' K)))
    (hg : MemLp g 2 (((Pointwise.riemannianMeasure I μ b).withDensity
      (Pointwise.wt rho t)).restrict ((extChartAt I c).symm '' K)))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2
      (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict
        ((extChartAt I c).symm '' K))).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun y ↦ f n ((extChartAt I c).symm y) -
      g ((extChartAt I c).symm y)) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  have hLp : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply ht.congr
    intro n
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change f n x - g x = ((hf n).toLp (f n) : M → ℝ) x - (hg.toLp g : M → ℝ) x
    rw [hx, hy]
  let T := chartLpToHaarL2 I μ b c rho hrho hpos t hK hKT
  have h := tendsto_iff_dist_tendsto_zero.mp ((T.continuous.tendsto (hg.toLp g)).comp hLp)
  apply h.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  have hn := chartLpToHaarL2_toLp_coe_ae I μ b c hrho hpos t hK hKT (hf n)
  have h0 := chartLpToHaarL2_toLp_coe_ae I μ b c hrho hpos t hK hKT hg
  filter_upwards [hn, h0] with y hy hz
  change (T ((hf n).toLp (f n)) : E → ℝ) y - (T (hg.toLp g) : E → ℝ) y = _
  exact congrArg₂ (fun a b : ℝ ↦ a-b) hy hz

/-- The unweighted original Riemannian version provides both chart membership
and convergence, using only compact-local physical L2 hypotheses. -/
theorem original (c : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ((Pointwise.riemannianMeasure I μ b).restrict
      ((extChartAt I c).symm '' K)))
    (hg : MemLp g 2 ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))).toReal)
      atTop (𝓝 0)) :
    MemLp (fun y ↦ g ((extChartAt I c).symm y)) 2 (μ.restrict K) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦ f n ((extChartAt I c).symm y) -
      g ((extChartAt I c).symm y)) 2 (μ.restrict K)).toReal) atTop (𝓝 0) := by
  have hw : (Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt (fun _ : M ↦ 1) 0) =
      Pointwise.riemannianMeasure I μ b := by
    rw [Pointwise.wt_one]
    exact withDensity_one
  have hf' := hf
  have hg' := hg
  have ht' := ht
  rw [← hw] at hf' hg' ht'
  exact ⟨memLp_comp_symm_of_compactWeighted_memLp I μ b c continuous_const (fun _ ↦ zero_lt_one)
    0 hK hKT hg', weighted I μ b c continuous_const (fun _ ↦ zero_lt_one) 0 hK hKT hf' hg' ht'⟩

/-- Physical convergence on every compact supplies compact-local Haar L2
convergence throughout the chart target, with no global scalar L2 requirement. -/
theorem locally (c : M) {f : ℕ → M → ℝ} {g : M → ℝ}
    (hf : ∀ n (S : Set M), IsCompact S → MemLp (f n) 2
      ((Pointwise.riemannianMeasure I μ b).restrict S))
    (hg : ∀ S : Set M, IsCompact S → MemLp g 2 ((Pointwise.riemannianMeasure I μ b).restrict S))
    (ht : ∀ S : Set M, IsCompact S → Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2
      ((Pointwise.riemannianMeasure I μ b).restrict S)).toReal) atTop (𝓝 0)) :
    (∀ K : Set E, IsCompact K → K ⊆ (extChartAt I c).target →
      MemLp (fun y ↦ g ((extChartAt I c).symm y)) 2 (μ.restrict K)) ∧
    WeakDerivativeLimits.TendstoLocallyL2 μ (extChartAt I c).target
      (fun n y ↦ f n ((extChartAt I c).symm y)) (fun y ↦ g ((extChartAt I c).symm y)) := by
  have H (K : Set E) (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target) :=
    original I μ b c hK hKT
      (fun n ↦ hf n _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)))
      (hg _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)))
      (ht _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)))
  exact ⟨fun K hK hKT ↦ (H K hK hKT).1, fun K hK hKT ↦ (H K hK hKT).2⟩

end SteklovLean.CompactChartConvergence

/-- info: 'SteklovLean.CompactChartConvergence.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartConvergence.weighted

/-- info: 'SteklovLean.CompactChartConvergence.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartConvergence.original

/-- info: 'SteklovLean.CompactChartConvergence.locally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartConvergence.locally
