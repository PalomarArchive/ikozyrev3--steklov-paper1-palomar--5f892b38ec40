module

public import SteklovLean.WeakW12ChartReadings

@[expose] public section

/-! # Reverse compact chart estimates for the original full weak W12 norm
The compact chart target may meet the model boundary. The actual weighted
measure and chart frame control arbitrary weak inputs without C1 hypotheses.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12CompactNorm
open WeakW12Carrier WeakW12Quadratic GenuineWeakW22 WeakW12ChartReadings
open CompactChartL2Transport ChartTransport InvariantFieldChartLimits
open InvariantWeakCoefficientBounds RiemannianGradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (c : M) {rho : M → ℝ} (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)

include hrho hpos hK hKT

/-- One geometric constant controls the original weighted L2 term of every
measurable finite-energy scalar supported on the full compact chart piece.
Only a.e. measurability is used; the real norm comparison has a finite RHS. -/
theorem exists_weighted_term_le_chart (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ,
      MemLp f 2 ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)) →
      (∀ p, p ∉ (extChartAt I c).symm '' K → f p = 0) →
      weakLpTerm f ((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)) ≤
        C * weakLpTerm (fun y ↦ f ((extChartAt I c).symm y)) (μ.restrict K) := by
  obtain ⟨D, _, hdom⟩ := chartWeightedMeasure_restrict_le_smul I μ b c hrho hpos t hK hKT
  let a : ℝ≥0∞ := (ENNReal.ofReal D) ^ (1 / (2 : ℝ≥0∞)).toReal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨a.toReal, ENNReal.toReal_nonneg, fun f hf hs ↦ ?_⟩
  let S := (extChartAt I c).symm '' K
  let ν := (Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)
  let νc := (chartWeightedMeasure I μ b c rho t).restrict K
  have hsup : support f ⊆ S := by
    intro p hp
    by_contra hn
    exact hp (hs p hn)
  have hread := memLp_comp_symm_of_compactWeighted_memLp I μ b c hrho hpos t hK hKT
    (hf.restrict S)
  have hcmp : eLpNorm (fun y ↦ f ((extChartAt I c).symm y)) 2 νc ≤
      a * eLpNorm (fun y ↦ f ((extChartAt I c).symm y)) 2 (μ.restrict K) :=
    eLpNorm_le_of_measure_le_smul hdom
  have he : eLpNorm (f ∘ chartPull I c) 2 νc =
      eLpNorm (fun y ↦ f ((extChartAt I c).symm y)) 2 νc := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    simp only [comp_apply, chartPull_eqOn c (hKT hy)]
  have hfull : eLpNorm f 2 ν = eLpNorm (fun y ↦ f ((extChartAt I c).symm y)) 2 νc := by
    rw [← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hsup,
      ← eLpNorm_comp_measurePreserving (hf.restrict S).aestronglyMeasurable
        (chartPull_measurePreserving_compactWeighted I μ b c hrho.measurable t hK hKT)]
    exact he
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ha hread.eLpNorm_ne_top) hcmp
  change (eLpNorm f 2 ν).toReal ≤ a.toReal * _
  rw [hfull]
  simpa only [ENNReal.toReal_mul, weakLpTerm] using hreal

/-- The weighted physical `L²` term restricted to a compact chart piece is controlled by the
ordinary Haar `L²` term on its coordinate image.  This is the localized form needed for finite
partitions: applying the supported estimate to the indicator of the physical compact removes any
global support hypothesis from the original function. -/
theorem exists_weighted_restrict_le_chart {S : Set M} (hS : IsCompact S)
    (hSs : S ⊆ (extChartAt I c).source) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ,
      MemLp f 2
        (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict S) →
      weakLpTerm f
          (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)).restrict S) ≤
        C * weakLpTerm (fun y ↦ f ((extChartAt I c).symm y))
          (μ.restrict (extChartAt I c '' S)) := by
  let K : Set E := extChartAt I c '' S
  have hK : IsCompact K := hS.image_of_continuousOn
    ((continuousOn_extChartAt c).mono hSs)
  have hKT : K ⊆ (extChartAt I c).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (extChartAt I c).map_source (hSs hp)
  obtain ⟨C, hC, hbound⟩ :=
    exists_weighted_term_le_chart I μ b c hrho hpos hK hKT t
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  let ν := (Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt rho t)
  let g : M → ℝ := S.indicator f
  have hg : MemLp g 2 ν :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hf
  have hsupport : ∀ p, p ∉ (extChartAt I c).symm '' K → g p = 0 := by
    intro p hp
    by_cases hpS : p ∈ S
    · exfalso
      apply hp
      refine ⟨extChartAt I c p, ⟨p, hpS, rfl⟩, ?_⟩
      exact (extChartAt I c).left_inv (hSs hpS)
    · simp [g, Set.indicator_of_notMem hpS]
  have hb := hbound g hg hsupport
  have hleft : weakLpTerm g ν = weakLpTerm f (ν.restrict S) := by
    simp only [weakLpTerm, g]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet.nullMeasurableSet]
  have hright : weakLpTerm
      (fun y ↦ g ((extChartAt I c).symm y)) (μ.restrict K) =
      weakLpTerm (fun y ↦ f ((extChartAt I c).symm y)) (μ.restrict K) := by
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rcases hy with ⟨p, hpS, rfl⟩
    rw [(extChartAt I c).left_inv (hSs hpS)]
    simp [g, hpS]
  rw [hleft, hright] at hb
  exact hb

/-- The first chart readings of an arbitrary full weak input are finite in
the actual Haar measure on the compact, including pieces meeting the boundary. -/
theorem first_memLp (u : Carrier I μ b rho δ) (i : Fin 2) :
    MemLp (gradientFieldChartReading I b c (raw I μ b u).2 i) 2 (μ.restrict K) :=
  (Lp.memLp (gradientToHaarL2 I μ b c i hrho hpos hK hKT u)).ae_eq
    (gradientToHaarL2_coe_ae I μ b c i hrho hpos hK hKT u)

/-- The actual chart scalar of an arbitrary full weak input is also finite. -/
theorem value_memLp (u : Carrier I μ b rho δ) :
    MemLp (fun y ↦ (raw I μ b u).1 ((extChartAt I c).symm y)) 2 (μ.restrict K) :=
  memLp_comp_symm_of_compactWeighted_memLp I μ b c hrho hpos (2 * δ) hK hKT
    ((data I μ b u).value_mem.restrict _)

/-- The original physical covector energy is bounded by its two actual chart
readings, uniformly over every full weak input with that compact support. -/
theorem exists_covector_term_le_chart (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Carrier I μ b rho δ,
      (∀ p, p ∉ (extChartAt I c).symm '' K → (raw I μ b u).2 p = 0) →
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ≤
        C * (weakLpTerm (gradientFieldChartReading I b c (raw I μ b u).2 0) (μ.restrict K) +
          weakLpTerm (gradientFieldChartReading I b c (raw I μ b u).2 1) (μ.restrict K)) := by
  obtain ⟨A, hA, hweighted⟩ := exists_weighted_term_le_chart I μ b c hrho hpos hK hKT (2 * δ + 2)
  have hS := compact_piece_source I c hK hKT
  obtain ⟨D, hD, hframe⟩ := exists_uniform_coord_bound
    (trivializationAt E (TangentSpace I (M := M)) c) b hS.1
    (show (extChartAt I c).symm '' K ⊆ (chartAt H c).source by
      simpa only [extChartAt_source] using hS.2)
  refine ⟨A * D, mul_nonneg hA hD, fun u hs ↦ ?_⟩
  let g := fun i ↦ gradientFieldChartReading I b c (raw I μ b u).2 i
  let q := fun i y ↦ ‖g i y‖
  have hg := first_memLp I μ b c hrho hpos hK hKT u
  have hsum : MemLp (D • (q 0 + q 1)) 2 (μ.restrict K) :=
    ((hg 0).norm.add (hg 1).norm).const_smul D
  have hmono : eLpNorm (fun y ↦ ‖(raw I μ b u).2 ((extChartAt I c).symm y)‖) 2 (μ.restrict K) ≤
      eLpNorm (D • (q 0 + q 1)) 2 (μ.restrict K) := by
    apply eLpNorm_mono_ae
      (memLp_comp_symm_of_compactWeighted_memLp I μ b c hrho hpos (2 * δ + 2) hK hKT
        ((data I μ b u).gradient_mem.restrict _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have hp : (extChartAt I c).symm y ∈ (extChartAt I c).source := (extChartAt I c).map_target (hKT hy)
    have hpt := hframe _ ⟨y, hy, rfl⟩ ((raw I μ b u).2 ((extChartAt I c).symm y))
    simp_rw [← chartFrameFib_basis_eq_frame I b c _ hp] at hpt
    change ‖‖(raw I μ b u).2 ((extChartAt I c).symm y)‖‖ ≤
      ‖D * (‖g 0 y‖ + ‖g 1 y‖)‖
    rw [Real.norm_of_nonneg (norm_nonneg ((raw I μ b u).2 ((extChartAt I c).symm y))),
      Real.norm_of_nonneg (mul_nonneg hD (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    simpa only [Fin.sum_univ_two, g, gradientFieldChartReading, Real.norm_eq_abs] using hpt
  have hcoord : weakLpTerm (fun y ↦ ‖(raw I μ b u).2 ((extChartAt I c).symm y)‖) (μ.restrict K) ≤
      D * (weakLpTerm (g 0) (μ.restrict K) + weakLpTerm (g 1) (μ.restrict K)) := by
    have hreal := ENNReal.toReal_mono hsum.eLpNorm_ne_top hmono
    change weakLpTerm _ _ ≤ weakLpTerm (D • _) _ at hreal
    rw [weakLpTerm_smul, abs_of_nonneg hD] at hreal
    apply hreal.trans
    have hadd := weakLpTerm_add_le (hg 0).norm (hg 1).norm
    simp only [weakLpTerm, eLpNorm_norm _ (hg 0).aestronglyMeasurable,
      eLpNorm_norm _ (hg 1).aestronglyMeasurable] at hadd
    exact mul_le_mul_of_nonneg_left hadd hD
  have hw := hweighted (fun p ↦ ‖(raw I μ b u).2 p‖) (data I μ b u).gradient_mem
    (fun p hp ↦ by rw [hs p hp]; exact norm_zero (E := TangentSpace I p →L[ℝ] ℝ))
  exact hw.trans ((mul_le_mul_of_nonneg_left hcoord hA).trans_eq (by ring))

omit hrho hpos hK hKT in
/-- The three literal Haar L2 readings used to estimate the physical norm.
This does not replace the original quadratic weak norm. -/
def chartEnergy (u : Carrier I μ b rho δ) : ℝ :=
  weakLpTerm (fun y ↦ (raw I μ b u).1 ((extChartAt I c).symm y)) (μ.restrict K) +
    weakLpTerm (gradientFieldChartReading I b c (raw I μ b u).2 0) (μ.restrict K) +
    weakLpTerm (gradientFieldChartReading I b c (raw I μ b u).2 1) (μ.restrict K)

/-- One geometric constant controls the entire original weighted quadratic
norm by the three finite chart readings on a full compact chart piece. -/
theorem exists_norm_le_chartEnergy (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Carrier I μ b rho δ,
      (∀ p, p ∉ (extChartAt I c).symm '' K →
        ((raw I μ b u).1 p, (raw I μ b u).2 p) = (0, 0)) →
      ‖u‖ ≤ C * chartEnergy I μ b c (K := K) u := by
  obtain ⟨A, hA, ha⟩ := exists_weighted_term_le_chart I μ b c hrho hpos hK hKT (2 * δ)
  obtain ⟨B, hB, hb⟩ := exists_covector_term_le_chart I μ b c hrho hpos hK hKT δ
  refine ⟨A + B, add_nonneg hA hB, fun u hs ↦ ?_⟩
  have hv := ha (raw I μ b u).1 (data I μ b u).value_mem
    (fun p hp ↦ congrArg Prod.fst (hs p hp))
  have hg := hb u (fun p hp ↦ congrArg Prod.snd (hs p hp))
  let v := weakLpTerm (fun y ↦ (raw I μ b u).1 ((extChartAt I c).symm y)) (μ.restrict K)
  let g := fun i ↦ weakLpTerm (gradientFieldChartReading I b c (raw I μ b u).2 i) (μ.restrict K)
  have hv0 : 0 ≤ v := weakLpTerm_nonneg _ _
  have hg0 : 0 ≤ g 0 + g 1 := add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)
  have hsum : ‖u‖ ≤ weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) +
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) := by
    rw [norm_eq_energyNorm, energyNorm]
    apply Real.sqrt_le_iff.mpr
    have hv0' := weakLpTerm_nonneg (raw I μ b u).1 (MS.mu0 I μ b rho δ)
    have hg0' := weakLpTerm_nonneg (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ)
    exact ⟨add_nonneg hv0' hg0', by nlinarith [mul_nonneg hv0' hg0']⟩
  calc
    ‖u‖ ≤ A * v + B * (g 0 + g 1) := hsum.trans (add_le_add hv hg)
    _ ≤ (A + B) * v + (A + B) * (g 0 + g 1) := add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hv0)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hg0)
    _ = (A + B) * chartEnergy I μ b c (K := K) u := by
      dsimp only [chartEnergy, v, g]
      ring

/-- Vanishing of the three actual chart L2 terms implies convergence in the
original physical weak norm when the two fields have one compact chart support. -/
theorem tendsto_norm_zero_of_chart_limits {δ : ℝ} {u : ℕ → Carrier I μ b rho δ}
    (hs : ∀ n p, p ∉ (extChartAt I c).symm '' K →
      ((raw I μ b (u n)).1 p, (raw I μ b (u n)).2 p) = (0, 0))
    (hv : Tendsto (fun n ↦ weakLpTerm
      (fun y ↦ (raw I μ b (u n)).1 ((extChartAt I c).symm y)) (μ.restrict K)) atTop (𝓝 0))
    (hg : ∀ i : Fin 2, Tendsto (fun n ↦ weakLpTerm
      (gradientFieldChartReading I b c (raw I μ b (u n)).2 i) (μ.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_le_chartEnergy I μ b c hrho hpos hK hKT δ
  have he : Tendsto (fun n ↦ C * chartEnergy I μ b c (K := K) (u n)) atTop (𝓝 0) := by
    simpa only [chartEnergy, add_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((hv.add (hg 0)).add (hg 1))
  exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hC (u n) (hs n)) he

end SteklovLean.WeakW12CompactNorm

/-- info: 'SteklovLean.WeakW12CompactNorm.exists_weighted_term_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.exists_weighted_term_le_chart

/-- info: 'SteklovLean.WeakW12CompactNorm.exists_weighted_restrict_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.exists_weighted_restrict_le_chart

/-- info: 'SteklovLean.WeakW12CompactNorm.first_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.first_memLp

/-- info: 'SteklovLean.WeakW12CompactNorm.value_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.value_memLp

/-- info: 'SteklovLean.WeakW12CompactNorm.exists_covector_term_le_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.exists_covector_term_le_chart

/-- info: 'SteklovLean.WeakW12CompactNorm.chartEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.chartEnergy

/-- info: 'SteklovLean.WeakW12CompactNorm.exists_norm_le_chartEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.exists_norm_le_chartEnergy

/-- info: 'SteklovLean.WeakW12CompactNorm.tendsto_norm_zero_of_chart_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12CompactNorm.tendsto_norm_zero_of_chart_limits
