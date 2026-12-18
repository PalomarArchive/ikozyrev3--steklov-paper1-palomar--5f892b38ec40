module

public import SteklovLean.WeakW12C1Cutoff
public import SteklovLean.WeakW12CutoffLimits
public import SteklovLean.WeakW12CompactSmoothApprox
public import SteklovLean.WeakW12ClassicalCompletion
public import SteklovLean.CutoffInfinity

@[expose] public section

/-! # Full weak smooth density from controlled compact C1 cutoffs
The genuine C1 weak Leibniz rule closes the cutoff regularity gap. The
controlled exhaustion itself must still be constructed on the paper geometry.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12C1Density
open WeakW12Carrier WeakW12Quadratic WeakW12C1Cutoff WeakW12WeightedLimits GenuineWeakW22
open WeakW12Classical FullChartAffineWeakJet WeakW12ClassicalCompletion

section CutoffLimit
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {rho : M → ℝ} {δ : ℝ}

variable (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {χ : ℕ → M → ℝ} (hχ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) 1 (χ n))
  (hχc : ∀ n, HasCompactSupport (χ n))
  (hχ0 : ∀ n p, 0 ≤ χ n p) (hχ1 : ∀ n p, χ n p ≤ 1)
  (hχlim : ∀ p, Tendsto (fun n ↦ χ n p) atTop (𝓝 1))
  {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
  (hdχ : ∀ n p, rho p * Pointwise.dfNorm I (χ n) p ≤ C n)
  (hClim : Tendsto C atTop (𝓝 0))

include hχ0 hχ1 hχlim hC hdχ hClim

/-- Controlled compact C1 cutoffs converge on every full weak input
in its original physical norm, with both weighted error terms justified. -/
theorem tendsto_cutoffRaw_sub (u : Carrier I μ b rho δ) :
    Tendsto (fun n ↦ ‖cutoffRaw I μ b (hχ n) (hχc n) hrho hpos u - u‖) atTop (𝓝 0) := by
  let f := (raw I μ b u).1
  let G := (raw I μ b u).2
  let v := fun n ↦ cutoffRaw I μ b (hχ n) (hχc n) hrho hpos u - u
  have hv := cutoff_tail (fun n ↦ (hχ n).continuous.measurable) hχ0 hχ1 hχlim
    (data I μ b u).value_mem
  have hA := cutoff_tail (fun n ↦ (hχ n).continuous.measurable) hχ0 hχ1 hχlim
    (data I μ b u).gradient_mem
  have hB := tendsto_weighted_mul_zero (SteklovLean.riemannianMeasure I μ b) (2 * δ)
    hrho.measurable hpos
    (fun n ↦ (ContGrad.continuous_dfNorm_of_contMDiff I ((hχ n).of_le (by simp))).measurable)
    hC (fun n p ↦ by
      rw [Real.norm_of_nonneg (Pointwise.dfNorm_nonneg I (χ n) p)]
      exact hdχ n p) hClim (data I μ b u).value_mem
  have hval : Tendsto (fun n ↦ weakLpTerm (raw I μ b (v n)).1 (MS.mu0 I μ b rho δ))
      atTop (𝓝 0) := by
    have he (n : ℕ) : (raw I μ b (v n)).1 = fun p ↦ (χ n p - 1) * f p := by
      funext p
      change χ n p * f p - f p = _
      ring
    simpa only [he] using hv.2
  have hgrad : Tendsto (fun n ↦ weakLpTerm (fun p ↦ ‖(raw I μ b (v n)).2 p‖)
      (MS.mu1 I μ b rho δ)) atTop (𝓝 0) := by
    have hb (n : ℕ) : weakLpTerm (fun p ↦ ‖(raw I μ b (v n)).2 p‖) (MS.mu1 I μ b rho δ) ≤
        weakLpTerm (fun p ↦ (χ n p - 1) * ‖G p‖) (MS.mu1 I μ b rho δ) +
          weakLpTerm (fun p ↦ Pointwise.dfNorm I (χ n) p * f p) (MS.mu1 I μ b rho δ) := by
      have h := InvariantWeakW22.weakLpTerm_le_add_of_pointwise (hA.1 n).norm (hB.1 n).norm
        (fun p ↦ norm_nonneg ((χ n p - 1) * ‖G p‖))
        (fun p ↦ norm_nonneg (Pointwise.dfNorm I (χ n) p * f p))
        (fun p ↦ norm_nonneg ((raw I μ b (v n)).2 p))
        (WeakW12CutoffLimits.gradient_error_le I f (χ n) G)
        (data I μ b (v n)).gradient_mem.aestronglyMeasurable
      simpa only [weakLpTerm, eLpNorm_norm _ (hA.1 n).aestronglyMeasurable,
        eLpNorm_norm _ (hB.1 n).aestronglyMeasurable] using h
    apply squeeze_zero (fun _ ↦ weakLpTerm_nonneg _ _) hb
    simpa only [f, G, MS.mu1, add_zero] using hA.2.add hB.2
  have h := ((hval.pow 2).add (hgrad.pow 2)).sqrt
  simpa only [norm_eq_energyNorm, energyNorm, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_zero] using h

end CutoffLimit

section Density
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {χ : ℕ → M → ℝ}
  (hχ : ∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 1 (χ n))
  (hχc : ∀ n, HasCompactSupport (χ n))
  (hχ0 : ∀ n p, 0 ≤ χ n p) (hχ1 : ∀ n p, χ n p ≤ 1)
  (hχlim : ∀ p, Tendsto (fun n ↦ χ n p) atTop (𝓝 1))
  {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
  (hdχ : ∀ n p, rho p * Pointwise.dfNorm ((𝓡∂ 2).transContinuousLinearEquiv e) (χ n) p ≤ C n)
  (hClim : Tendsto C atTop (𝓝 0))

include hrho hpos hχ hχc hχ0 hχ1 hχlim hC hdχ hClim

/-- The actual controlled cutoff errors and compact smooth sequences give
a diagonal smooth compact approximation for every full weak input. -/
theorem exists_smooth_approx
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        HasCompactSupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n))) ∧
      Tendsto (fun n ↦ ‖toWeakRaw _ μ (halfSpaceBasis e) (s n) - u‖) atTop (𝓝 0) := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let v := fun n ↦ cutoffRaw I μ (halfSpaceBasis e) (hχ n) (hχc n) hrho hpos u
  choose T hT s hs hlim using fun n ↦
    WeakW12CompactSmoothApprox.exists_approx e μ hrho hpos (v n) (hχc n)
      (fun p hp ↦ scalar_zero_off_support I μ (halfSpaceBasis e) (hχ n) (hχc n) hrho hpos u hp)
  have hk (n : ℕ) : ∃ k, ‖toWeakRaw I μ (halfSpaceBasis e) (s n k) - v n‖ < (1 / 2 : ℝ) ^ n := by
    have h := (hlim n).eventually (gt_mem_nhds (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n))
    exact h.exists
  choose k hk using hk
  refine ⟨fun n ↦ s n (k n), fun n ↦ ⟨(hs n (k n)).1,
    (hT n).of_isClosed_subset (isClosed_tsupport _) (hs n (k n)).2⟩, ?_⟩
  have hdiag : Tendsto (fun n ↦ ‖toWeakRaw I μ (halfSpaceBasis e) (s n (k n)) - v n‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hk n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hcut := tendsto_cutoffRaw_sub I μ (halfSpaceBasis e) hrho hpos
    hχ hχc hχ0 hχ1 hχlim hC hdχ hClim u
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sub_le_norm_sub_add_norm_sub
      (toWeakRaw I μ (halfSpaceBasis e) (s n (k n))) (v n) u)
  simpa only [add_zero] using hdiag.add hcut

/-- Classical density in the entire weak space follows from the explicit
cutoff conditions, without being included in those conditions. -/
theorem denseRange_toWeak :
    DenseRange (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (rho := rho) (δ := δ)) := by
  intro x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨s, _, hn⟩ := exists_smooth_approx e μ hrho hpos hχ hχc hχ0 hχ1 hχlim hC hdχ hClim u
  have ht : Tendsto (fun n ↦ toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (s n))
      atTop (𝓝 (SeparationQuotient.mk u)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw _ μ (halfSpaceBasis e) (s n)) -
      SeparationQuotient.mk u‖) atTop (𝓝 0)
    simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hn
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨s n, rfl⟩)

/-- The existing completion map is surjective under the same explicit
cutoff hypotheses, preserving its original scalar reading and exact norm. -/
theorem completionToWeak_surjective :
    Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (δ := δ) hrho hpos) :=
  (completionToWeak_surjective_iff_density _ μ (halfSpaceBasis e) hrho hpos).mpr
    (denseRange_toWeak e μ hrho hpos hχ hχc hχ0 hχ1 hχlim hC hdχ hClim)

end Density

section Exhaustion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

include hrho hpos

/-- The original C1 CutoffExhaustion interface now supplies actual smooth
compact approximation of every full weak input, rather than only C1 inputs. -/
theorem exists_smooth_approx_of_exhaustion
    (X : CutoffInfinity.CutoffExhaustion ((𝓡∂ 2).transContinuousLinearEquiv e) rho)
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        HasCompactSupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n))) ∧
      Tendsto (fun n ↦ ‖toWeakRaw _ μ (halfSpaceBasis e) (s n) - u‖) atTop (𝓝 0) :=
  exists_smooth_approx e μ hrho hpos X.smooth X.compact X.nonneg X.le_one
    (fun p ↦ (tendsto_congr' (X.eventually_one p)).mpr tendsto_const_nhds)
    (fun n ↦ abs_nonneg (X.grad_bound n))
    (fun n p ↦ (X.grad_le n p).trans (le_abs_self _))
    (by simpa only [abs_zero] using X.grad_tendsto.abs) u

/-- The original completion map is onto the entire weak space from the
original C1 exhaustion data, with no additional density or regularity premise. -/
theorem completionToWeak_surjective_of_exhaustion
    (X : CutoffInfinity.CutoffExhaustion ((𝓡∂ 2).transContinuousLinearEquiv e) rho) :
    Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (δ := δ) hrho hpos) :=
  completionToWeak_surjective e μ hrho hpos X.smooth X.compact X.nonneg X.le_one
    (fun p ↦ (tendsto_congr' (X.eventually_one p)).mpr tendsto_const_nhds)
    (fun n ↦ abs_nonneg (X.grad_bound n))
    (fun n p ↦ (X.grad_le n p).trans (le_abs_self _))
    (by simpa only [abs_zero] using X.grad_tendsto.abs)

end Exhaustion

end SteklovLean.WeakW12C1Density

/-- info: 'SteklovLean.WeakW12C1Density.tendsto_cutoffRaw_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.tendsto_cutoffRaw_sub

/-- info: 'SteklovLean.WeakW12C1Density.exists_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.exists_smooth_approx

/-- info: 'SteklovLean.WeakW12C1Density.denseRange_toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.denseRange_toWeak

/-- info: 'SteklovLean.WeakW12C1Density.completionToWeak_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.completionToWeak_surjective

/-- info: 'SteklovLean.WeakW12C1Density.exists_smooth_approx_of_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.exists_smooth_approx_of_exhaustion

/-- info: 'SteklovLean.WeakW12C1Density.completionToWeak_surjective_of_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12C1Density.completionToWeak_surjective_of_exhaustion
