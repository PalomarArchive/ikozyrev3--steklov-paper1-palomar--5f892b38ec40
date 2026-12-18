module

public import SteklovLean.WeakW12Quadratic
public import SteklovLean.WeakW12FieldLimits
public import SteklovLean.WeakW12

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12PhysicalCarrier
open WeakW12Carrier WeakW12Quadratic GenuineWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b

public theorem unit_weight (s : ℝ) :
    (dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) s) = dA := by
  rw [Pointwise.wt_one]
  exact withDensity_one

variable {f : M → ℝ} {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
  (hweak : WeakFirstChartSemantics.HasWeakDifferential I μ b f G)

/-- The actual finite physical scalar and covector, with unit weight. -/
def ofFields (hf : MemLp f 2 dA) (hG : MemLp (fun p ↦ ‖G p‖) 2 dA) :
    Carrier I μ b (fun _ : M ↦ 1) 0 := by
  refine (show ↥(submodule I μ b (fun _ : M ↦ 1) 0) from ⟨(f,G), hweak, ?_, ?_⟩)
  · change MemLp f 2 ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0)))
    rwa [unit_weight]
  · change MemLp (fun p ↦ ‖G p‖) 2 ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0+2)))
    rwa [unit_weight]

theorem raw_ofFields (hf : MemLp f 2 dA) (hG : MemLp (fun p ↦ ‖G p‖) 2 dA) :
    raw I μ b (ofFields I μ b hweak hf hG) = (f,G) := rfl

/-- Its quadratic norm is controlled by the original two physical L2 terms. -/
theorem norm_le (hf : MemLp f 2 dA) (hG : MemLp (fun p ↦ ‖G p‖) 2 dA) :
    ‖ofFields I μ b hweak hf hG‖ ≤
    weakLpTerm f dA + weakLpTerm (fun p ↦ ‖G p‖) dA := by
  rw [norm_eq_energyNorm]
  change Real.sqrt (weakLpTerm f (MS.mu0 I μ b (fun _ : M ↦ 1) 0) ^ 2 +
    weakLpTerm (fun p ↦ ‖G p‖) (MS.mu1 I μ b (fun _ : M ↦ 1) 0) ^ 2) ≤ _
  change Real.sqrt (weakLpTerm f ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0))) ^ 2 +
    weakLpTerm (fun p ↦ ‖G p‖) ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0+2))) ^ 2) ≤ _
  rw [unit_weight, unit_weight]
  apply (Real.sqrt_le_iff).mpr
  constructor
  · exact add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _)
  · nlinarith [mul_nonneg (weakLpTerm_nonneg f dA)
      (weakLpTerm_nonneg (fun p ↦ ‖G p‖) dA)]

/-- Convergence in the separated unit-weight weak `W¹,²` space gives
strong physical `L²` convergence of the covector slots of any chosen
carrier representatives. -/
theorem gradient_tendsto_of_mk_tendsto
    (u : ℕ → Carrier I μ b (fun _ : M ↦ 1) 0)
    (v : Carrier I μ b (fun _ : M ↦ 1) 0)
    (h : Tendsto
      (fun n ↦ (SeparationQuotient.mk (u n) : WeakW12.Space I μ b (fun _ : M ↦ 1) 0))
      atTop (𝓝 (SeparationQuotient.mk v))) :
    MemLp (fun p ↦ ‖(raw I μ b v).2 p‖) 2 dA ∧
      (∀ n, MemLp (fun p ↦ ‖(raw I μ b (u n)).2 p - (raw I μ b v).2 p‖) 2 dA) ∧
      Tendsto (fun n ↦ (eLpNorm
        (fun p ↦ ‖(raw I μ b (u n)).2 p - (raw I μ b v).2 p‖) 2 dA).toReal)
        atTop (𝓝 0) := by
  have hunit : MS.mu1 I μ b (fun _ : M ↦ 1) 0 = dA := by
    change (dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2 * 0 + 2)) = dA
    exact unit_weight I μ b (2 * 0 + 2)
  have hnorm : Tendsto (fun n ↦ ‖u n - v‖) atTop (𝓝 0) := by
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp h
    exact hn.congr' (Eventually.of_forall fun n ↦ by
      rw [← SeparationQuotient.mk_sub, WeakW12.norm_mk]
      exact (norm_eq_energyNorm I μ b (u n - v)).symm)
  have hG : MemLp (fun p ↦ ‖(raw I μ b v).2 p‖) 2 dA := by
    rw [← hunit]
    exact (data I μ b v).gradient_mem
  have heq (n : ℕ) :
      (fun p ↦ ‖(raw I μ b (u n)).2 p - (raw I μ b v).2 p‖) =
      (fun p ↦ ‖(raw I μ b (u n - v)).2 p‖) := by
    funext p
    rw [raw_sub]
    rfl
  have hd (n : ℕ) : MemLp
      (fun p ↦ ‖(raw I μ b (u n)).2 p - (raw I μ b v).2 p‖) 2 dA := by
    rw [heq]
    rw [← hunit]
    exact (data I μ b (u n - v)).gradient_mem
  have hle (n : ℕ) :
      (eLpNorm (fun p ↦ ‖(raw I μ b (u n)).2 p - (raw I μ b v).2 p‖)
        2 dA).toReal ≤ ‖u n - v‖ := by
    have H := WeakW12FieldLimits.gradient_eLpNorm_le_ofReal_norm I μ b (u n - v)
    rw [hunit] at H
    rw [heq]
    have Hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at Hr
    exact Hr
  refine ⟨hG, hd, ?_⟩
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle hnorm

end SteklovLean.WeakW12PhysicalCarrier

/-- info: 'SteklovLean.WeakW12PhysicalCarrier.ofFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PhysicalCarrier.ofFields

/-- info: 'SteklovLean.WeakW12PhysicalCarrier.raw_ofFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PhysicalCarrier.raw_ofFields

/-- info: 'SteklovLean.WeakW12PhysicalCarrier.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PhysicalCarrier.norm_le

/-- info: 'SteklovLean.WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PhysicalCarrier.gradient_tendsto_of_mk_tendsto
