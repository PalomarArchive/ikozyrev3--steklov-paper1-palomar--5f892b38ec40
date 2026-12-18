module

public import SteklovLean.WeakW12
public import SteklovLean.ContGrad

@[expose] public section

/-! # The original classical carrier inside the full first-order weak graph

The original function and its actual mvfderiv satisfy every weak chart identity.
The resulting linear map preserves exactly the two weighted energy terms.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Classical
open WeakFirstChartSemantics WeakW12Carrier WeakW12Quadratic GenuineWeakW22
open ClosableManifold InvariantFieldChartLimits InvariantWeakCoefficientBounds
open WeakDeriv MS SteklovLean.Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

omit [T2Space M] in
/-- The classical chart derivative is exactly the actual differential read
on the canonical chart frame. -/
theorem classical_chart_reading {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (c : M) (i : Fin 2) {z : E} (hz : z ∈ chartU I c) :
    fderiv ℝ (chartRep I c f) z (b i) =
      gradientFieldChartReading I b c (mvfderiv I f) i z := by
  have hp := (extChartAt I c).map_target (chartU_subset_target I c hz)
  have he := compRep_eq I c b i hf hz
  rw [← chartFrameFib_basis_eq_frame I b c _ hp i] at he
  exact he

/-- Every original C¹ function with continuous gradient has the full weak
first differential, with no compact-support or second-derivative requirement. -/
theorem hasWeakDifferential_of_hasContGrad {f : M → ℝ} (hf : HasContGrad I f) :
    HasWeakDifferential I μ b f (mvfderiv I f) := by
  intro c i
  have hc := continuousOn_chartRep I c hf.1
  have hd := continuousOn_fderiv_chartRep I c b i hf
  have h : HasWeakLineDerivAtOnLocallyL2 μ (chartRep I c f)
      (fun z ↦ fderiv ℝ (chartRep I c f) z (b i)) (b i) (chartU I c) := by
    refine ⟨hasWeakLineDerivAtOn_of_differentiableOn (μ := μ) (isOpen_chartU I c) (b i)
      (fun z hz ↦ differentiableAt_chartRep I c hf.1 hz) hc hd, ?_⟩
    intro K hK hKU
    exact ⟨SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hc.mono hKU),
      SecondOrderPre.memLp_restrict_compact_of_continuousOn hK (hd.mono hKU)⟩
  exact h.congr_ae_on (Eventually.of_forall fun _ _ ↦ rfl)
    (Eventually.of_forall fun z hz ↦ classical_chart_reading I b hf.1 c i hz)

/-- In particular, an ordinary manifold C¹ function has its actual weak differential. -/
theorem hasWeakDifferential_of_contMDiff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    HasWeakDifferential I μ b f (mvfderiv I f) :=
  hasWeakDifferential_of_hasContGrad I μ b (ContGrad.hasContGrad_of_contMDiff I hf)

/-- The original C¹ finite-energy representative enters the whole weak graph. -/
def toWeakRaw (u : C1dT I μ b rho δ) : Carrier I μ b rho δ :=
  (show ↥(submodule I μ b rho δ) from
    ⟨(C1dT.fn I μ b rho δ u, mvfderiv I (C1dT.fn I μ b rho δ u)),
      ⟨hasWeakDifferential_of_hasContGrad I μ b (C1dT.hasContGrad I μ b rho δ u),
        (C1dT.memW12 I μ b rho δ u).1, (C1dT.memW12 I μ b rho δ u).2⟩⟩)

/-- Its original function and actual differential are retained literally. -/
theorem raw_toWeakRaw (u : C1dT I μ b rho δ) :
    raw I μ b (toWeakRaw I μ b u) =
      (C1dT.fn I μ b rho δ u, mvfderiv I (C1dT.fn I μ b rho δ u)) := rfl

/-- The original classical-to-weak inclusion is linear. -/
def toWeakRawLinear : C1dT I μ b rho δ →ₗ[ℝ] Carrier I μ b rho δ where
  toFun := toWeakRaw I μ b
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      exact mvfderiv_add (C1dT.mdiff I μ b rho δ u p) (C1dT.mdiff I μ b rho δ v p)
  map_smul' a u := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      change mvfderiv I ((fun _ : M ↦ a) • C1dT.fn I μ b rho δ u) p = a • _
      rw [mvfderiv_smul (mdifferentiableAt_const) (C1dT.mdiff I μ b rho δ u p), mvfderiv_const]
      simp only [ContinuousLinearMap.zero_smulRight, add_zero]
      rfl

/-- Both terms and their quadratic combination retain the original C¹ norm exactly. -/
theorem norm_toWeakRaw (u : C1dT I μ b rho δ) : ‖toWeakRaw I μ b u‖ = ‖u‖ := by
  rw [norm_eq_energyNorm, energyNorm, raw_toWeakRaw, norm_C1dT, w12Norm]
  simp only [aTerm, bTerm, weakLpTerm, pow_two]
  rfl

/-- The original C¹ carrier enters the full weak scalar space isometrically. -/
def toWeak : C1dT I μ b rho δ →ₗᵢ[ℝ] WeakW12.Space I μ b rho δ where
  toLinearMap := (SeparationQuotient.mkCLM ℝ (Carrier I μ b rho δ)).toLinearMap.comp
    (toWeakRawLinear I μ b)
  norm_map' u := (SeparationQuotient.norm_mk (toWeakRaw I μ b u)).trans (norm_toWeakRaw I μ b u)

/-- Its scalar reading is the original C¹ weighted L² class. -/
theorem scalar_toWeak (u : C1dT I μ b rho δ) :
    WeakW12.scalar I μ b (toWeak I μ b u) = inclusionCLM I μ b rho δ u := rfl

end SteklovLean.WeakW12Classical

/-- info: 'SteklovLean.WeakW12Classical.classical_chart_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.classical_chart_reading

/-- info: 'SteklovLean.WeakW12Classical.hasWeakDifferential_of_hasContGrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.hasWeakDifferential_of_hasContGrad

/-- info: 'SteklovLean.WeakW12Classical.hasWeakDifferential_of_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.hasWeakDifferential_of_contMDiff

/-- info: 'SteklovLean.WeakW12Classical.toWeakRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.toWeakRaw

/-- info: 'SteklovLean.WeakW12Classical.raw_toWeakRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.raw_toWeakRaw

/-- info: 'SteklovLean.WeakW12Classical.toWeakRawLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.toWeakRawLinear

/-- info: 'SteklovLean.WeakW12Classical.norm_toWeakRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.norm_toWeakRaw

/-- info: 'SteklovLean.WeakW12Classical.toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.toWeak

/-- info: 'SteklovLean.WeakW12Classical.scalar_toWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Classical.scalar_toWeak
