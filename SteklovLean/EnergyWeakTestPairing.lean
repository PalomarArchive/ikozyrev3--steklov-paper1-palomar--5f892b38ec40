module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SteklovLean.EnergyTestBilinear
public import SteklovLean.CovectorEvaluationLimit
public import SteklovLean.HalfSpaceGreenDensityTransfer

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyWeakTestPairing
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Intrinsic convergence of original differentials gives convergence of their
physical pairing with the gradient of each fixed original test. -/
theorem tendsto (u : ℕ → Test I μ) (v : Test I μ)
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ).toReal)
      atTop (𝓝 0)) :
    Integrable (fun x ↦ G x (ContGrad.grad I (fn I μ v) x)) μ ∧
    Tendsto (fun n ↦ ∫ x, mvfderiv I (fn I μ (u n)) x (ContGrad.grad I (fn I μ v) x) ∂μ)
      atTop (𝓝 (∫ x, G x (ContGrad.grad I (fn I μ v) x) ∂μ)) := by
  have hen : Tendsto (fun n ↦ eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ)
      atTop (𝓝 0) := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ (hd n).eLpNorm_ne_top)).mp ht
  have hm0 := tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun n x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) (g := (0 : M → ℝ))
    (by norm_num : (2 : ENNReal) ≠ 0)
    (by simpa only [sub_zero] using hen)
  obtain ⟨a, _, hlim⟩ := hm0.exists_seq_tendsto_ae
  let K := tsupport (fn I μ v)
  have hK : IsCompact K := compact I μ v
  have hc := ContGrad.continuous_dfNorm_of_contMDiff I ((regular I μ v).of_le (by norm_num))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ x, ‖ContGrad.grad I (fn I μ v) x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ K
    · rw [ContGrad.norm_grad]
      exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
    · rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hx, norm_zero]
      exact le_max_right _ _
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ mvfderiv I (fn I μ (u n)) x (ContGrad.grad I (fn I μ v) x)) μ := by
    simpa only [ContGrad.mvfderiv_eq_inner_grad] using
      (EnergyTestBilinear.integrable I μ (u n) v).aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ, Tendsto
      (fun k ↦ mvfderiv I (fn I μ (u (a k))) x (ContGrad.grad I (fn I μ v) x))
      atTop (𝓝 (G x (ContGrad.grad I (fn I μ v) x))) := by
    filter_upwards [hlim] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := hx.mul_const ‖ContGrad.grad I (fn I μ v) x‖
    simp only [Pi.zero_apply, zero_mul] at hz
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hz
    exact (mvfderiv I (fn I μ (u (a k))) x - G x).le_opNorm _
  have hgm : AEStronglyMeasurable (fun x ↦ G x (ContGrad.grad I (fn I μ v) x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hm (a k)) hae
  have hg := (CovectorEvaluationLimit.bound μ G (fun x ↦ ContGrad.grad I (fn I μ v) x)
    (le_max_right C 0) (Filter.Eventually.of_forall hb) hG hgm).1
  have H (n : ℕ) := CovectorEvaluationLimit.bound μ
    (fun x ↦ mvfderiv I (fn I μ (u n)) x - G x) (fun x ↦ ContGrad.grad I (fn I μ v) x)
    (le_max_right C 0) (Filter.Eventually.of_forall hb) (hd n) ((hm n).sub hgm)
  have he (n : ℕ) : MemLp (fun x ↦ mvfderiv I (fn I μ (u n)) x
      (ContGrad.grad I (fn I μ v) x) - G x (ContGrad.grad I (fn I μ v) x)) 2 μ := (H n).1
  have hconv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ mvfderiv I (fn I μ (u n)) x
      (ContGrad.grad I (fn I μ v) x) - G x (ContGrad.grad I (fn I μ v) x)) 2 μ).toReal)
      atTop (𝓝 0) := by
    have hz := ht.const_mul (max C 0)
    simp only [mul_zero] at hz
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ (H n).2) hz
  have hmem (n : ℕ) : MemLp
      (fun x ↦ mvfderiv I (fn I μ (u n)) x (ContGrad.grad I (fn I μ v) x)) 2 μ := by
    have hh := (he n).add hg
    convert hh using 1
    ext x
    simp
  let χ : M → ℝ := K.indicator (fun _ ↦ 1)
  have hχ : MemLp χ 2 μ := memLp_indicator_const 2 (isClosed_tsupport _).measurableSet.nullMeasurableSet 1
    (Or.inr hK.measure_lt_top.ne)
  have hid (A : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
      (fun x ↦ A x (ContGrad.grad I (fn I μ v) x) * χ x) =
      (fun x ↦ A x (ContGrad.grad I (fn I μ v) x)) := by
    funext x
    by_cases hx : x ∈ K
    · simp [χ, hx]
    · simp [χ, hx, ContGrad.grad_eq_zero_of_notMem_tsupport I hx]
  have hi : Integrable (fun x ↦ G x (ContGrad.grad I (fn I μ v) x) * χ x) μ := hg.integrable_mul hχ
  rw [hid G] at hi
  have H := HalfSpaceGreenDensityTransfer.integral_mul_tendsto hχ hmem hg hconv
  simp_rw [hid] at H
  exact ⟨hi, H⟩

/-- The energy pairing of any completion element with an original test equals
the physical evaluation of its intrinsic differential limit on the test gradient. -/
theorem inner_eq {u : ℕ → Test I μ} {w : DirichletEnergyCompletion.Space I μ}
    (hu : Tendsto (fun n ↦ (u n : DirichletEnergyCompletion.Space I μ)) atTop (𝓝 w))
    (G : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hG : MemLp (fun x ↦ ‖G x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖mvfderiv I (fn I μ (u n)) x - G x‖) 2 μ).toReal)
      atTop (𝓝 0)) (v : Test I μ) :
    Integrable (fun x ↦ G x (ContGrad.grad I (fn I μ v) x)) μ ∧
      inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
        ∫ x, G x (ContGrad.grad I (fn I μ v) x) ∂μ := by
  obtain ⟨hi, hlim⟩ := tendsto I μ u v G hG hd ht
  refine ⟨hi, tendsto_nhds_unique ?_ hlim⟩
  have h := hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (v : DirichletEnergyCompletion.Space I μ)))
  simpa only [EnergyTestBilinear.inner_coe, ContGrad.mvfderiv_eq_inner_grad] using h

end SteklovLean.EnergyWeakTestPairing

/-- info: 'SteklovLean.EnergyWeakTestPairing.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyWeakTestPairing.tendsto

/-- info: 'SteklovLean.EnergyWeakTestPairing.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyWeakTestPairing.inner_eq
