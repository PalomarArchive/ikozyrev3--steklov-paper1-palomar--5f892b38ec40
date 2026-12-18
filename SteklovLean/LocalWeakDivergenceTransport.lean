module

public import SteklovLean.LocalTestPullback
public import SteklovLean.LocalHaarJacobian

@[expose] public section

/-! # Transport of actual weak divergence through a local coordinate change

The global source tests are constructed by zero extension. Both pairings are
transported with their true Jacobian weights; the positive finite Haar factor
cancels. This is a divergence statement for the transported vector field, not
an assertion that this field is already the gradient of a transported scalar.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.LocalWeakDivergenceTransport
open LocalHaarJacobian AffineHaarWeakTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

/-- The pushed vector density uses the actual derivative and Jacobian. -/
def transportFlux (V : E → E) (y : F) : F :=
  |jacobian L e (e.symm y)|⁻¹ • fderiv ℝ e (e.symm y) (V (e.symm y))

/-- The scalar divergence density transforms by the same Jacobian. -/
def transportSource (f : E → ℝ) (y : F) : ℝ :=
  |jacobian L e (e.symm y)|⁻¹ * f (e.symm y)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]

/-- Coordinate transport preserves the differentiability order of tests. -/
theorem weak_divergence_of_order {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (he : ContDiffOn ℝ n e e.source)
    (hj : ∀ x ∈ e.source, jacobian L e x ≠ 0) (V : E → E) (f : E → ℝ)
    (H : ∀ ψ : E → ℝ, ContDiff ℝ n ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.source →
      Integrable (fun x ↦ fderiv ℝ ψ x (V x)) μ ∧
      Integrable (fun x ↦ f x * ψ x) μ ∧
      (∫ x, fderiv ℝ ψ x (V x) ∂μ) = -(∫ x, f x * ψ x ∂μ)) :
    ∀ φ : F → ℝ, ContDiff ℝ n φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
      Integrable (fun y ↦ fderiv ℝ φ y (transportFlux L e V y)) ν ∧
      Integrable (fun y ↦ transportSource L e f y * φ y) ν ∧
      (∫ y, fderiv ℝ φ y (transportFlux L e V y) ∂ν) =
        -(∫ y, transportSource L e f y * φ y ∂ν) := by
  intro φ hφ hφc hφU
  let ψ := LocalTestPullback.pullback e φ
  have hψ := LocalTestPullback.contDiff e φ he hφ hφc hφU
  have hψc := LocalTestPullback.hasCompactSupport e φ hφc hφU
  have hψU := LocalTestPullback.tsupport_subset_source e φ hφc hφU
  have hs := H ψ hψ hψc hψU
  have hed : DifferentiableOn ℝ e e.source := he.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hφd : Differentiable ℝ φ := hφ.differentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  let A : E → ℝ := fun x ↦ fderiv ℝ ψ x (V x)
  let B : E → ℝ := fun x ↦ f x * ψ x
  let A' : F → ℝ := fun y ↦ fderiv ℝ φ y (transportFlux L e V y)
  let B' : F → ℝ := fun y ↦ transportSource L e f y * φ y
  have hA (x : E) (hx : x ∈ e.source) : |jacobian L e x| • A' (e x) = A x := by
    dsimp only [A', A, ψ]
    rw [LocalTestPullback.fderiv_on_source e φ hed hφd hx]
    simp only [transportFlux, e.left_inv hx, map_smul, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (hj x hx)), one_mul]
  have hB (x : E) (hx : x ∈ e.source) : |jacobian L e x| • B' (e x) = B x := by
    dsimp only [B', B, ψ]
    rw [LocalTestPullback.pullback_apply e φ hx]
    simp only [transportSource, e.left_inv hx, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (hj x hx)), one_mul]
  have hA0 (x : E) (hx : x ∉ e.source) : A x = 0 := by
    dsimp only [A]
    rw [fderiv_of_notMem_tsupport ℝ (fun ht ↦ hx (hψU ht))]
    rfl
  have hB0 (x : E) (hx : x ∉ e.source) : B x = 0 := by
    dsimp only [B, ψ]
    rw [LocalTestPullback.pullback_eq_zero e φ hx, mul_zero]
  have hA'0 (y : F) (hy : y ∉ e.target) : A' y = 0 := by
    dsimp only [A']
    rw [fderiv_of_notMem_tsupport ℝ (fun ht ↦ hy (hφU ht))]
    rfl
  have hB'0 (y : F) (hy : y ∉ e.target) : B' y = 0 := by
    dsimp only [B']
    rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hy (hφU ht)), mul_zero]
  have hAe : (fun x ↦ |jacobian L e x| • A' (e x)) =ᵐ[μ.restrict e.source] A :=
    (ae_restrict_mem e.open_source.measurableSet).mono (fun x hx ↦ hA x hx)
  have hBe : (fun x ↦ |jacobian L e x| • B' (e x)) =ᵐ[μ.restrict e.source] B :=
    (ae_restrict_mem e.open_source.measurableSet).mono (fun x hx ↦ hB x hx)
  have hiA : IntegrableOn A' e.target ν :=
    (integrableOn_target_iff μ ν L e hed A').mpr (hs.1.restrict.congr hAe.symm)
  have hiB : IntegrableOn B' e.target ν :=
    (integrableOn_target_iff μ ν L e hed B').mpr (hs.2.1.restrict.congr hBe.symm)
  have hallA := (integrableOn_iff_integrable_of_support_subset
    (fun y hy ↦ by_contra (fun hn ↦ hy (hA'0 y hn)))).mp hiA
  have hallB := (integrableOn_iff_integrable_of_support_subset
    (fun y hy ↦ by_contra (fun hn ↦ hy (hB'0 y hn)))).mp hiB
  refine ⟨hallA, hallB, ?_⟩
  have hIA := integral_target μ ν L e hed A'
  have hIB := integral_target μ ν L e hed B'
  rw [integral_congr_ae hAe, setIntegral_eq_integral_of_forall_compl_eq_zero hA0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hA'0, smul_eq_mul] at hIA
  rw [integral_congr_ae hBe, setIntegral_eq_integral_of_forall_compl_eq_zero hB0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hB'0, smul_eq_mul] at hIB
  apply mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr
    ⟨(haarFactor_pos μ ν L).ne', haarFactor_ne_top μ ν L⟩)
  rw [mul_neg, hIA, hIB]
  exact hs.2.2

/-- Every source weak divergence identity for compact C1 tests yields the
target identity and integrability of both actual target pairings. -/
theorem weak_divergence (he : ContDiffOn ℝ 1 e e.source)
    (hj : ∀ x ∈ e.source, jacobian L e x ≠ 0) (V : E → E) (f : E → ℝ)
    (H : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.source →
      Integrable (fun x ↦ fderiv ℝ ψ x (V x)) μ ∧
      Integrable (fun x ↦ f x * ψ x) μ ∧
      (∫ x, fderiv ℝ ψ x (V x) ∂μ) = -(∫ x, f x * ψ x ∂μ)) :
    ∀ φ : F → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
      Integrable (fun y ↦ fderiv ℝ φ y (transportFlux L e V y)) ν ∧
      Integrable (fun y ↦ transportSource L e f y * φ y) ν ∧
      (∫ y, fderiv ℝ φ y (transportFlux L e V y) ∂ν) =
        -(∫ y, transportSource L e f y * φ y ∂ν) :=
  weak_divergence_of_order L e μ ν (le_refl 1) he hj V f H

end SteklovLean.LocalWeakDivergenceTransport

/-- info: 'SteklovLean.LocalWeakDivergenceTransport.transportFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakDivergenceTransport.transportFlux

/-- info: 'SteklovLean.LocalWeakDivergenceTransport.transportSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakDivergenceTransport.transportSource

/-- info: 'SteklovLean.LocalWeakDivergenceTransport.weak_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakDivergenceTransport.weak_divergence

/-- info: 'SteklovLean.LocalWeakDivergenceTransport.weak_divergence_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakDivergenceTransport.weak_divergence_of_order
