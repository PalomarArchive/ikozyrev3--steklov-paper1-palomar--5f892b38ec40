module

public import SteklovLean.ImmersionPullbackMetric
public import SteklovLean.CutoffInfinity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! # Logarithmic cutoffs on a proper immersion with its actual induced metric
The ambient logarithmic radius is smooth on the compact core as well. Properness
gives compact support; the induced metric controls the actual intrinsic differential.
-/
noncomputable section
open Bundle Manifold Set Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.ImmersionLogCutoff
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open CutoffInfinity CutoffInfinity.Witness

def ambientLog (z : Ambient3) : ℝ := (1 / 2) * Real.log (1 + ‖z‖ ^ 2)

theorem contDiff_ambientLog : ContDiff ℝ ∞ ambientLog :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log
    (fun z ↦ by positivity))

theorem hasFDerivAt_ambientLog (z : Ambient3) :
    HasFDerivAt ambientLog ((1 / (1 + ‖z‖ ^ 2)) • innerSL ℝ z) z := by
  have h : HasFDerivAt (fun y : Ambient3 ↦ (1 / 2 : ℝ) * Real.log (1 + ‖y‖ ^ 2))
      ((1 / 2 : ℝ) • ((1 + ‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z))) z :=
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log (by positivity)).const_mul _
  apply h.congr_fderiv
  ext w
  simp only [smul_apply, smul_eq_mul, one_div]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)

def logRadius (p : M) : ℝ := ambientLog (F.toFun p)

theorem contMDiff_logRadius : ContMDiff I 𝓘(ℝ, ℝ) 2 (logRadius F) :=
  (contDiff_ambientLog.of_le (by simp)).contMDiff.comp F.contMDiff_two

theorem logRadius_nonneg (p : M) : 0 ≤ logRadius F p :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by have h := sq_nonneg ‖F.toFun p‖; linarith))

def chi (n : ℕ) (p : M) : ℝ := psiB (logRadius F p / ((n : ℝ) + 1))

theorem contMDiff_chi (n : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) 2 (chi F n) :=
  (psiB.contDiff (n := 2)).contMDiff.comp ((contMDiff_logRadius F).div_const _)

theorem chi_bounds (n : ℕ) (p : M) : 0 ≤ chi F n p ∧ chi F n p ≤ 1 :=
  ⟨psiB.nonneg, psiB.le_one⟩

theorem chi_eventually_one (p : M) : ∀ᶠ n in atTop, chi F n p = 1 :=
  chiL_eventually_one ‖F.toFun p‖

theorem chi_zero_of_large_norm (n : ℕ) {p : M}
    (hp : Real.exp (2 * ((n : ℝ) + 1)) ≤ ‖F.toFun p‖) : chi F n p = 0 :=
  chiL_eq_zero (by simpa only [abs_of_nonneg (norm_nonneg _)] using hp)

/-- Properness of the actual immersion gives compact support on the surface. -/
theorem hasCompactSupport_chi [T2Space M] (hproper : IsProperMap F.toFun) (n : ℕ) :
    HasCompactSupport (chi F n) := by
  apply HasCompactSupport.intro
    (hproper.isCompact_preimage (isCompact_closedBall (0 : Ambient3) (Real.exp (2 * ((n : ℝ) + 1)))))
  intro p hp
  apply chi_zero_of_large_norm F n
  exact (show Real.exp (2 * ((n : ℝ) + 1)) < ‖F.toFun p‖ by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] using hp).le

theorem mvfderiv_chi (n : ℕ) (p : M) (v : TangentSpace I p) :
    mvfderiv I (chi F n) p v =
      (deriv (psiB : ℝ → ℝ) (logRadius F p / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) *
        mvfderiv I (logRadius F) p v := by
  let k : ℝ → ℝ := fun t ↦ psiB (t / ((n : ℝ) + 1))
  have hk : HasDerivAt k
      (deriv (psiB : ℝ → ℝ) (logRadius F p / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) (logRadius F p) := by
    simpa only [k, Function.comp_def, id_eq, mul_one_div] using
      ((psiB.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp (logRadius F p)
        ((hasDerivAt_id (logRadius F p)).div_const ((n : ℝ) + 1))
  change mvfderiv I (k ∘ logRadius F) p v = _
  rw [mvfderiv_comp_apply p hk.differentiableAt.mdifferentiableAt
    ((contMDiff_logRadius F).mdifferentiableAt (by norm_num))]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  change fderiv ℝ k (logRadius F p) (mfderiv I 𝓘(ℝ, ℝ) (logRadius F) p v) = _
  rw [hk.hasFDerivAt.fderiv]
  change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (logRadius F) p v) *
    (deriv (psiB : ℝ → ℝ) (logRadius F p / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) = _
  exact mul_comm _ _

theorem mvfderiv_logRadius (p : M) (v : TangentSpace I p) :
    mvfderiv I (logRadius F) p v =
      (1 / (1 + ‖F.toFun p‖ ^ 2)) * inner ℝ (F.toFun p) (ambientDifferential F p v) := by
  change mvfderiv I (ambientLog ∘ F.toFun) p v = _
  rw [mvfderiv_comp_apply p (contDiff_ambientLog.differentiable (by simp) (F.toFun p)).mdifferentiableAt
    (F.contMDiff_two.mdifferentiableAt (by norm_num))]
  simp only [mvfderiv, mfderiv_eq_fderiv, (hasFDerivAt_ambientLog _).fderiv]
  rfl

variable [IsManifold I ∞ M]

/-- The installed pullback metric gives exactly the ambient norm of dF(v). -/
theorem norm_ambientDifferential (p : M) (v : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    ‖ambientDifferential F p v‖ = ‖v‖ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change ‖ambientDifferential F p v‖ = ‖v‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

/-- The true intrinsic differential decays like inverse ambient radius. -/
theorem dfNorm_logRadius_le (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    Pointwise.dfNorm I (logRadius F) p ≤ ‖F.toFun p‖ / (1 + ‖F.toFun p‖ ^ 2) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [mvfderiv_logRadius, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + ‖F.toFun p‖ ^ 2))]
  calc
    _ ≤ (1 / (1 + ‖F.toFun p‖ ^ 2)) * (‖F.toFun p‖ * ‖ambientDifferential F p v‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ = (‖F.toFun p‖ / (1 + ‖F.toFun p‖ ^ 2)) * ‖v‖ := by
      rw [norm_ambientDifferential F]
      ring

/-- Every nonnegative weight with the displayed ambient growth bound
has a uniform bound on its weighted logarithmic differential. -/
theorem weighted_dfNorm_logRadius_le {rho : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ p, 0 ≤ rho p) (hbound : ∀ p, rho p ≤ C * (1 + ‖F.toFun p‖)) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    rho p * Pointwise.dfNorm I (logRadius F) p ≤ 2 * C := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have ht : (1 + ‖F.toFun p‖) * (‖F.toFun p‖ / (1 + ‖F.toFun p‖ ^ 2)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + ‖F.toFun p‖ ^ 2)]
    nlinarith [sq_nonneg (‖F.toFun p‖ - 1)]
  calc
    _ ≤ rho p * (‖F.toFun p‖ / (1 + ‖F.toFun p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (dfNorm_logRadius_le F p) (hρ p)
    _ ≤ (C * (1 + ‖F.toFun p‖)) * (‖F.toFun p‖ / (1 + ‖F.toFun p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (hbound p) (by positivity)
    _ ≤ 2 * C := by nlinarith [mul_le_mul_of_nonneg_left ht hC]

/-- The concrete cutoff has the required vanishing weighted gradient bound. -/
theorem weighted_dfNorm_chi_le [FiniteDimensional ℝ E] {rho : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ p, 0 ≤ rho p) (hbound : ∀ p, rho p ≤ C * (1 + ‖F.toFun p‖))
    (n : ℕ) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    rho p * Pointwise.dfNorm I (chi F n) p ≤ (2 * C * Kpsi) / ((n : ℝ) + 1) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have he : mvfderiv I (chi F n) p =
      (deriv (psiB : ℝ → ℝ) (logRadius F p / ((n : ℝ) + 1)) / ((n : ℝ) + 1)) •
        mvfderiv I (logRadius F) p := by
    ext v
    exact mvfderiv_chi F n p v
  have hd : Pointwise.dfNorm I (chi F n) p ≤
      (Kpsi / ((n : ℝ) + 1)) * Pointwise.dfNorm I (logRadius F) p := by
    unfold Pointwise.dfNorm
    rw [he, MS.dual_norm_smul I p, abs_div, abs_of_pos (npos n)]
    apply mul_le_mul_of_nonneg_right _ (Pointwise.dfNorm_nonneg I (logRadius F) p)
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using
      (Kpsi_spec (logRadius F p / ((n : ℝ) + 1)))) (npos n).le
  calc
    _ ≤ rho p * ((Kpsi / ((n : ℝ) + 1)) * Pointwise.dfNorm I (logRadius F) p) :=
      mul_le_mul_of_nonneg_left hd (hρ p)
    _ = (Kpsi / ((n : ℝ) + 1)) * (rho p * Pointwise.dfNorm I (logRadius F) p) := by ring
    _ ≤ (Kpsi / ((n : ℝ) + 1)) * (2 * C) :=
      mul_le_mul_of_nonneg_left (weighted_dfNorm_logRadius_le F hC hρ hbound p)
        (div_nonneg Kpsi_nonneg (npos n).le)
    _ = _ := by ring

/-- A proper immersion constructs the original geometric C1 exhaustion;
no cutoff functions or approximation package are assumed. -/
def exhaustion [FiniteDimensional ℝ E] [T2Space M]
    {rho : M → ℝ} {C : ℝ} (hproper : IsProperMap F.toFun)
    (hC : 0 ≤ C) (hρ : ∀ p, 0 ≤ rho p)
    (hbound : ∀ p, rho p ≤ C * (1 + ‖F.toFun p‖)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    CutoffExhaustion I rho :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  { chi := chi F
    smooth := fun n ↦ (contMDiff_chi F n).of_le (by norm_num)
    compact := hasCompactSupport_chi F hproper
    nonneg := fun n p ↦ (chi_bounds F n p).1
    le_one := fun n p ↦ (chi_bounds F n p).2
    eventually_one := chi_eventually_one F
    grad_bound := fun n ↦ (2 * C * Kpsi) / ((n : ℝ) + 1)
    grad_le := weighted_dfNorm_chi_le F hC hρ hbound
    grad_tendsto := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C * Kpsi) }

end SteklovLean.ImmersionLogCutoff

/-- info: 'SteklovLean.ImmersionLogCutoff.ambientLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.ambientLog

/-- info: 'SteklovLean.ImmersionLogCutoff.contDiff_ambientLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.contDiff_ambientLog

/-- info: 'SteklovLean.ImmersionLogCutoff.hasFDerivAt_ambientLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.hasFDerivAt_ambientLog

/-- info: 'SteklovLean.ImmersionLogCutoff.logRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.logRadius

/-- info: 'SteklovLean.ImmersionLogCutoff.contMDiff_logRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.contMDiff_logRadius

/-- info: 'SteklovLean.ImmersionLogCutoff.logRadius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.logRadius_nonneg

/-- info: 'SteklovLean.ImmersionLogCutoff.chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.chi

/-- info: 'SteklovLean.ImmersionLogCutoff.contMDiff_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.contMDiff_chi

/-- info: 'SteklovLean.ImmersionLogCutoff.chi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.chi_bounds

/-- info: 'SteklovLean.ImmersionLogCutoff.chi_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.chi_eventually_one

/-- info: 'SteklovLean.ImmersionLogCutoff.chi_zero_of_large_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.chi_zero_of_large_norm

/-- info: 'SteklovLean.ImmersionLogCutoff.hasCompactSupport_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.hasCompactSupport_chi

/-- info: 'SteklovLean.ImmersionLogCutoff.mvfderiv_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.mvfderiv_chi

/-- info: 'SteklovLean.ImmersionLogCutoff.mvfderiv_logRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.mvfderiv_logRadius

/-- info: 'SteklovLean.ImmersionLogCutoff.norm_ambientDifferential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.norm_ambientDifferential

/-- info: 'SteklovLean.ImmersionLogCutoff.dfNorm_logRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.dfNorm_logRadius_le

/-- info: 'SteklovLean.ImmersionLogCutoff.weighted_dfNorm_logRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.weighted_dfNorm_logRadius_le

/-- info: 'SteklovLean.ImmersionLogCutoff.weighted_dfNorm_chi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.weighted_dfNorm_chi_le

/-- info: 'SteklovLean.ImmersionLogCutoff.exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionLogCutoff.exhaustion
