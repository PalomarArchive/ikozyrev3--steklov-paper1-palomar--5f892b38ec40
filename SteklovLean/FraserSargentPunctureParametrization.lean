module

public import SteklovLean.FraserSargentMetricDecay
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Fraser–Sargent parametrization on its actual punctured-disk coordinate

Integer frequencies make the four coordinates single-valued functions of
zeta. This gives descent to the angular quotient without a chosen branch of
arg or log in the position map.
-/
noncomputable section
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
namespace SteklovLean.FraserSargentPunctureParametrization
open FraserSargentParametrization HuberOssermanBridge

/-- The literal low and high pairs in the article's puncture coordinate. -/
def punctureCoordinates (k l : ℕ) (s : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![s*(k : ℝ)/2 * ((z⁻¹)^l - conj (z^l)).re,
    s*(k : ℝ)/2 * ((z⁻¹)^l - conj (z^l)).im,
    s*(l : ℝ)/2 * ((z⁻¹)^k + conj (z^k)).re,
    s*(l : ℝ)/2 * ((z⁻¹)^k + conj (z^k)).im]

def puncturePosition (k l : ℕ) (s : ℝ) (z : ℂ) : Ambient :=
  WithLp.toLp 2 (punctureCoordinates k l s z)

private theorem puncture_inv_pow (n : ℕ) (t θ : ℝ) :
    (cylinderPunctureCoord t θ)⁻¹ ^ n =
      Complex.exp (((n : ℝ)*t : ℝ) + ((n : ℝ)*θ : ℝ) * Complex.I) := by
  unfold cylinderPunctureCoord
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem puncture_conj_pow (n : ℕ) (t θ : ℝ) :
    conj (cylinderPunctureCoord t θ ^ n) =
      Complex.exp ((-(n : ℝ)*t : ℝ) + ((n : ℝ)*θ : ℝ) * Complex.I) := by
  unfold cylinderPunctureCoord
  rw [← Complex.exp_nat_mul, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  push_cast
  ring

/-- Exact equality with the original real-cover four-coordinate formula. -/
theorem punctureCoordinates_cylinder (k l : ℕ) (s t θ : ℝ) :
    punctureCoordinates k l s (cylinderPunctureCoord t θ) =
      coordinates (k : ℝ) (l : ℝ) s t θ := by
  rw [coordinates_exponential]
  unfold punctureCoordinates
  rw [puncture_inv_pow, puncture_inv_pow, puncture_conj_pow, puncture_conj_pow]
  have hexp (a b : ℝ) : Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I) =
      (Real.exp a : ℂ) * ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) := by
    rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, hexp, hexp, hexp]
  ext i
  fin_cases i <;>
    norm_num only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Matrix.cons_val_zero,
      Matrix.cons_val_succ] <;> ring_nf

/-- No branch choices appear in the descended position. -/
theorem puncturePosition_cylinder (k l : ℕ) (s t θ : ℝ) :
    puncturePosition k l s (cylinderPunctureCoord t θ) =
      position (k : ℝ) (l : ℝ) s t θ := by
  unfold puncturePosition position
  rw [punctureCoordinates_cylinder]

/-- Actual smoothness on the entire nonzero puncture-coordinate plane. -/
theorem puncturePosition_contDiffAt (k l : ℕ) (s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (puncturePosition k l s) z := by
  have hlow : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z⁻¹)^l - conj (z^l)) z :=
    ((contDiffAt_id.inv hz).pow l).sub
      (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_id.pow l))
  have hhigh : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z⁻¹)^k + conj (z^k)) z :=
    ((contDiffAt_id.inv hz).pow k).add
      (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_id.pow k))
  have hc : ContDiffAt ℝ ∞ (punctureCoordinates k l s) z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z hlow)
    · exact contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z hlow)
    · exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z hhigh)
    · exact contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z hhigh)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.contDiffAt.comp z hc

/-- The actual position on the angular quotient, via its puncture coordinate. -/
def circlePosition (k l : ℕ) (s t : ℝ) (θ : AddCircle (2*Real.pi)) : Ambient :=
  puncturePosition k l s (cylinderPunctureCoordCircle t θ)

theorem circlePosition_coe (k l : ℕ) (s t θ : ℝ) :
    circlePosition k l s t (θ : AddCircle (2*Real.pi)) =
      position (k : ℝ) (l : ℝ) s t θ := by
  unfold circlePosition
  rw [cylinderPunctureCoordCircle_coe, puncturePosition_cylinder]

/-- Continuity on the entire actual cylinder quotient. -/
theorem circlePosition_continuous (k l : ℕ) (s : ℝ) :
    Continuous (fun q : ℝ × AddCircle (2*Real.pi) ↦ circlePosition k l s q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  change ContinuousAt (puncturePosition k l s ∘ cylinderPunctureCoordCircleUncurried) q
  exact (puncturePosition_contDiffAt k l s _
    (cylinderPunctureCoordCircle_ne_zero q.1 q.2)).continuousAt.comp
      (f := cylinderPunctureCoordCircleUncurried) (x := q)
      continuous_cylinderPunctureCoordCircleUncurried.continuousAt

/-- The position really descends across the angular deck transformation. -/
theorem position_periodic (k l : ℕ) (s t : ℝ) :
    Function.Periodic (position (k : ℝ) (l : ℝ) s t) (2*Real.pi) := by
  intro θ
  rw [← puncturePosition_cylinder, ← puncturePosition_cylinder,
    cylinderPunctureCoord_add_two_pi]

/-- Coprime frequencies separate points; this is the exact algebraic
reason that the angular quotient has no remaining multiple cover. -/
theorem eq_of_coprime_powers {k l : ℕ} (hcop : k.Coprime l)
    {z w : ℂ} (hw : w ≠ 0) (hk : z^k = w^k) (hl : z^l = w^l) : z = w := by
  have h1 : (z/w)^k = 1 := by rw [div_pow, hk]; exact div_self (pow_ne_zero _ hw)
  have h2 : (z/w)^l = 1 := by rw [div_pow, hl]; exact div_self (pow_ne_zero _ hw)
  have h : z/w = 1 := (pow_eq_one_iff_of_coprime hcop).mp ⟨h1, h2⟩
  exact (div_eq_one_iff_eq hw).mp h

private def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*Complex.I)

private theorem phase_trig (θ : ℝ) :
    phase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ)*Complex.I := by
  have h := Complex.exp_add_mul_I (0 : ℂ) (θ : ℂ)
  simpa only [phase, zero_add, Complex.exp_zero, one_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] using h

private theorem phase_pow (n : ℕ) (θ : ℝ) : phase θ ^ n = phase ((n : ℝ)*θ) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem low_pair (k l s t θ : ℝ) :
    (coordinates k l s t θ 0 : ℂ) + (coordinates k l s t θ 1 : ℂ)*Complex.I =
      (s*k*Real.sinh (l*t) : ℂ) * phase (l*θ) := by
  rw [phase_trig]
  apply Complex.ext <;>
    norm_num only [coordinates, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring_nf

private theorem high_pair (k l s t θ : ℝ) :
    (coordinates k l s t θ 2 : ℂ) + (coordinates k l s t θ 3 : ℂ)*Complex.I =
      (s*l*Real.cosh (k*t) : ℂ) * phase (k*θ) := by
  rw [phase_trig]
  apply Complex.ext <;>
    norm_num only [coordinates, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring_nf

/-- Radius is independent of the angular lift, at every time and scale. -/
theorem position_norm_angle_independent (k l s t θ φ : ℝ) :
    ‖position k l s t θ‖ = ‖position k l s t φ‖ := by
  have hθ := position_squared_norm k l s t θ
  have hφ := position_squared_norm k l s t φ
  rw [real_inner_self_eq_norm_sq] at hθ hφ
  nlinarith [norm_nonneg (position k l s t θ), norm_nonneg (position k l s t φ)]

/-- The full positive half-cylinder is injectively parametrized on its
actual angular quotient for coprime positive frequencies. -/
theorem circlePosition_injective_positive (k l : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hcop : k.Coprime l) :
    Set.InjOn (fun q : ℝ × AddCircle (2*Real.pi) ↦ circlePosition k l s q.1 q.2)
      {q | 0 < q.1} := by
  rintro ⟨t, θ⟩ ht ⟨u, φ⟩ hu heq
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2*Real.pi)) θ
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2*Real.pi)) φ
  change circlePosition k l s t (θ : AddCircle (2*Real.pi)) =
    circlePosition k l s u (φ : AddCircle (2*Real.pi)) at heq
  rw [circlePosition_coe, circlePosition_coe] at heq
  have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlr : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have htime : t = u := by
    have hnorm := congrArg norm heq
    rw [position_norm_angle_independent (k : ℝ) (l : ℝ) s u φ θ] at hnorm
    rcases lt_trichotomy t u with h | h | h
    · have hlt := FraserSargentBoundaryRoot.position_norm_lt_of_time_lt
        (k : ℝ) (l : ℝ) s t u θ hkr hlr hs ht h
      linarith
    · exact h
    · have hlt := FraserSargentBoundaryRoot.position_norm_lt_of_time_lt
        (k : ℝ) (l : ℝ) s u t θ hkr hlr hs hu h
      linarith
  subst u
  have heqc : coordinates (k : ℝ) (l : ℝ) s t θ =
      coordinates (k : ℝ) (l : ℝ) s t φ := congrArg (WithLp.ofLp) heq
  have hlow := congrArg (fun v : Fin 4 → ℝ ↦ (v 0 : ℂ)+(v 1 : ℂ)*Complex.I) heqc
  have hhigh := congrArg (fun v : Fin 4 → ℝ ↦ (v 2 : ℂ)+(v 3 : ℂ)*Complex.I) heqc
  rw [low_pair, low_pair] at hlow
  rw [high_pair, high_pair] at hhigh
  have hlo : (s*(k : ℝ)*Real.sinh ((l : ℝ)*t) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero hs hkr.ne')
      (Real.sinh_pos_iff.mpr (mul_pos hlr ht)).ne'
  have hhi : (s*(l : ℝ)*Real.cosh ((k : ℝ)*t) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero hs hlr.ne') (Real.cosh_pos _).ne'
  have hpl : phase θ ^ l = phase φ ^ l := by
    rw [phase_pow, phase_pow]
    exact mul_left_cancel₀ hlo hlow
  have hpk : phase θ ^ k = phase φ ^ k := by
    rw [phase_pow, phase_pow]
    exact mul_left_cancel₀ hhi hhigh
  have hphase := eq_of_coprime_powers hcop (Complex.exp_ne_zero _) hpk hpl
  have hcoord : cylinderPoleCoordCircle 0 (θ : AddCircle (2*Real.pi)) =
      cylinderPoleCoordCircle 0 (φ : AddCircle (2*Real.pi)) := by
    rw [cylinderPoleCoordCircle_coe, cylinderPoleCoordCircle_coe]
    simpa only [cylinderPoleCoord, Complex.ofReal_zero, zero_add,
      mul_comm Complex.I, phase] using hphase
  have hpair : ((0 : ℝ), (θ : AddCircle (2*Real.pi))) =
      ((0 : ℝ), (φ : AddCircle (2*Real.pi))) :=
    @injective_cylinderPoleCoordCircleUncurried
      (0, (θ : AddCircle (2*Real.pi))) ((0 : ℝ), (φ : AddCircle (2*Real.pi))) hcoord
  have hangle : (θ : AddCircle (2*Real.pi)) = (φ : AddCircle (2*Real.pi)) :=
    congrArg Prod.snd hpair
  exact Prod.ext rfl hangle

/-- The branch-free parametrization is injective throughout the punctured
unit disk for coprime positive frequencies and nonzero scale. -/
theorem puncturePosition_injective_disk (k l : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hcop : k.Coprime l) :
    Set.InjOn (puncturePosition k l s) {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} := by
  intro z hz w hw heq
  let t := -Real.log ‖z‖
  let u := -Real.log ‖w‖
  have ht : 0 < t := by
    dsimp [t]
    have h : Real.log ‖z‖ < 0 := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz.1)).mpr
      (by simpa only [Real.exp_zero] using hz.2)
    linarith
  have hu : 0 < u := by
    dsimp [u]
    have h : Real.log ‖w‖ < 0 := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw.1)).mpr
      (by simpa only [Real.exp_zero] using hw.2)
    linarith
  have hzread : cylinderPunctureCoord t (-Complex.arg z) = z :=
    cylinderPunctureCoord_eq_of_nonzero hz.1
  have hwread : cylinderPunctureCoord u (-Complex.arg w) = w :=
    cylinderPunctureCoord_eq_of_nonzero hw.1
  have hpair : (t, ((-(Complex.arg z) : ℝ) : AddCircle (2*Real.pi))) =
      (u, ((-(Complex.arg w) : ℝ) : AddCircle (2*Real.pi))) := by
    apply circlePosition_injective_positive k l s hk hl hs hcop ht hu
    change circlePosition k l s t ((-(Complex.arg z) : ℝ) : AddCircle (2*Real.pi)) =
      circlePosition k l s u ((-(Complex.arg w) : ℝ) : AddCircle (2*Real.pi))
    rw [circlePosition_coe, circlePosition_coe, ← puncturePosition_cylinder,
      ← puncturePosition_cylinder, hzread, hwread]
    exact heq
  have hread := congrArg cylinderPunctureCoordCircleUncurried hpair
  change cylinderPunctureCoordCircle t ((-(Complex.arg z) : ℝ) : AddCircle (2*Real.pi)) =
    cylinderPunctureCoordCircle u ((-(Complex.arg w) : ℝ) : AddCircle (2*Real.pi)) at hread
  simpa only [cylinderPunctureCoordCircle_coe, hzread, hwread] using hread

/-- Exterior location and exact sphere level on the actual puncture disk,
including its boundary circle. The radial inequality selects the genuine
positive exterior half, not the full two-sided quotient. -/
theorem puncturePosition_exterior_sphere (k l : ℕ) (T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T)
    (z : ℂ) (hz : z ≠ 0) (hr : ‖z‖ ≤ Real.exp (-T)) :
    1 ≤ ‖puncturePosition k l (boundaryScale (k : ℝ) (l : ℝ) T) z‖ ∧
      (‖puncturePosition k l (boundaryScale (k : ℝ) (l : ℝ) T) z‖ = 1 ↔
        ‖z‖ = Real.exp (-T)) := by
  let t := -Real.log ‖z‖
  have ht : T ≤ t := by
    dsimp [t]
    have hlog : Real.log ‖z‖ ≤ -T :=
      (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hr
    linarith
  have hread := cylinderPunctureCoord_eq_of_nonzero hz
  have heq : puncturePosition k l (boundaryScale (k : ℝ) (l : ℝ) T) z =
      position (k : ℝ) (l : ℝ) (boundaryScale (k : ℝ) (l : ℝ) T)
        t (-Complex.arg z) := by
    exact (congrArg (puncturePosition k l (boundaryScale (k : ℝ) (l : ℝ) T)) hread).symm.trans
      (puncturePosition_cylinder k l (boundaryScale (k : ℝ) (l : ℝ) T) t (-Complex.arg z))
  rw [heq]
  obtain ⟨hout, hsphere⟩ := FraserSargentBoundaryRoot.exterior_position_and_sphere_iff
    (k : ℝ) (l : ℝ) T t (-Complex.arg z) (Nat.cast_pos.mpr hk)
    (Nat.cast_pos.mpr hl) hT ht
  refine ⟨hout, hsphere.trans ?_⟩
  constructor
  · intro h
    have hn := congrArg norm hread
    rw [norm_cylinderPunctureCoord] at hn
    change Real.exp (-t) = ‖z‖ at hn
    rw [h] at hn
    exact hn.symm
  · intro h
    dsimp [t]
    rw [h, Real.log_exp]
    ring

/-- The explicit coefficient dictated by the cylinder-to-puncture conformal
change. Its identification with the manifold tensor metric is a separate
geometric obligation, not a field asserted here. -/
def punctureFactor (k l : ℕ) (s : ℝ) (z : ℂ) : ℝ :=
  metricFactor (k : ℝ) (l : ℝ) s (-Real.log ‖z‖) / ‖z‖^2

theorem punctureFactor_pos (k l : ℕ) (s : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hs : s ≠ 0) (z : ℂ) (hz : z ≠ 0) : 0 < punctureFactor k l s z := by
  exact div_pos (metricFactor_pos (k : ℝ) (l : ℝ) s _
    (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hl.ne') hs)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))

theorem punctureFactor_contDiffAt (k l : ℕ) (s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (punctureFactor k l s) z := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
  have ht : ContDiffAt ℝ ∞ (fun z : ℂ ↦ -Real.log ‖z‖) z :=
    (hn.log (norm_ne_zero_iff.mpr hz)).neg
  have hm : ContDiff ℝ ∞ (metricFactor (k : ℝ) (l : ℝ) s) := by
    unfold metricFactor
    fun_prop
  exact (hm.contDiffAt.comp z ht).div (hn.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

/-- The explicit puncture coefficient gives exactly the actual cylinder
coefficient under the regular-end definition's literal change of variables. -/
theorem cylinderMetricFactor_punctureFactor (k l : ℕ) (s t θ : ℝ) :
    IntrinsicRegularEndDefinition.cylinderMetricFactor (punctureFactor k l s) t θ =
      metricFactor (k : ℝ) (l : ℝ) s t := by
  unfold IntrinsicRegularEndDefinition.cylinderMetricFactor punctureFactor
  rw [norm_cylinderPunctureCoord, Real.log_exp, neg_neg]
  have he : Real.exp (-t)^2 = Real.exp (-2*t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact div_mul_cancel₀ _ (Real.exp_ne_zero _)

/-- The explicit puncture coefficient has the full cylinder normal form
and the same derived all-order error predicate. -/
theorem punctureFactor_regular_decay (k l : ℕ) (s T : ℝ)
    (hkl : l < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 ≤ T) :
    0 < (s*(k : ℝ)*(l : ℝ))^2/4 ∧
      (∀ t θ : ℝ,
        IntrinsicRegularEndDefinition.cylinderMetricFactor (punctureFactor k l s) t θ =
          (s*(k : ℝ)*(l : ℝ))^2/4 * Real.exp (2*(k : ℝ)*t) *
            (1+metricRelativeError (k : ℝ) (l : ℝ) t)) ∧
      IntrinsicRegularEndDefinition.DerivativeControlledExponentialDecay T
        (2*((k : ℝ)-(l : ℝ))) (fun t _ ↦ metricRelativeError (k : ℝ) (l : ℝ) t) := by
  obtain ⟨hc, hm, hd⟩ := FraserSargentMetricDecay.metric_normal_form_with_decay
    (k : ℝ) (l : ℝ) s T (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl) hs hT
  exact ⟨hc, fun t θ ↦ (cylinderMetricFactor_punctureFactor k l s t θ).trans (hm t), hd⟩

end SteklovLean.FraserSargentPunctureParametrization

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.punctureCoordinates_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.punctureCoordinates_cylinder

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.puncturePosition_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.puncturePosition_cylinder

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.puncturePosition_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.puncturePosition_contDiffAt

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.circlePosition_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.circlePosition_coe

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.circlePosition_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.circlePosition_continuous

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.position_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.position_periodic

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.eq_of_coprime_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.eq_of_coprime_powers

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.position_norm_angle_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.position_norm_angle_independent

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.circlePosition_injective_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.circlePosition_injective_positive

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.puncturePosition_injective_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.puncturePosition_injective_disk

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.puncturePosition_exterior_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.puncturePosition_exterior_sphere

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.punctureFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.punctureFactor_pos

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.punctureFactor_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.punctureFactor_contDiffAt

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.cylinderMetricFactor_punctureFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.cylinderMetricFactor_punctureFactor

/-- info: 'SteklovLean.FraserSargentPunctureParametrization.punctureFactor_regular_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPunctureParametrization.punctureFactor_regular_decay
