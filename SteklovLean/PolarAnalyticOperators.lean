module

public import SteklovLean.AnalyticLinearVectorField
public import SteklovLean.PolarReciprocalCoordinate

@[expose] public section

/-! # Analytic operators for repeated physical polar differentiation

The angular operator is the actual derivative in direction `-I*z`. The
radial recursion records the extra inverse-radius factor at each step.
Both preserve the genuine zero first jet on the same analytic disk.
-/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace SteklovLean.PolarAnalyticOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open AnalyticLinearVectorField PolarReciprocalCoordinate

/-- The actual angular vector field in reciprocal complex coordinates. -/
def angularLinear : ℂ →L[ℝ] ℂ := -Complex.I • ContinuousLinearMap.id ℝ ℂ

/-- Repeated application of the angular vector field to the actual function. -/
def angularIter : ℕ → (ℂ → E) → ℂ → E
  | 0, f => f
  | n + 1, f => act angularLinear (angularIter n f)

/-- The radial coefficient after removing the explicit inverse-radius power. -/
def radialIter : ℕ → (ℂ → E) → ℂ → E
  | 0, f => f
  | n + 1, f => fun z ↦ -(n : ℝ) • radialIter n f z -
      act (ContinuousLinearMap.id ℝ ℂ) (radialIter n f) z

/-- Every angular coefficient is analytic on the original disk and retains
the actual vanishing value and first differential. -/
theorem angular_regular {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (n : ℕ) :
    AnalyticOnNhd ℝ (angularIter n f) (ball 0 R) ∧ angularIter n f 0 = 0 ∧
      HasFDerivAt (angularIter n f) (0 : ℂ →L[ℝ] E) 0 := by
  induction n with
  | zero => exact ⟨hf, hf0, hd⟩
  | succ n ih => exact preserves_zero_jet angularLinear hR ih.1 ih.2.2.fderiv

/-- Every radial coefficient is analytic on the same disk and retains the
actual vanishing first jet; the order is not assumed as a formal series. -/
theorem radial_regular {f : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (ball 0 R)) (hf0 : f 0 = 0)
    (hd : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0) (n : ℕ) :
    AnalyticOnNhd ℝ (radialIter n f) (ball 0 R) ∧ radialIter n f 0 = 0 ∧
      HasFDerivAt (radialIter n f) (0 : ℂ →L[ℝ] E) 0 := by
  induction n with
  | zero => exact ⟨hf, hf0, hd⟩
  | succ n ih =>
    have hE := preserves_zero_jet (ContinuousLinearMap.id ℝ ℂ) hR ih.1 ih.2.2.fderiv
    refine ⟨fun z hz ↦ (analyticAt_const.smul (ih.1 z hz)).sub (hE.1 z hz),
      by simp [radialIter, ih.2.1, hE.2.1], ?_⟩
    have hh := (ih.2.2.const_smul (-(n : ℝ))).sub hE.2.2
    convert! hh using 1
    simp

/-- The angular operator is the actual derivative of the polar composition. -/
theorem hasDerivAt_angular_comp {f : ℂ → E} (r φ : ℝ)
    (hf : DifferentiableAt ℝ f (reciprocal r φ)) :
    HasDerivAt (fun θ ↦ f (reciprocal r θ)) (act angularLinear f (reciprocal r φ)) φ := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_angular r φ)
  convert! hh using 1

/-- The Euler operator gives the actual radial derivative with one explicit
extra inverse radius. -/
theorem hasDerivAt_radial_comp {f : ℂ → E} {r : ℝ} (hr : r ≠ 0) (φ : ℝ)
    (hf : DifferentiableAt ℝ f (reciprocal r φ)) :
    HasDerivAt (fun s ↦ f (reciprocal s φ))
      (-r⁻¹ • act (ContinuousLinearMap.id ℝ ℂ) f (reciprocal r φ)) r := by
  have hh := hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_radial hr φ)
  convert! hh using 1
  have he : -(r ^ 2)⁻¹ • Complex.exp (-(φ : ℂ) * Complex.I) = -r⁻¹ • reciprocal r φ := by
    simp only [reciprocal, smul_smul, pow_two, mul_inv, neg_mul]
  rw [he, map_smul]
  rfl

end SteklovLean.PolarAnalyticOperators

/-- info: 'SteklovLean.PolarAnalyticOperators.angularLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.angularLinear

/-- info: 'SteklovLean.PolarAnalyticOperators.angularIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.angularIter

/-- info: 'SteklovLean.PolarAnalyticOperators.radialIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.radialIter

/-- info: 'SteklovLean.PolarAnalyticOperators.angular_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.angular_regular

/-- info: 'SteklovLean.PolarAnalyticOperators.radial_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.radial_regular

/-- info: 'SteklovLean.PolarAnalyticOperators.hasDerivAt_angular_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.hasDerivAt_angular_comp

/-- info: 'SteklovLean.PolarAnalyticOperators.hasDerivAt_radial_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarAnalyticOperators.hasDerivAt_radial_comp
