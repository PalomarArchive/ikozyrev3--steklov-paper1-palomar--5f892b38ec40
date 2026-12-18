module

public import SteklovLean.ConformalVariableOrderCutFlux
public import SteklovLean.CatenoidCutFluxInfiniteTail

@[expose] public section

/-!
# Representative independence for variable-order conformal heads

This module reuses the weighted-track dominated-convergence theorem for infinite decaying Fourier
tails.  It generalizes its head--tail orthogonality from the order-one catenoid head to the exact
conformal head of arbitrary order `N`: every tail frequency strictly above `N` is orthogonal to the
zero mode and all retained frequencies `1, ..., N`.

For two such summable high-frequency tails, the physical cut flux of the perturbed heads equals the
head--head flux at every sufficiently large cut.  Thus it equals the conformal paper's `omega`.
The remaining geometric obligation is to prove that the analytic remainder of every literal
physical harmonic function belongs to this summable high-tail class.
-/

open Real intervalIntegral MeasureTheory Filter Topology
open scoped Real Manifold ContDiff

noncomputable section

namespace SteklovLean.ConformalVariableOrderCutFluxTail

open SteklovLean.CatenoidCutFlux
open SteklovLean.CatenoidCutFluxRepIndependence
open SteklovLean.CatenoidCutFluxInfiniteTail
open SteklovLean.ConformalVariableOrderCutFlux
open SteklovLean.ConformalVariableOrderAsymptoticData
open SteklovLean.ConformalArticleAsymptoticExtraction

/-- A real cosine--sine character at an integer frequency. -/
def integerAngularMode (k : ℤ) (a b θ : ℝ) : ℝ :=
  a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ)

@[fun_prop] theorem continuous_integerAngularMode (k : ℤ) (a b : ℝ) :
    Continuous (integerAngularMode k a b) := by
  unfold integerAngularMode
  fun_prop

/-- A frequency `k > j+1` is orthogonal to the retained frequency `j+1`. -/
theorem integral_integerAngularMode_mul_angularMode_of_gt
    {k : ℤ} {j : ℕ} (hjk : (j : ℤ) + 1 < k) (a b A B : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      integerAngularMode k a b θ * angularMode j A B θ) = 0 := by
  let l : ℤ := (j : ℤ) + 1
  have hm : k - l ≠ 0 := by dsimp [l]; omega
  have hp : k + l ≠ 0 := by dsimp [l]; omega
  have icc := integral_cosk_cosl (k := k) (l := l) hm hp
  have iss := integral_sink_sinl (k := k) (l := l) hm hp
  have ics := integral_cosk_sinl (k := k) (l := l) hm hp
  have isc := integral_sink_cosl (k := k) (l := l) hm hp
  have hlcast : (l : ℝ) = (j : ℝ) + 1 := by simp [l]
  simp only [integerAngularMode, angularMode, ← hlcast]
  rw [show (fun θ => (a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ)) *
        (A * Real.cos ((l : ℝ) * θ) + B * Real.sin ((l : ℝ) * θ))) =
      (fun θ => (a * A) * (Real.cos ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) +
        ((a * B) * (Real.cos ((k : ℝ) * θ) * Real.sin ((l : ℝ) * θ)) +
        ((b * A) * (Real.sin ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) +
        (b * B) * (Real.sin ((k : ℝ) * θ) * Real.sin ((l : ℝ) * θ)))))
      from by funext θ; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    icc, ics, isc, iss]
  ring

/-- Every integer frequency strictly above `N` is orthogonal to a finite Fourier polynomial whose
frequencies are exactly `0, 1, ..., N`. -/
theorem integral_integerAngularMode_mul_fourierPolynomial_of_high
    (N : ℕ) {k : ℤ} (hk : (N : ℤ) < k) (a b a0 : ℝ)
    (A B : Fin N → ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      integerAngularMode k a b θ * fourierPolynomial N a0 A B θ) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have havg : (∫ θ in (0 : ℝ)..(2 * Real.pi), integerAngularMode k a b θ) = 0 := by
    unfold integerAngularMode
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_intMul hk0, integral_sin_intMul hk0]
    ring
  unfold fourierPolynomial
  rw [show (fun θ => integerAngularMode k a b θ *
        (a0 + ∑ j : Fin N, angularMode j.1 (A j) (B j) θ)) =
      fun θ => a0 * integerAngularMode k a b θ +
        ∑ j : Fin N, integerAngularMode k a b θ * angularMode j.1 (A j) (B j) θ from by
      funext θ
      rw [mul_add, Finset.mul_sum]
      ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, havg]
  have hsum : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ j : Fin N, integerAngularMode k a b θ * angularMode j.1 (A j) (B j) θ) =
      ∑ j : Fin N, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        integerAngularMode k a b θ * angularMode j.1 (A j) (B j) θ) := by
    simpa only [Finset.sum_apply] using
      (intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun j θ => integerAngularMode k a b θ * angularMode j.1 (A j) (B j) θ)
        (fun j _ => ((continuous_integerAngularMode k a b).mul
          (continuous_angularMode j.1 (A j) (B j))).intervalIntegrable _ _))
  rw [hsum]
  simp only [mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  apply integral_integerAngularMode_mul_angularMode_of_gt
  have hj : (j.1 : ℤ) + 1 ≤ N := by
    exact_mod_cast j.2
  omega

/-- A single pure decaying frequency above the retained order has zero cut flux against the entire
variable-order conformal head. -/
theorem catenoidCutFlux_conformalHead_decayMode
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) {k : ℤ} (hk : (N : ℤ) < k)
    (a b R : ℝ) :
    catenoidCutFlux (conformalHead N c d) (decayMode k a b) R = 0 := by
  rw [catenoidCutFlux]
  simp only [deriv_conformalHead, deriv_decayMode_σ]
  let A : ℝ → ℝ := integerAngularMode k a b
  have hA : ∀ θ, a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ) = A θ :=
    fun _ => rfl
  rw [show (fun θ => decayMode k a b R θ * conformalHeadD N c d R θ -
        conformalHead N c d R θ *
          (-(k : ℝ) * Real.exp (-(k : ℝ) * R) *
            (a * Real.cos ((k : ℝ) * θ) + b * Real.sin ((k : ℝ) * θ)))) =
      fun θ => Real.exp (-(k : ℝ) * R) *
          (A θ * conformalHeadD N c d R θ) +
        ((k : ℝ) * Real.exp (-(k : ℝ) * R)) *
          (A θ * conformalHead N c d R θ) from by
      funext θ
      simp only [decayMode, A, integerAngularMode]
      ring]
  have hAc : Continuous A := continuous_integerAngularMode k a b
  have hDc : Continuous (fun θ => conformalHeadD N c d R θ) :=
    continuous_fourierPolynomial _ _ _ _
  have hHc : Continuous (fun θ => conformalHead N c d R θ) :=
    continuous_fourierPolynomial _ _ _ _
  have hi1 : IntervalIntegrable
      (fun θ => Real.exp (-(k : ℝ) * R) * (A θ * conformalHeadD N c d R θ))
      volume 0 (2 * Real.pi) :=
    ((hAc.mul hDc).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => ((k : ℝ) * Real.exp (-(k : ℝ) * R)) *
        (A θ * conformalHead N c d R θ)) volume 0 (2 * Real.pi) :=
    ((hAc.mul hHc).const_mul _).intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add hi1 hi2
  rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hzD : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      A θ * conformalHeadD N c d R θ) = 0 := by
    exact integral_integerAngularMode_mul_fourierPolynomial_of_high N hk a b (c 0)
      (radialRealD c d R) (radialImaginaryD c d R)
  have hz : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      A θ * conformalHead N c d R θ) = 0 := by
    exact integral_integerAngularMode_mul_fourierPolynomial_of_high N hk a b (d 0 + c 0 * R)
      (radialReal c d R) (radialImaginary c d R)
  rw [hzD, hz]
  ring

theorem continuous_conformalHead_val
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) (R : ℝ) :
    Continuous (fun θ => conformalHead N c d R θ) :=
  continuous_fourierPolynomial _ _ _ _

theorem continuous_conformalHead_deriv
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) (R : ℝ) :
    Continuous (fun θ => deriv (fun σ => conformalHead N c d σ θ) R) := by
  simp only [deriv_conformalHead]
  exact continuous_fourierPolynomial _ _ _ _

theorem differentiableAt_conformalHead
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) (R θ : ℝ) :
    DifferentiableAt ℝ (fun σ => conformalHead N c d σ θ) R :=
  (hasDerivAt_conformalHead N c d R θ).differentiableAt

/-- Dominated convergence upgrades single-mode orthogonality to every admissible infinite tail all
of whose frequencies lie strictly above the retained order. -/
theorem catenoidCutFlux_conformalHead_tailField
    (N : ℕ) (c d : Fin (2 * N + 1) → ℝ) (T : AdmissibleTail)
    (hhigh : ∀ j, (N : ℤ) < T.k j) {R : ℝ} (hR : T.σ₀ < R) :
    catenoidCutFlux (conformalHead N c d) (tailField T) R = 0 := by
  have hHS := catenoidCutFlux_fixed_tailField_hasSum T (conformalHead N c d) hR
    (continuous_conformalHead_val N c d R) (continuous_conformalHead_deriv N c d R)
  have hz : (fun j => catenoidCutFlux (conformalHead N c d)
      (decayMode (T.k j) (T.α j) (T.β j)) R) = fun _ => 0 := by
    funext j
    exact catenoidCutFlux_conformalHead_decayMode N c d (hhigh j) (T.α j) (T.β j) R
  rw [hz] at hHS
  exact hHS.unique hasSum_zero

/-! ## Two perturbed variable-order heads -/

/-- Adding two admissible tails above the retained order does not change the physical cut flux. -/
theorem catenoidCutFlux_conformalHead_representative_independence
    (N : ℕ) (c d C D : Fin (2 * N + 1) → ℝ)
    (T T' : AdmissibleTail)
    (hhigh : ∀ j, (N : ℤ) < T.k j) (hhigh' : ∀ j, (N : ℤ) < T'.k j)
    {R : ℝ} (hR : T.σ₀ < R) (hR' : T'.σ₀ < R) :
    catenoidCutFlux
        (fun σ θ => conformalHead N c d σ θ + tailField T σ θ)
        (fun σ θ => conformalHead N C D σ θ + tailField T' σ θ) R =
      headCutFlux N c d C D R := by
  have cu := continuous_conformalHead_val N c d R
  have cv := continuous_conformalHead_val N C D R
  have cTu := continuous_tailField_val T hR
  have cTv := continuous_tailField_val T' hR'
  have cdu := continuous_conformalHead_deriv N c d R
  have cdv := continuous_conformalHead_deriv N C D R
  have cdTu := continuous_tailField_deriv T hR
  have cdTv := continuous_tailField_deriv T' hR'
  have cVval : Continuous
      (fun θ => conformalHead N C D R θ + tailField T' R θ) := cv.add cTv
  have cVderiv : Continuous
      (fun θ => deriv (fun σ => conformalHead N C D σ θ + tailField T' σ θ) R) := by
    have heq : (fun θ => deriv (fun σ => conformalHead N C D σ θ + tailField T' σ θ) R) =
        fun θ => deriv (fun σ => conformalHead N C D σ θ) R +
          deriv (fun σ => tailField T' σ θ) R := by
      funext θ
      exact deriv_add (differentiableAt_conformalHead N C D R θ)
        (differentiableAt_tailField_σ T' hR')
    rw [heq]
    exact cdv.add cdTv
  rw [catenoidCutFlux_add_left (conformalHead N c d) (tailField T)
        (fun σ θ => conformalHead N C D σ θ + tailField T' σ θ) R
        (fun θ => differentiableAt_conformalHead N c d R θ)
        (fun _ => differentiableAt_tailField_σ T hR)
        (fluxIntegrable (conformalHead N c d)
          (fun σ θ => conformalHead N C D σ θ + tailField T' σ θ) R
          (fun θ => deriv (fun σ => conformalHead N c d σ θ) R)
          (fun θ => deriv (fun σ => conformalHead N C D σ θ + tailField T' σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cu cVval cdu cVderiv)
        (fluxIntegrable (tailField T)
          (fun σ θ => conformalHead N C D σ θ + tailField T' σ θ) R
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun θ => deriv (fun σ => conformalHead N C D σ θ + tailField T' σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTu cVval cdTu cVderiv),
      catenoidCutFlux_add_right (conformalHead N c d) (conformalHead N C D)
        (tailField T') R
        (fun θ => differentiableAt_conformalHead N C D R θ)
        (fun _ => differentiableAt_tailField_σ T' hR')
        (fluxIntegrable (conformalHead N C D) (conformalHead N c d) R
          (fun θ => deriv (fun σ => conformalHead N C D σ θ) R)
          (fun θ => deriv (fun σ => conformalHead N c d σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cv cu cdv cdu)
        (fluxIntegrable (tailField T') (conformalHead N c d) R
          (fun θ => deriv (fun σ => tailField T' σ θ) R)
          (fun θ => deriv (fun σ => conformalHead N c d σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTv cu cdTv cdu),
      catenoidCutFlux_add_right (tailField T) (conformalHead N C D)
        (tailField T') R
        (fun θ => differentiableAt_conformalHead N C D R θ)
        (fun _ => differentiableAt_tailField_σ T' hR')
        (fluxIntegrable (conformalHead N C D) (tailField T) R
          (fun θ => deriv (fun σ => conformalHead N C D σ θ) R)
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cv cTu cdv cdTu)
        (fluxIntegrable (tailField T') (tailField T) R
          (fun θ => deriv (fun σ => tailField T' σ θ) R)
          (fun θ => deriv (fun σ => tailField T σ θ) R)
          (fun _ => rfl) (fun _ => rfl) cTv cTu cdTv cdTu)]
  have z1 : catenoidCutFlux (conformalHead N c d) (tailField T') R = 0 :=
    catenoidCutFlux_conformalHead_tailField N c d T' hhigh' hR'
  have z2 : catenoidCutFlux (tailField T) (conformalHead N C D) R = 0 := by
    rw [catenoidCutFlux_swap (conformalHead N C D) (tailField T) R,
      catenoidCutFlux_conformalHead_tailField N C D T hhigh hR, neg_zero]
  have z3 : catenoidCutFlux (tailField T) (tailField T') R = 0 :=
    catenoidCutFlux_tailField_tailField T T' hR hR'
  simp only [headCutFlux]
  rw [z1, z2, z3]
  ring

/-- The exact `omega` formula for arbitrary variable-order heads with admissible high tails. -/
theorem catenoidCutFlux_conformalHead_with_tails_eq
    (N : ℕ) (c d C D : Fin (2 * N + 1) → ℝ)
    (T T' : AdmissibleTail)
    (hhigh : ∀ j, (N : ℤ) < T.k j) (hhigh' : ∀ j, (N : ℤ) < T'.k j)
    {R : ℝ} (hR : T.σ₀ < R) (hR' : T'.σ₀ < R) :
    catenoidCutFlux
        (fun σ θ => conformalHead N c d σ θ + tailField T σ θ)
        (fun σ θ => conformalHead N C D σ θ + tailField T' σ θ) R =
      2 * Real.pi * (dotProduct c D - dotProduct d C) := by
  rw [catenoidCutFlux_conformalHead_representative_independence N c d C D T T'
      hhigh hhigh' hR hR', headCutFlux_eq_dotProduct]

/-! ## Every end, with varying orders -/

/-- Sum of the actual cut fluxes of independently perturbed heads over all ends. -/
def totalPerturbedHeadCutFlux (J : Type*) [Fintype J] (order : J → ℕ)
    (u v : Data J order) (T T' : J → AdmissibleTail) (R : J → ℝ) : ℝ :=
  ∑ l, catenoidCutFlux
    (fun σ θ => conformalHead (order l) (u.1 l) (u.2 l) σ θ + tailField (T l) σ θ)
    (fun σ θ => conformalHead (order l) (v.1 l) (v.2 l) σ θ + tailField (T' l) σ θ)
    (R l)

/-- The variable-order, multiple-end cut flux remains exactly `omega` after adding arbitrary
summable tails strictly above the retained order at every end. -/
theorem totalPerturbedHeadCutFlux_eq_omega
    (J : Type*) [Fintype J] (order : J → ℕ)
    (u v : Data J order) (T T' : J → AdmissibleTail) (R : J → ℝ)
    (hhigh : ∀ l j, (order l : ℤ) < (T l).k j)
    (hhigh' : ∀ l j, (order l : ℤ) < (T' l).k j)
    (hR : ∀ l, (T l).σ₀ < R l) (hR' : ∀ l, (T' l).σ₀ < R l) :
    totalPerturbedHeadCutFlux J order u v T T' R = omega J order u v := by
  calc
    totalPerturbedHeadCutFlux J order u v T T' R =
        totalHeadCutFlux J order u v R := by
      unfold totalPerturbedHeadCutFlux totalHeadCutFlux
      apply Finset.sum_congr rfl
      intro l _
      exact catenoidCutFlux_conformalHead_representative_independence
        (order l) (u.1 l) (u.2 l) (v.1 l) (v.2 l) (T l) (T' l)
          (hhigh l) (hhigh' l) (hR l) (hR' l)
    _ = omega J order u v := totalHeadCutFlux_eq_omega J order u v R

/-- Specialization of representative independence to the literal physical coefficient map `q`. -/
theorem totalPerturbedHeadCutFlux_asymptoticDataMap_eq_omega
    {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype J] (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {r : J → ℝ}
    (G : Geometry p r) (u v : HarmonicSpace order G)
    (T T' : J → AdmissibleTail) (R : J → ℝ)
    (hhigh : ∀ l j, (order l : ℤ) < (T l).k j)
    (hhigh' : ∀ l j, (order l : ℤ) < (T' l).k j)
    (hR : ∀ l, (T l).σ₀ < R l) (hR' : ∀ l, (T' l).σ₀ < R l) :
    totalPerturbedHeadCutFlux J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) T T' R =
      omega J order (asymptoticDataMap order G u) (asymptoticDataMap order G v) :=
  totalPerturbedHeadCutFlux_eq_omega J order _ _ T T' R hhigh hhigh' hR hR'

end SteklovLean.ConformalVariableOrderCutFluxTail

section AxiomCheck

open SteklovLean.ConformalVariableOrderCutFluxTail

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.integral_integerAngularMode_mul_fourierPolynomial_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_integerAngularMode_mul_fourierPolynomial_of_high

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.catenoidCutFlux_conformalHead_decayMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catenoidCutFlux_conformalHead_decayMode

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.catenoidCutFlux_conformalHead_tailField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catenoidCutFlux_conformalHead_tailField

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.catenoidCutFlux_conformalHead_representative_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catenoidCutFlux_conformalHead_representative_independence

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.catenoidCutFlux_conformalHead_with_tails_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catenoidCutFlux_conformalHead_with_tails_eq

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.totalPerturbedHeadCutFlux_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalPerturbedHeadCutFlux_eq_omega

/-- info: 'SteklovLean.ConformalVariableOrderCutFluxTail.totalPerturbedHeadCutFlux_asymptoticDataMap_eq_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalPerturbedHeadCutFlux_asymptoticDataMap_eq_omega

end AxiomCheck
