module

public import SteklovLean.PlanarTransportIntegration

@[expose] public section

/-! # The exact cubic potential contribution to the Carleman cross term

The vector field is the actual coefficient-gradient flux of the weight.
The identity retains its divergence and the derivative of its quadratic energy.
It is an identity, not a positivity estimate or unique continuation theorem.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarCarlemanPotential

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct
open PlanarConjugationAdjoints (integrable_mul_test)
open PlanarExponentialConjugation (transportPart)
open PlanarTransportIntegration

/-- The local quadratic weight energy is C1 under the actual C1/C2 assumptions. -/
theorem contDiffOn_energy {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (energy A f g) U :=
  ContDiffOn.sum fun i _ ↦
    ((hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const).mul
      (contDiffOn_flux hU hA hg i)

theorem direction_flux (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (φ v : Plane → ℝ) (x : Plane) :
    direction (flux A φ) v x = energy A v φ x := by
  simp only [direction, energy, mul_comm]

/-- Multiplication by an arbitrary local C1 function in the transport pairing.
The scalar test v needs only C1 regularity and compact support inside U. -/
theorem integral_multiplier_transport {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ q v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 2 φ U)
    (hq : ContDiffOn ℝ 1 q U) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    (∫ x, q x * v x * transportPart A φ v τ x) =
      τ * ∫ x, energy A q φ x * v x ^ 2 := by
  let V := flux A φ
  have hV (i : Fin 2) : ContDiffOn ℝ 1 (V i) U := contDiffOn_flux hU hA hφ i
  have ht : ContDiff ℝ 1 (v * v) := hv.mul hv
  have htc : HasCompactSupport (v * v) := hvc.mul_right
  have htU : tsupport (v * v) ⊆ U := tsupport_mul_subset_left.trans hvU
  have hiD := integrable_mul_direction_test hU (fun i ↦ (hV i).continuousOn)
    hq.continuousOn ht htc htU
  have hiQ := integrable_mul_test hU
    (hq.continuousOn.mul (continuousOn_divField hU hV)) ht.continuous htc htU
  have hiE := integrable_mul_test hU
    (continuousOn_direction hU (fun i ↦ (hV i).continuousOn) hq) ht.continuous htc htU
  change Integrable (fun x ↦ q x * divField V x * (v * v) x) at hiQ
  have hparts := integral_mul_direction_test hU hV hq ht htc htU
  simp only [add_mul] at hparts
  rw [integral_add hiE hiQ] at hparts
  have heq (x : Plane) : q x * v x * transportPart A φ v τ x =
      -τ * (q x * direction V (v * v) x + q x * divField V x * (v * v) x) := by
    rw [direction_mul V (hv.differentiable (by norm_num)).differentiableAt
      (hv.differentiable (by norm_num)).differentiableAt]
    by_cases hx : x ∈ U
    · rw [transportPart, energy_symm A φ v x (hs x hx)]
      simp only [V, direction_flux, divField, divergence, Pi.mul_apply]
      ring
    · have hz : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hvU h))
      simp [hz]
  simp_rw [heq]
  rw [integral_const_mul, integral_add hiD hiQ, hparts]
  have hread : (∫ x, direction V q x * (v * v) x) = ∫ x, energy A q φ x * v x ^ 2 := by
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [V, direction_flux, Pi.mul_apply, pow_two]
  rw [hread]
  ring

/-- The potential/transport part of 2<Sv,Kv> is exactly cubic in tau.
Its sign still requires a quantitative choice of weight. -/
theorem potential_cross_term {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) (τ : ℝ) :
    2 * (∫ x, (τ ^ 2 * energy A φ φ x * v x) * transportPart A φ v τ x) =
      2 * τ ^ 3 * ∫ x, energy A (energy A φ φ) φ x * v x ^ 2 := by
  have h := integral_multiplier_transport hU hA hs hφ (contDiffOn_energy hU hA hφ hφ)
    hv hvc hvU τ
  have heq (x : Plane) : (τ ^ 2 * energy A φ φ x * v x) * transportPart A φ v τ x =
      τ ^ 2 * (energy A φ φ x * v x * transportPart A φ v τ x) := by ring
  simp_rw [heq]
  rw [integral_const_mul, h]
  ring

end SteklovLean.PlanarCarlemanPotential

/-- info: 'SteklovLean.PlanarCarlemanPotential.integral_multiplier_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanPotential.integral_multiplier_transport

/-- info: 'SteklovLean.PlanarCarlemanPotential.potential_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanPotential.potential_cross_term
