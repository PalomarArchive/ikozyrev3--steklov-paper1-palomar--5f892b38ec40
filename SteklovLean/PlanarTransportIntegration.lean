module

public import SteklovLean.PlanarConjugationAdjoints
public import SteklovLean.EuclideanC1Integration

@[expose] public section

/-! # Weighted integration by parts for a local planar vector field

These identities keep the divergence of the vector field and the derivative
of the multiplier. Compact tests require only C1 regularity.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarTransportIntegration

open PlanarFluxReflection (Plane)
open PlanarConjugationAdjoints (integrable_mul_test)
open EuclideanClosable (hasCompactSupport_fderiv_apply tsupport_fderiv_apply_subset)
local notation "b" => Module.Basis.finTwoProd ℝ

/-- Differentiation along the actual coordinate vector field. -/
def direction (V : Fin 2 → Plane → ℝ) (t : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, V i x * fderiv ℝ t x (b i)

/-- Coordinate divergence of the vector field. -/
def divField (V : Fin 2 → Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, fderiv ℝ (V i) x (b i)

theorem continuousOn_direction {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {q : Plane → ℝ}
    (hV : ∀ i, ContinuousOn (V i) U) (hq : ContDiffOn ℝ 1 q U) :
    ContinuousOn (direction V q) U :=
  continuousOn_finsetSum _ fun i _ ↦ (hV i).mul
    ((hq.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)

theorem continuousOn_divField {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) :
    ContinuousOn (divField V) U :=
  continuousOn_finsetSum _ fun i _ ↦
    ((hV i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const

theorem integrable_direction_test {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {t : Plane → ℝ}
    (hV : ∀ i, ContinuousOn (V i) U) (ht : ContDiff ℝ 1 t)
    (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    Integrable (direction V t) := by
  have hi (i : Fin 2) := integrable_mul_test hU (hV i)
    (EuclideanC1Integration.continuous_fderiv_apply ht (b i))
    (hasCompactSupport_fderiv_apply htc (b i))
    ((tsupport_fderiv_apply_subset (b i)).trans htU)
  apply ((hi 0).add (hi 1)).congr
  filter_upwards [] with x
  simp only [Pi.add_apply, direction, Fin.sum_univ_two]

theorem integral_divField_mul_test {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {t : Plane → ℝ}
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (ht : ContDiff ℝ 1 t)
    (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    (∫ x, divField V x * t x) = -∫ x, direction V t x := by
  have hparts (i : Fin 2) := EuclideanC1Integration.integral_fderiv_mul_test
    (μ := (volume : Measure Plane)) (b i) hU (hV i) ht htc htU
  have hleft (i : Fin 2) := integrable_mul_test hU
    (((hV i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := b i))) ht.continuous htc htU
  have hright (i : Fin 2) := integrable_mul_test hU (hV i).continuousOn
    (EuclideanC1Integration.continuous_fderiv_apply ht (b i))
    (hasCompactSupport_fderiv_apply htc (b i))
    ((tsupport_fderiv_apply_subset (b i)).trans htU)
  simp only [divField, direction, Fin.sum_univ_two, add_mul]
  rw [integral_add (hleft 0) (hleft 1), hparts 0, hparts 1,
    integral_add (hright 0) (hright 1)]
  ring

theorem direction_mul_field (V : Fin 2 → Plane → ℝ) (q t : Plane → ℝ) (x : Plane) :
    direction (fun i y ↦ q y * V i y) t x = q x * direction V t x := by
  simp only [direction, Fin.sum_univ_two]
  ring

theorem divField_mul {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {q : Plane → ℝ}
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hq : ContDiffOn ℝ 1 q U)
    {x : Plane} (hx : x ∈ U) :
    divField (fun i y ↦ q y * V i y) x = direction V q x + q x * divField V x := by
  have hq' := (hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hV' (i : Fin 2) := ((hV i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  simp only [divField, direction, fderiv_fun_mul hq' (hV' _), add_apply,
    smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem integrable_mul_direction_test {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {q t : Plane → ℝ}
    (hV : ∀ i, ContinuousOn (V i) U) (hq : ContinuousOn q U)
    (ht : ContDiff ℝ 1 t) (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    Integrable (fun x ↦ q x * direction V t x) := by
  have hi := integrable_direction_test hU (fun i ↦ hq.mul (hV i)) ht htc htU
  exact hi.congr (.of_forall fun x ↦ direction_mul_field V q t x)

/-- Local vector-field integration by parts with the full multiplier derivative. -/
theorem integral_mul_direction_test {U : Set Plane} (hU : IsOpen U)
    {V : Fin 2 → Plane → ℝ} {q t : Plane → ℝ}
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hq : ContDiffOn ℝ 1 q U)
    (ht : ContDiff ℝ 1 t) (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    (∫ x, q x * direction V t x) =
      -∫ x, (direction V q x + q x * divField V x) * t x := by
  have h := integral_divField_mul_test hU (fun i ↦ hq.mul (hV i)) ht htc htU
  have hleft : (∫ x, divField (fun i y ↦ q y * V i y) x * t x) =
      ∫ x, (direction V q x + q x * divField V x) * t x := by
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    · rw [divField_mul hU hV hq hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (htU ht))]
      simp
  rw [hleft] at h
  simp_rw [direction_mul_field] at h
  linarith

theorem direction_mul (V : Fin 2 → Plane → ℝ) {f g : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    direction V (f * g) x = f x * direction V g x + g x * direction V f x := by
  simp only [direction, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

end SteklovLean.PlanarTransportIntegration

/-- info: 'SteklovLean.PlanarTransportIntegration.integral_mul_direction_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarTransportIntegration.integral_mul_direction_test
