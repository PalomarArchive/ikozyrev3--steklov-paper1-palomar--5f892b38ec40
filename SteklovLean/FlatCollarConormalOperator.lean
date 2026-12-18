module

public import SteklovLean.FlatCollarConormal

@[expose] public section

/-!
# A bounded outward-conormal operator on a flat product collar

The source contract records only the Fourier coefficients supplied by a linear product-collar
chart, their literal modewise H2 energy, reality, and comparison of that energy with the source
norm.  The target operator and its bound are derived.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.FlatCollarConormal

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable {κ X : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The literal longitudinal H2 energy of one Fourier mode on the product collar. -/
def collarH2ModeEnergy (a : ℝ) (c : ℝ → ℂ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) * (∫ t in (0 : ℝ)..a, ‖deriv c t‖ ^ 2) +
    ∫ t in (0 : ℝ)..a, ‖deriv (deriv c) t‖ ^ 2

/-- Source-shaped data for a real H2 function on a finite family of flat product collars.

No boundary value, conormal element, conormal map, or conormal estimate is a field.  The last
field is only the chart/Jacobian comparison between the displayed Fourier H2 energy and the
chosen source norm. -/
structure FlatProductCollarH2Data (X κ : Type*)
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] where
  width : ℝ
  width_pos : 0 < width
  coeff : X →ₗ[ℝ] κ → ℤ → ℝ → ℂ
  coeff_contDiff : ∀ u k n, ContDiff ℝ 2 (coeff u k n)
  outward_reality : ∀ u k n,
    flatOutwardConormal (coeff u k) (-n) = conj (flatOutwardConormal (coeff u k) n)
  energy_summable : ∀ u k, Summable fun n : ℤ =>
    collarH2ModeEnergy width (coeff u k n) n
  energyConstant : ℝ
  energyConstant_nonneg : 0 ≤ energyConstant
  energy_le : ∀ u,
    (∑' p : κ × ℤ, collarH2ModeEnergy width (coeff u p.1 p.2) p.2) ≤
      energyConstant ^ 2 * ‖u‖ ^ 2

namespace FlatProductCollarH2Data

variable (P : FlatProductCollarH2Data X κ)

/-- The actual oriented coefficient extraction.  Since the collar interior is t > 0, the
outward direction at t = 0 is minus the longitudinal derivative. -/
def outwardCoeffLinear : X →ₗ[ℝ] κ × ℤ → ℂ where
  toFun u p := flatOutwardConormal (P.coeff u p.1) p.2
  map_add' u v := by
    funext p
    simp only [flatOutwardConormal, Pi.add_apply]
    have hc : P.coeff (u + v) p.1 p.2 =
        P.coeff u p.1 p.2 + P.coeff v p.1 p.2 := by
      simpa only [Pi.add_apply] using congrFun (congrFun (P.coeff.map_add u v) p.1) p.2
    rw [hc]
    rw [deriv_add
      (((P.coeff_contDiff u p.1 p.2).differentiable (by norm_num)) 0)
      (((P.coeff_contDiff v p.1 p.2).differentiable (by norm_num)) 0)]
    simp only [neg_add_rev]
    abel
  map_smul' r u := by
    funext p
    simp only [flatOutwardConormal, Pi.smul_apply]
    have hc : P.coeff (r • u) p.1 p.2 = r • P.coeff u p.1 p.2 := by
      simpa only [Pi.smul_apply] using congrFun (congrFun (P.coeff.map_smul r u) p.1) p.2
    rw [hc]
    rw [deriv_const_smul r
      (((P.coeff_contDiff u p.1 p.2).differentiable (by norm_num)) 0)]
    simp [smul_eq_mul]

@[simp] theorem outwardCoeffLinear_apply (u : X) (p : κ × ℤ) :
    P.outwardCoeffLinear u p = flatOutwardConormal (P.coeff u p.1) p.2 := rfl

private theorem outward_weight_nonneg (u : X) (p : κ × ℤ) :
    0 ≤ (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖P.outwardCoeffLinear u p‖ ^ 2 :=
  mul_nonneg (Real.rpow_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) _)
    (sq_nonneg _)

/-- Existing modewise collar estimates assemble over the finite boundary-component type. -/
theorem outward_summable (u : X) :
    Summable fun p : κ × ℤ =>
      (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖P.outwardCoeffLinear u p‖ ^ 2 := by
  rw [summable_prod_of_nonneg (P.outward_weight_nonneg u)]
  refine ⟨?_, Summable.of_finite⟩
  intro k
  simpa [outwardCoeffLinear_apply, collarH2ModeEnergy] using
    summable_outward_conormal_trace_collar_fourier_complex P.width_pos
      (P.coeff u k) (P.coeff_contDiff u k) (P.energy_summable u k)

/-- Conjugate symmetry of the extracted coefficients, stated in the exact target shape. -/
theorem outwardCoeffLinear_reality (u : X) (p : κ × ℤ) :
    P.outwardCoeffLinear u (p.1, -p.2) = conj (P.outwardCoeffLinear u p) := by
  simpa only [outwardCoeffLinear_apply] using P.outward_reality u p.1 p.2

/-- The actual real B12 value before linear/continuous packaging. -/
noncomputable def outwardConormalValue (u : X) : B12 κ :=
  actualB12OfSummable (P.outwardCoeffLinear u) (P.outward_summable u)
    (P.outwardCoeffLinear_reality u)

@[simp] theorem outwardConormalValue_apply (u : X) (p : κ × ℤ) :
    (P.outwardConormalValue u).1 p = P.outwardCoeffLinear u p := by
  exact actualB12OfSummable_apply _ _ _ p

/-- The oriented coefficients form an actual element of the repository's real B12 carrier. -/
noncomputable def outwardConormalLinear : X →ₗ[ℝ] B12 κ where
  toFun := P.outwardConormalValue
  map_add' u v := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (P.outwardConormalValue u).1
      (P.outwardConormalValue v).1] with p hp
    change (P.outwardConormalValue (u + v)).1 p =
      ((P.outwardConormalValue u).1 + (P.outwardConormalValue v).1) p
    rw [hp, outwardConormalValue_apply, Pi.add_apply,
      outwardConormalValue_apply, outwardConormalValue_apply]
    exact congrFun (P.outwardCoeffLinear.map_add u v) p
  map_smul' r u := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r (P.outwardConormalValue u).1] with p hp
    change (P.outwardConormalValue (r • u)).1 p =
      (r • (P.outwardConormalValue u).1) p
    rw [hp, outwardConormalValue_apply, Pi.smul_apply, outwardConormalValue_apply]
    exact congrFun (P.outwardCoeffLinear.map_smul r u) p

@[simp] theorem outwardConormalLinear_apply_coeff (u : X) (p : κ × ℤ) :
    (P.outwardConormalLinear u).1 p =
      flatOutwardConormal (P.coeff u p.1) p.2 := by
  change (P.outwardConormalValue u).1 p = _
  rw [outwardConormalValue_apply, outwardCoeffLinear_apply]

private theorem energy_nonneg (u : X) (p : κ × ℤ) :
    0 ≤ collarH2ModeEnergy P.width (P.coeff u p.1 p.2) p.2 := by
  unfold collarH2ModeEnergy
  have hfirst : 0 ≤ ∫ t in (0 : ℝ)..P.width,
      ‖deriv (P.coeff u p.1 p.2) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg P.width_pos.le (fun _ _ => sq_nonneg _)
  have hsecond : 0 ≤ ∫ t in (0 : ℝ)..P.width,
      ‖deriv (deriv (P.coeff u p.1 p.2)) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg P.width_pos.le (fun _ _ => sq_nonneg _)
  exact add_nonneg (mul_nonneg (by nlinarith [sq_nonneg ((p.2 : ℝ))]) hfirst) hsecond

private theorem energy_total_summable (u : X) :
    Summable fun p : κ × ℤ => collarH2ModeEnergy P.width (P.coeff u p.1 p.2) p.2 := by
  rw [summable_prod_of_nonneg (P.energy_nonneg u)]
  exact ⟨P.energy_summable u, Summable.of_finite⟩

/-- The actual target norm-square is bounded by the literal product-collar H2 energy. -/
theorem norm_sq_outwardConormalLinear_le (u : X) :
    ‖P.outwardConormalLinear u‖ ^ 2 ≤
      (1 + P.width⁻¹) *
        (∑' p : κ × ℤ, collarH2ModeEnergy P.width (P.coeff u p.1 p.2) p.2) := by
  change ‖actualB12OfSummable (P.outwardCoeffLinear u) (P.outward_summable u)
    (P.outwardCoeffLinear_reality u)‖ ^ 2 ≤ _
  rw [norm_sq_actualB12OfSummable]
  have hout := P.outward_summable u
  have henergy := P.energy_total_summable u
  rw [hout.tsum_prod, henergy.tsum_prod, ← tsum_mul_left]
  have houterL : Summable fun k : κ =>
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ‖P.outwardCoeffLinear u (k, n)‖ ^ 2 := Summable.of_finite
  have houterR : Summable fun k : κ => (1 + P.width⁻¹) *
      (∑' n : ℤ, collarH2ModeEnergy P.width (P.coeff u k n) n) := Summable.of_finite
  exact houterL.tsum_le_tsum (fun k => by
    simpa [outwardCoeffLinear_apply, collarH2ModeEnergy] using
      outward_conormal_trace_collar_fourier_complex P.width_pos
        (P.coeff u k) (P.coeff_contDiff u k) (P.energy_summable u k)) houterR

/-- Explicit operator constant obtained from the one-dimensional trace estimate and the chart
energy comparison. -/
def operatorConstant : ℝ :=
  Real.sqrt ((1 + P.width⁻¹) * P.energyConstant ^ 2)

theorem operatorConstant_nonneg : 0 ≤ P.operatorConstant := Real.sqrt_nonneg _

private theorem factor_nonneg : 0 ≤ 1 + P.width⁻¹ := by
  have : 0 < P.width⁻¹ := inv_pos.mpr P.width_pos
  linarith

theorem norm_outwardConormalLinear_le (u : X) :
    ‖P.outwardConormalLinear u‖ ≤ P.operatorConstant * ‖u‖ := by
  have hsquare : ‖P.outwardConormalLinear u‖ ^ 2 ≤
      ((1 + P.width⁻¹) * P.energyConstant ^ 2) * ‖u‖ ^ 2 := by
    calc
      ‖P.outwardConormalLinear u‖ ^ 2 ≤
          (1 + P.width⁻¹) *
            (∑' p : κ × ℤ, collarH2ModeEnergy P.width
              (P.coeff u p.1 p.2) p.2) :=
        P.norm_sq_outwardConormalLinear_le u
      _ ≤ (1 + P.width⁻¹) * (P.energyConstant ^ 2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (P.energy_le u) P.factor_nonneg
      _ = ((1 + P.width⁻¹) * P.energyConstant ^ 2) * ‖u‖ ^ 2 := by ring
  have hrad : 0 ≤ (1 + P.width⁻¹) * P.energyConstant ^ 2 :=
    mul_nonneg P.factor_nonneg (sq_nonneg _)
  have hconst_sq : P.operatorConstant ^ 2 =
      (1 + P.width⁻¹) * P.energyConstant ^ 2 := by
    exact (Real.sq_sqrt hrad)
  rw [← hconst_sq] at hsquare
  have hleft := norm_nonneg (P.outwardConormalLinear u)
  have hright : 0 ≤ P.operatorConstant * ‖u‖ :=
    mul_nonneg P.operatorConstant_nonneg (norm_nonneg _)
  nlinarith [sq_nonneg (‖P.outwardConormalLinear u‖ +
    P.operatorConstant * ‖u‖)]

/-- The genuine bounded outward-conormal map on the flat product-collar source. -/
noncomputable def outwardConormal : X →L[ℝ] B12 κ :=
  P.outwardConormalLinear.mkContinuous P.operatorConstant P.norm_outwardConormalLinear_le

@[simp] theorem outwardConormal_apply_coeff (u : X) (p : κ × ℤ) :
    (P.outwardConormal u).1 p =
      -deriv (P.coeff u p.1 p.2) 0 := by
  simpa [outwardConormal, flatOutwardConormal] using
    P.outwardConormalLinear_apply_coeff u p

theorem norm_outwardConormal_le (u : X) :
    ‖P.outwardConormal u‖ ≤ P.operatorConstant * ‖u‖ :=
  P.norm_outwardConormalLinear_le u

end FlatProductCollarH2Data

end SteklovLean.FlatCollarConormal

section AxiomCheck

/-- info: 'SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.outwardConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.outwardConormal

/-- info: 'SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.outwardConormal_apply_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.outwardConormal_apply_coeff

/-- info: 'SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.norm_outwardConormal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCollarConormal.FlatProductCollarH2Data.norm_outwardConormal_le

end AxiomCheck
