module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.CoordinateWeightedIntegrability
public import SteklovLean.HuberOssermanGraphCarrier
public import SteklovLean.ImmersionCoordinates

@[expose] public section

/-!
# Value growth of ambient coordinates on a regular graph end

This file extracts the actual coordinate-value estimate needed by the weighted-integrability
layer.  A supplied graph height on the Euclidean plane is restricted to the literal exterior
graph-cylinder carrier.  Its source-shaped regular-end residual is the already defined
`RegularEndGraph.cartesianRegularResidual`; an `O(|X|⁻²)` bound on that residual implies a
uniform `C exp(t)` bound for every actual ambient coordinate on the positive logarithmic tail.

The two planar coordinates are controlled by the exact pole radius.  The height coordinate uses
the literal logarithmic, constant, dipole, and residual terms; the final exponential estimate is
not assumed.  No gradient, Hessian, harmonicity, measure transport, or weighted Sobolev membership
is claimed.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateGrowth

open CoordinateWeightedIntegrability
open HuberOssermanGraphCarrier
open ImmersionCoordinates
open RegularEndGraph

/-- The nested `WithLp` Euclidean graph ambient space already used by `RegularEndGraph`. -/
abbrev GraphAmbient := WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)

/-- The explicit coordinate-preserving reading of the graph ambient space in the paper's
`Ambient3`. -/
def graphAmbientToAmbient3 (z : GraphAmbient) : Ambient3 :=
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ z
  let x := WithLp.ofLp q.1
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x.1, x.2, q.2]

/-- The explicit coordinate-preserving ambient reading is continuous. -/
theorem continuous_graphAmbientToAmbient3 : Continuous graphAmbientToAmbient3 := by
  unfold graphAmbientToAmbient3
  fun_prop

@[simp]
theorem ambientCoordinate_graphAmbientToAmbient3_zero (z : GraphAmbient) :
    ambientCoordinate 0 (graphAmbientToAmbient3 z) =
      (WithLp.ofLp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (WithLp 2 (ℝ × ℝ)) ℝ z).1).1 := by
  simp [graphAmbientToAmbient3]

@[simp]
theorem ambientCoordinate_graphAmbientToAmbient3_one (z : GraphAmbient) :
    ambientCoordinate 1 (graphAmbientToAmbient3 z) =
      (WithLp.ofLp (WithLp.prodContinuousLinearEquiv 2 ℝ
        (WithLp 2 (ℝ × ℝ)) ℝ z).1).2 := by
  simp [graphAmbientToAmbient3]

@[simp]
theorem ambientCoordinate_graphAmbientToAmbient3_two (z : GraphAmbient) :
    ambientCoordinate 2 (graphAmbientToAmbient3 z) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) ℝ z).2 := by
  simp [graphAmbientToAmbient3]

/-- Read the existing literal exterior graph-cylinder carrier in the actual ambient coordinate
type.  The graph height is the restriction of the supplied Cartesian height. -/
def exteriorGraphCylinderAmbient3 {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) : exteriorCylinderDomain R → Ambient3 :=
  fun p ↦ graphAmbientToAmbient3
    (exteriorGraphCylinderMap hR (fun x ↦ f x.1) p).1

/-- A continuous Cartesian height gives a continuous actual-Ambient3 reading of the literal
exterior graph cylinder. -/
theorem continuous_exteriorGraphCylinderAmbient3 {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) :
    Continuous (exteriorGraphCylinderAmbient3 hR f) := by
  exact continuous_graphAmbientToAmbient3.comp
    (continuous_subtype_val.comp
      (continuous_exteriorGraphCylinderMap hR (hf.comp continuous_subtype_val)))

/-- The first actual ambient coordinate of the literal graph cylinder is the first planar
coordinate of its exact exterior-base carrier. -/
theorem exteriorGraphCylinderAmbient3_coordinate_zero {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : exteriorCylinderDomain R) :
    ambientCoordinate 0 (exteriorGraphCylinderAmbient3 hR f p) =
      (WithLp.ofLp (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))).1 := by
  rfl

/-- The second actual ambient coordinate is the second planar coordinate. -/
theorem exteriorGraphCylinderAmbient3_coordinate_one {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : exteriorCylinderDomain R) :
    ambientCoordinate 1 (exteriorGraphCylinderAmbient3 hR f p) =
      (WithLp.ofLp (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))).2 := by
  rfl

/-- The third actual ambient coordinate is exactly the supplied graph height at that base point. -/
theorem exteriorGraphCylinderAmbient3_coordinate_two {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (p : exteriorCylinderDomain R) :
    ambientCoordinate 2 (exteriorGraphCylinderAmbient3 hR f p) =
      f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ)) := by
  rfl

/-- A typed positive part of the existing exterior graph-cylinder domain. -/
abbrev positiveExteriorCylinderDomain (R : ℝ) :=
  {p : exteriorCylinderDomain R // 0 < (p.1.1 : ℝ)}

/-- One explicit nonnegative constant controls all three coordinate values. -/
def coordinateValueGrowthConstant (a b A : ℝ) (C : ℝ × ℝ) : ℝ :=
  1 + |a| + |b| + |C.1| + |C.2| + A

theorem coordinateValueGrowthConstant_nonneg {a b A : ℝ} {C : ℝ × ℝ}
    (hA : 0 ≤ A) : 0 ≤ coordinateValueGrowthConstant a b A C := by
  unfold coordinateValueGrowthConstant
  positivity

/-- Each planar coordinate is bounded by the exact pole radius `exp(t)`. -/
theorem abs_exteriorGraphCylinderAmbient3_baseCoordinate_le_exp
    {R : ℝ} (hR : 0 < R) (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (p : exteriorCylinderDomain R) (i : Fin 2) :
    |ambientCoordinate i.castSucc (exteriorGraphCylinderAmbient3 hR f p)| ≤
      Real.exp (p.1 : ℝ) := by
  fin_cases i
  · change |ambientCoordinate 0 (exteriorGraphCylinderAmbient3 hR f p)| ≤ _
    rw [exteriorGraphCylinderAmbient3_coordinate_zero]
    calc
      |(WithLp.ofLp (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))).1| ≤
          ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ := by
        simpa [Real.norm_eq_abs] using
          WithLp.norm_fst_le ℝ (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))
      _ = Real.exp (p.1 : ℝ) := norm_exteriorBaseCylinderMap hR p
  · change |ambientCoordinate 1 (exteriorGraphCylinderAmbient3 hR f p)| ≤ _
    rw [exteriorGraphCylinderAmbient3_coordinate_one]
    calc
      |(WithLp.ofLp (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))).2| ≤
          ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ := by
        simpa [Real.norm_eq_abs] using
          WithLp.norm_snd_le ℝ (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))
      _ = Real.exp (p.1 : ℝ) := norm_exteriorBaseCylinderMap hR p

/-- The literal dipole numerator is bounded by its coefficient `ℓ¹` size times the base radius. -/
theorem abs_cartesianDipoleNumerator_le_norm_mul
    (C : ℝ × ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    |C.1 * (WithLp.ofLp x).1 + C.2 * (WithLp.ofLp x).2| ≤
      (|C.1| + |C.2|) * ‖x‖ := by
  have hx1 : |(WithLp.ofLp x).1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ x
  have hx2 : |(WithLp.ofLp x).2| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using WithLp.norm_snd_le ℝ x
  calc
    |C.1 * (WithLp.ofLp x).1 + C.2 * (WithLp.ofLp x).2| ≤
        |C.1 * (WithLp.ofLp x).1| + |C.2 * (WithLp.ofLp x).2| := abs_add_le _ _
    _ = |C.1| * |(WithLp.ofLp x).1| + |C.2| * |(WithLp.ofLp x).2| := by
      rw [abs_mul, abs_mul]
    _ ≤ |C.1| * ‖x‖ + |C.2| * ‖x‖ := by gcongr
    _ = (|C.1| + |C.2|) * ‖x‖ := by ring

/-- The source-shaped Cartesian regular residual gives the actual height-coordinate growth on
the positive logarithmic tail.  The displayed conclusion is derived, not assumed. -/
theorem abs_exteriorGraphCylinderAmbient3_height_le_exp_of_cartesianRegularResidual
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (hres : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤ A / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (p : positiveExteriorCylinderDomain R) :
    |ambientCoordinate 2 (exteriorGraphCylinderAmbient3 hR f p.1)| ≤
      (|a| + |b| + |C.1| + |C.2| + A) * Real.exp (p.1.1 : ℝ) := by
  let x : exteriorBase R := exteriorBaseCylinderMap hR p.1
  let t : ℝ := p.1.1
  have ht : 0 < t := p.2
  have hnorm : ‖(x : WithLp 2 (ℝ × ℝ))‖ = Real.exp t := by
    exact norm_exteriorBaseCylinderMap hR p.1
  have hnorm_pos : 0 < ‖(x : WithLp 2 (ℝ × ℝ))‖ := by rw [hnorm]; positivity
  have ht_exp : t ≤ Real.exp t :=
    le_trans (by linarith : t ≤ t + 1) (Real.add_one_le_exp t)
  have hone_exp : 1 ≤ Real.exp t := Real.one_le_exp ht.le
  have hneg_exp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  have hneg_two_exp : Real.exp (-2 * t) ≤ Real.exp t :=
    Real.exp_le_exp.mpr (by linarith)
  have hdecomp :
      f x.1 = a * Real.log ‖(x : WithLp 2 (ℝ × ℝ))‖ + b +
          (C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
            ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2 +
          cartesianRegularResidual f a b C x.1 := by
    simp only [cartesianRegularResidual]
    ring
  have hdipole :
      |(C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
          ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2| ≤
        (|C.1| + |C.2|) * Real.exp (-t) := by
    have hdenabs : |‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2| =
        ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div, hdenabs]
    calc
      |C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2| /
          ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2 ≤
          ((|C.1| + |C.2|) * ‖(x : WithLp 2 (ℝ × ℝ))‖) /
            ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2 := by
              exact div_le_div_of_nonneg_right
                (abs_cartesianDipoleNumerator_le_norm_mul C x.1) (sq_nonneg _)
      _ = (|C.1| + |C.2|) * Real.exp (-t) := by
        rw [hnorm, Real.exp_neg]
        field_simp [Real.exp_ne_zero]
  have hresidual : |cartesianRegularResidual f a b C x.1| ≤
      A * Real.exp (-2 * t) := by
    calc
      |cartesianRegularResidual f a b C x.1| ≤
          A / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2 := hres x
      _ = A * Real.exp (-2 * t) := by
        rw [hnorm, show -2 * t = -(t + t) by ring, Real.exp_neg, Real.exp_add]
        field_simp [Real.exp_ne_zero]
  rw [exteriorGraphCylinderAmbient3_coordinate_two]
  rw [hdecomp, hnorm, Real.log_exp]
  change
    |a * t + b +
        (C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
          (Real.exp t) ^ 2 + cartesianRegularResidual f a b C x.1| ≤
      (|a| + |b| + |C.1| + |C.2| + A) * Real.exp t
  let dip : ℝ :=
    (C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) / (Real.exp t) ^ 2
  let res : ℝ := cartesianRegularResidual f a b C x.1
  have htri1 : |a * t + b + dip + res| ≤ |a * t + b + dip| + |res| :=
    abs_add_le _ _
  have htri2 : |a * t + b + dip| ≤ |a * t + b| + |dip| := abs_add_le _ _
  have htri3 : |a * t + b| ≤ |a * t| + |b| := abs_add_le _ _
  calc
    |a * t + b +
        (C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
          (Real.exp t) ^ 2 + cartesianRegularResidual f a b C x.1| ≤
        |a * t| + |b| +
          |(C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
            (Real.exp t) ^ 2| + |cartesianRegularResidual f a b C x.1| := by
      change |a * t + b + dip + res| ≤ |a * t| + |b| + |dip| + |res|
      linarith
    _ ≤ |a| * t + |b| + (|C.1| + |C.2|) * Real.exp (-t) +
          A * Real.exp (-2 * t) := by
      rw [abs_mul, abs_of_pos ht]
      have hdipole' :
          |(C.1 * (WithLp.ofLp x.1).1 + C.2 * (WithLp.ofLp x.1).2) /
            (Real.exp t) ^ 2| ≤ (|C.1| + |C.2|) * Real.exp (-t) := by
        simpa [hnorm] using hdipole
      linarith
    _ ≤ |a| * Real.exp t + |b| * Real.exp t +
          (|C.1| + |C.2|) * Real.exp t + A * Real.exp t := by
      have ha : |a| * t ≤ |a| * Real.exp t :=
        mul_le_mul_of_nonneg_left ht_exp (abs_nonneg a)
      have hb : |b| ≤ |b| * Real.exp t := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hone_exp (abs_nonneg b)
      have hC : (|C.1| + |C.2|) * Real.exp (-t) ≤
          (|C.1| + |C.2|) * Real.exp t :=
        mul_le_mul_of_nonneg_left hneg_exp (add_nonneg (abs_nonneg _) (abs_nonneg _))
      have hAexp : A * Real.exp (-2 * t) ≤ A * Real.exp t :=
        mul_le_mul_of_nonneg_left hneg_two_exp hA
      linarith
    _ = (|a| + |b| + |C.1| + |C.2| + A) * Real.exp t := by ring

/-- Uniform actual ambient-coordinate growth on the typed positive exterior tail.  This has the
same pointwise shape as `EndPointwiseBounds.value_le` after a future carrier transport. -/
theorem abs_exteriorGraphCylinderAmbient3_coordinate_le_exp_of_cartesianRegularResidual
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (hres : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤ A / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (p : positiveExteriorCylinderDomain R) (i : Fin 3) :
    |ambientCoordinate i (exteriorGraphCylinderAmbient3 hR f p.1)| ≤
      coordinateValueGrowthConstant a b A C * Real.exp (p.1.1 : ℝ) := by
  fin_cases i
  · have hbase := abs_exteriorGraphCylinderAmbient3_baseCoordinate_le_exp hR f p.1 0
    calc
      |ambientCoordinate 0 (exteriorGraphCylinderAmbient3 hR f p.1)| ≤
          Real.exp (p.1.1 : ℝ) := hbase
      _ ≤ coordinateValueGrowthConstant a b A C * Real.exp (p.1.1 : ℝ) := by
        have hK : 1 ≤ coordinateValueGrowthConstant a b A C := by
          unfold coordinateValueGrowthConstant
          linarith [abs_nonneg a, abs_nonneg b, abs_nonneg C.1, abs_nonneg C.2]
        nlinarith [Real.exp_pos (p.1.1 : ℝ)]
  · have hbase := abs_exteriorGraphCylinderAmbient3_baseCoordinate_le_exp hR f p.1 1
    calc
      |ambientCoordinate 1 (exteriorGraphCylinderAmbient3 hR f p.1)| ≤
          Real.exp (p.1.1 : ℝ) := hbase
      _ ≤ coordinateValueGrowthConstant a b A C * Real.exp (p.1.1 : ℝ) := by
        have hK : 1 ≤ coordinateValueGrowthConstant a b A C := by
          unfold coordinateValueGrowthConstant
          linarith [abs_nonneg a, abs_nonneg b, abs_nonneg C.1, abs_nonneg C.2]
        nlinarith [Real.exp_pos (p.1.1 : ℝ)]
  · have hheight :=
      abs_exteriorGraphCylinderAmbient3_height_le_exp_of_cartesianRegularResidual
        hR hA f hres p
    calc
      |ambientCoordinate 2 (exteriorGraphCylinderAmbient3 hR f p.1)| ≤
          (|a| + |b| + |C.1| + |C.2| + A) * Real.exp (p.1.1 : ℝ) := hheight
      _ ≤ coordinateValueGrowthConstant a b A C * Real.exp (p.1.1 : ℝ) := by
        unfold coordinateValueGrowthConstant
        nlinarith [Real.exp_pos (p.1.1 : ℝ)]

/-- The actual complex-valued coordinate field on the positive exterior cylinder.  This is the
carrier shape expected by `CoordinateWeightedIntegrability.EndPointwiseBounds.value`. -/
def exteriorCoordinateValue {R : ℝ} (hR : 0 < R)
    (f : WithLp 2 (ℝ × ℝ) → ℝ) (i : Fin 3) :
    positiveExteriorCylinderDomain R → ℂ :=
  fun p ↦ ambientCoordinate i (exteriorGraphCylinderAmbient3 hR f p.1)

/-- The actual coordinate value is continuous on the typed positive tail whenever the supplied
height is continuous. -/
theorem continuous_exteriorCoordinateValue {R : ℝ} (hR : 0 < R)
    {f : WithLp 2 (ℝ × ℝ) → ℝ} (hf : Continuous f) (i : Fin 3) :
    Continuous (exteriorCoordinateValue hR f i) := by
  exact Complex.continuous_ofReal.comp
    ((ambientCoordinate i).continuous.comp
      ((continuous_exteriorGraphCylinderAmbient3 hR hf).comp continuous_subtype_val))

/-- Complex-norm form of the uniform coordinate-value estimate.  After the still-open geometric
carrier transport, this supplies exactly the `value_le` slot of `EndPointwiseBounds`; it supplies
neither the gradient nor the Hessian slot. -/
theorem norm_exteriorCoordinateValue_le_exp_of_cartesianRegularResidual
    {R a b A : ℝ} {C : ℝ × ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (f : WithLp 2 (ℝ × ℝ) → ℝ)
    (hres : ∀ x : exteriorBase R,
      |cartesianRegularResidual f a b C x.1| ≤ A / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2)
    (p : positiveExteriorCylinderDomain R) (i : Fin 3) :
    ‖exteriorCoordinateValue hR f i p‖ ≤
      coordinateValueGrowthConstant a b A C * Real.exp (p.1.1 : ℝ) := by
  simpa [exteriorCoordinateValue, Real.norm_eq_abs] using
    abs_exteriorGraphCylinderAmbient3_coordinate_le_exp_of_cartesianRegularResidual
      hR hA f hres p i

end SteklovLean.RegularEndCoordinateGrowth

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.exteriorGraphCylinderAmbient3_coordinate_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.exteriorGraphCylinderAmbient3_coordinate_two

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_baseCoordinate_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_baseCoordinate_le_exp

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.abs_cartesianDipoleNumerator_le_norm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.abs_cartesianDipoleNumerator_le_norm_mul

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_height_le_exp_of_cartesianRegularResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_height_le_exp_of_cartesianRegularResidual

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_coordinate_le_exp_of_cartesianRegularResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.abs_exteriorGraphCylinderAmbient3_coordinate_le_exp_of_cartesianRegularResidual

/-- info: 'SteklovLean.RegularEndCoordinateGrowth.norm_exteriorCoordinateValue_le_exp_of_cartesianRegularResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGrowth.norm_exteriorCoordinateValue_le_exp_of_cartesianRegularResidual

end AxiomCheck
