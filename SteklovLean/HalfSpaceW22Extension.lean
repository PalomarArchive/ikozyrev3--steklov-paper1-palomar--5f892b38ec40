module

public import SteklovLean.AllDirections
public import SteklovLean.EuclideanHalfSpaceComplex
public import SteklovLean.HalfSpaceBoundaryChartGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Explicit second-order reflection at a flat boundary

Plain even reflection is not a `W²,²` extension unless the normal derivative has zero trace.  This
module instead uses the classical three-scale lower branch
`6 f(-t) - 32 f(-t/2) + 27 f(-t/3)`.  Its coefficients match the value and the first two normal
jets at the seam.  The determinant and restricted pushforward of every rescaling are proved, giving
explicit `L²` bounds for the value, both first slots, and all four ordered second slots.  The finite
extended jet is then passed to `AllDirections.exists_bump_all_second`, so one scalar bump controls
all seven slots.

The present repository's weak derivative predicate has only interior compact tests; it contains no
boundary trace/Green identity and no closure theorem for a half-space weak `W²,²` carrier.  Thus the
module proves the bounded extension and common mollification of the entire displayed `L²` jet, but
does not falsely identify those extended slots as weak derivatives of the extended value from the
interior weak identities alone.  That trace/closure seam is recorded as the remaining analytic
bridge to the true compact collar.
-/

open MeasureTheory Set Function
open scoped Convolution ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22Extension

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.AllDirections
open SteklovLean.HalfSpaceBoundaryChartGeometry

abbrev CoordinatePlane := Fin 2 → ℝ

/-- The harmless norm-forgetting coordinate equivalence from Mathlib's actual half-space ambient
model to the product-coordinate plane used for determinant computations. -/
noncomputable def modelCoordinateEquiv : HalfSpaceAmbient 2 ≃L[ℝ] CoordinatePlane :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)

@[simp] theorem modelCoordinateEquiv_apply (x : HalfSpaceAmbient 2) (i : Fin 2) :
    modelCoordinateEquiv x i = x i := rfl

def upperHalfPlane : Set CoordinatePlane := {x | 0 ≤ x 0}

def openUpperHalfPlane : Set CoordinatePlane := {x | 0 < x 0}

def openLowerHalfPlane : Set CoordinatePlane := {x | x 0 < 0}

theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane := by
  exact measurableSet_le measurable_const (continuous_apply 0).measurable

noncomputable def normalRescale (r : ℝ) : CoordinatePlane →ₗ[ℝ] CoordinatePlane :=
  Matrix.toLin' !![-r⁻¹, 0; 0, 1]

@[simp] theorem normalRescale_apply_zero (r : ℝ) (x : CoordinatePlane) :
    normalRescale r x 0 = -r⁻¹ * x 0 := by
  simp [normalRescale, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

@[simp] theorem normalRescale_apply_one (r : ℝ) (x : CoordinatePlane) :
    normalRescale r x 1 = x 1 := by
  simp [normalRescale, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem det_normalRescale (r : ℝ) :
    LinearMap.det (normalRescale r) = -r⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  simp [normalRescale, Matrix.det_fin_two]

theorem measurableSet_openUpperHalfPlane : MeasurableSet openUpperHalfPlane := by
  exact measurableSet_lt (measurable_const) (continuous_apply 0).measurable

theorem measurableSet_openLowerHalfPlane : MeasurableSet openLowerHalfPlane := by
  exact measurableSet_lt (continuous_apply 0).measurable measurable_const

theorem preimage_openUpperHalfPlane_normalRescale {r : ℝ} (hr : 0 < r) :
    normalRescale r ⁻¹' openUpperHalfPlane = openLowerHalfPlane := by
  ext x
  simp only [Set.mem_preimage, openUpperHalfPlane, openLowerHalfPlane, Set.mem_ofPred_eq,
    normalRescale_apply_zero]
  rw [neg_mul, neg_pos]
  constructor <;> intro h <;> nlinarith [inv_pos.mpr hr]

theorem map_normalRescale_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (normalRescale r) volume = ENNReal.ofReal r • volume := by
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume]
  · rw [det_normalRescale, inv_neg, inv_inv, abs_neg, abs_of_pos hr]
  · rw [det_normalRescale]
    exact neg_ne_zero.mpr (inv_ne_zero hr.ne')

theorem map_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r) :
    Measure.map (normalRescale r) (volume.restrict openLowerHalfPlane) =
      ENNReal.ofReal r • volume.restrict openUpperHalfPlane := by
  have hrestrict := Measure.restrict_map
    (μ := (volume : Measure CoordinatePlane))
    (LinearMap.continuous_of_finiteDimensional (normalRescale r)).measurable
    measurableSet_openUpperHalfPlane
  rw [map_normalRescale_volume hr, preimage_openUpperHalfPlane_normalRescale hr] at hrestrict
  simpa using hrestrict.symm

theorem eLpNorm_comp_normalRescale_restrict_openLower_le {r : ℝ} (hr : 0 < r)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) ≤
      ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal •
        eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  let qUpper : CoordinatePlane → ℝ := upperHalfPlane.indicator q
  have hqUpper : MemLp qUpper 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hqMap : AEStronglyMeasurable qUpper (Measure.map (normalRescale r) volume) := by
    rw [map_normalRescale_volume hr]
    exact hqUpper.aestronglyMeasurable.smul_measure (ENNReal.ofReal r)
  have hmapNorm : eLpNorm (qUpper ∘ normalRescale r) 2 volume =
      ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm qUpper 2 volume := by
    rw [← eLpNorm_map_measure hqMap
      (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable,
      map_normalRescale_volume hr,
      eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
        _ _ hqUpper.aestronglyMeasurable]
  have heq : (q ∘ normalRescale r) =ᵐ[volume.restrict openLowerHalfPlane]
      (qUpper ∘ normalRescale r) := by
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    have hupper : normalRescale r x ∈ upperHalfPlane := by
      simp only [upperHalfPlane, Set.mem_ofPred_eq, normalRescale_apply_zero]
      have hinv : 0 < r⁻¹ := inv_pos.mpr hr
      have hxneg : x 0 < 0 := hx
      nlinarith [mul_neg_of_pos_of_neg hinv hxneg]
    simp [qUpper, hupper]
  calc
    eLpNorm (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) =
        eLpNorm (qUpper ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) :=
      eLpNorm_congr_ae heq
    _ ≤ eLpNorm (qUpper ∘ normalRescale r) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ENNReal.ofReal r ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm qUpper 2 volume := hmapNorm
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet]

theorem memLp_comp_normalRescale_restrict_openLower {r : ℝ} (hr : 0 < r)
    {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (q ∘ normalRescale r) 2 (volume.restrict openLowerHalfPlane) := by
  let qUpper : CoordinatePlane → ℝ := upperHalfPlane.indicator q
  have hqUpper : MemLp qUpper 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hqMap : MemLp qUpper 2 (Measure.map (normalRescale r) volume) := by
    rw [map_normalRescale_volume hr]
    exact hqUpper.smul_measure (by finiteness)
  have hcomp : MemLp (qUpper ∘ normalRescale r) 2 volume :=
    hqMap.comp_of_map
      (LinearMap.continuous_of_finiteDimensional (normalRescale r)).aemeasurable
  have hcompLower : MemLp (qUpper ∘ normalRescale r) 2
      (volume.restrict openLowerHalfPlane) :=
    hcomp.mono_measure Measure.restrict_le_self
  apply hcompLower.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
  have hupper : normalRescale r x ∈ upperHalfPlane := by
    simp only [upperHalfPlane, Set.mem_ofPred_eq, normalRescale_apply_zero]
    have hinv : 0 < r⁻¹ := inv_pos.mpr hr
    have hxneg : x 0 < 0 := hx
    nlinarith [mul_neg_of_pos_of_neg hinv hxneg]
  simp [qUpper, hupper]

def reflectedLowerJet (order : ℕ) (q : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  6 * (-1 : ℝ) ^ order * q (normalRescale 1 x) -
    32 * (-(2 : ℝ)⁻¹) ^ order * q (normalRescale 2 x) +
      27 * (-(3 : ℝ)⁻¹) ^ order * q (normalRescale 3 x)

theorem memLp_reflectedLowerJet (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (reflectedLowerJet order q) 2 (volume.restrict openLowerHalfPlane) := by
  have h1 := (memLp_comp_normalRescale_restrict_openLower one_pos hq).const_mul
    (6 * (-1 : ℝ) ^ order)
  have h2 := (memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 2) hq).const_mul
    (32 * (-(2 : ℝ)⁻¹) ^ order)
  have h3 := (memLp_comp_normalRescale_restrict_openLower (by norm_num : (0 : ℝ) < 3) hq).const_mul
    (27 * (-(3 : ℝ)⁻¹) ^ order)
  exact (h1.sub h2).add h3

/-- The exact triangle/Jacobian constant for the reflected lower-half-plane jet. -/
def reflectedLowerJetL2Constant (order : ℕ) : ℝ≥0∞ :=
  ‖6 * (-1 : ℝ) ^ order‖ₑ *
      (ENNReal.ofReal 1 ^ (1 / (2 : ℝ≥0∞)).toReal) +
    ‖32 * (-(2 : ℝ)⁻¹) ^ order‖ₑ *
      (ENNReal.ofReal 2 ^ (1 / (2 : ℝ≥0∞)).toReal) +
    ‖27 * (-(3 : ℝ)⁻¹) ^ order‖ₑ *
      (ENNReal.ofReal 3 ^ (1 / (2 : ℝ≥0∞)).toReal)

/-- Explicit lower-half-plane `L²` bound for the order-`order` reflected jet.  The three square
root factors are the genuine Jacobians of the normal rescalings `1`, `2`, and `3`. -/
theorem eLpNorm_reflectedLowerJet_le (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (reflectedLowerJet order q) 2 (volume.restrict openLowerHalfPlane) ≤
      reflectedLowerJetL2Constant order *
        eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  let q1 := q ∘ normalRescale 1
  let q2 := q ∘ normalRescale 2
  let q3 := q ∘ normalRescale 3
  let c1 : ℝ := 6 * (-1 : ℝ) ^ order
  let c2 : ℝ := 32 * (-(2 : ℝ)⁻¹) ^ order
  let c3 : ℝ := 27 * (-(3 : ℝ)⁻¹) ^ order
  have hq1 : MemLp q1 2 (volume.restrict openLowerHalfPlane) :=
    memLp_comp_normalRescale_restrict_openLower one_pos hq
  have hq2 : MemLp q2 2 (volume.restrict openLowerHalfPlane) :=
    memLp_comp_normalRescale_restrict_openLower (by norm_num) hq
  have hq3 : MemLp q3 2 (volume.restrict openLowerHalfPlane) :=
    memLp_comp_normalRescale_restrict_openLower (by norm_num) hq
  have htri : eLpNorm (c1 • q1 - c2 • q2 + c3 • q3) 2
      (volume.restrict openLowerHalfPlane) ≤
      (eLpNorm (c1 • q1) 2 (volume.restrict openLowerHalfPlane) +
        eLpNorm (c2 • q2) 2 (volume.restrict openLowerHalfPlane)) +
          eLpNorm (c3 • q3) 2 (volume.restrict openLowerHalfPlane) := by
    exact (eLpNorm_add_le
        (by norm_num : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞))).trans
        (by
          gcongr
          exact eLpNorm_sub_le
              (by norm_num : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)))
  change eLpNorm (c1 • q1 - c2 • q2 + c3 • q3) 2
      (volume.restrict openLowerHalfPlane) ≤ _
  calc
    _ ≤ (eLpNorm (c1 • q1) 2 (volume.restrict openLowerHalfPlane) +
        eLpNorm (c2 • q2) 2 (volume.restrict openLowerHalfPlane)) +
          eLpNorm (c3 • q3) 2 (volume.restrict openLowerHalfPlane) := htri
    _ = (‖c1‖ₑ * eLpNorm q1 2 (volume.restrict openLowerHalfPlane) +
        ‖c2‖ₑ * eLpNorm q2 2 (volume.restrict openLowerHalfPlane)) +
          ‖c3‖ₑ * eLpNorm q3 2 (volume.restrict openLowerHalfPlane) := by
      rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_const_smul]
    _ ≤ (‖c1‖ₑ * (ENNReal.ofReal 1 ^ (1 / (2 : ℝ≥0∞)).toReal) +
        ‖c2‖ₑ * (ENNReal.ofReal 2 ^ (1 / (2 : ℝ≥0∞)).toReal) +
          ‖c3‖ₑ * (ENNReal.ofReal 3 ^ (1 / (2 : ℝ≥0∞)).toReal)) *
            eLpNorm q 2 (volume.restrict upperHalfPlane) := by
      have h1 := eLpNorm_comp_normalRescale_restrict_openLower_le one_pos hq
      have h2 := eLpNorm_comp_normalRescale_restrict_openLower_le (by norm_num : (0 : ℝ) < 2) hq
      have h3 := eLpNorm_comp_normalRescale_restrict_openLower_le (by norm_num : (0 : ℝ) < 3) hq
      have h1' : eLpNorm q1 2 (volume.restrict openLowerHalfPlane) ≤
          (ENNReal.ofReal 1 ^ (1 / (2 : ℝ≥0∞)).toReal) •
            eLpNorm q 2 (volume.restrict upperHalfPlane) := by
        simpa only [q1, smul_eq_mul] using h1
      have h2' : eLpNorm q2 2 (volume.restrict openLowerHalfPlane) ≤
          (ENNReal.ofReal 2 ^ (1 / (2 : ℝ≥0∞)).toReal) •
            eLpNorm q 2 (volume.restrict upperHalfPlane) := by
        simpa only [q2, smul_eq_mul] using h2
      have h3' : eLpNorm q3 2 (volume.restrict openLowerHalfPlane) ≤
          (ENNReal.ofReal 3 ^ (1 / (2 : ℝ≥0∞)).toReal) •
            eLpNorm q 2 (volume.restrict upperHalfPlane) := by
        simpa only [q3, smul_eq_mul] using h3
      calc
        _ ≤ (‖c1‖ₑ * ((ENNReal.ofReal 1 ^ (1 / (2 : ℝ≥0∞)).toReal) •
              eLpNorm q 2 (volume.restrict upperHalfPlane)) +
            ‖c2‖ₑ * ((ENNReal.ofReal 2 ^ (1 / (2 : ℝ≥0∞)).toReal) •
              eLpNorm q 2 (volume.restrict upperHalfPlane))) +
            ‖c3‖ₑ * ((ENNReal.ofReal 3 ^ (1 / (2 : ℝ≥0∞)).toReal) •
              eLpNorm q 2 (volume.restrict upperHalfPlane)) := by
          gcongr
        _ = _ := by simp only [smul_eq_mul]; ring
    _ = _ := by rfl

def reflectedJetExtension (order : ℕ) (q : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  if 0 ≤ x 0 then q x else reflectedLowerJet order q x

/-- The explicit `L²` operator constant for the order-`order` jet extension. -/
def reflectedJetL2Constant (order : ℕ) : ℝ≥0∞ :=
  1 + reflectedLowerJetL2Constant order

theorem memLp_reflectedJetExtension (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (reflectedJetExtension order q) 2 volume := by
  classical
  change MemLp (upperHalfPlane.piecewise q (reflectedLowerJet order q)) 2 volume
  apply MemLp.piecewise measurableSet_upperHalfPlane.nullMeasurableSet hq
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [hcompl]
  exact memLp_reflectedLowerJet order hq

/-- The full-plane extension has an explicit `L²` operator bound, uniform in the input jet. -/
theorem eLpNorm_reflectedJetExtension_le (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (reflectedJetExtension order q) 2 volume ≤
      reflectedJetL2Constant order * eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  classical
  have hLower := memLp_reflectedLowerJet order hq
  have hUpperIndicator : MemLp (upperHalfPlane.indicator q) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hLowerIndicator : MemLp (openLowerHalfPlane.indicator (reflectedLowerJet order q)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_openLowerHalfPlane.nullMeasurableSet).2 hLower
  have hext : reflectedJetExtension order q =
      upperHalfPlane.indicator q + openLowerHalfPlane.indicator (reflectedLowerJet order q) := by
    funext x
    by_cases hx : 0 ≤ x 0
    · have hxU : x ∈ upperHalfPlane := hx
      have hxL : x ∉ openLowerHalfPlane := by
        simpa [openLowerHalfPlane] using hx
      simp [reflectedJetExtension, hx, hxU, hxL]
    · have hxU : x ∉ upperHalfPlane := hx
      have hxL : x ∈ openLowerHalfPlane := lt_of_not_ge hx
      simp [reflectedJetExtension, hx, hxU, hxL]
  rw [hext]
  calc
    eLpNorm (upperHalfPlane.indicator q +
        openLowerHalfPlane.indicator (reflectedLowerJet order q)) 2 volume ≤
      eLpNorm (upperHalfPlane.indicator q) 2 volume +
        eLpNorm (openLowerHalfPlane.indicator (reflectedLowerJet order q)) 2 volume :=
      eLpNorm_add_le
        (by norm_num)
    _ = eLpNorm q 2 (volume.restrict upperHalfPlane) +
        eLpNorm (reflectedLowerJet order q) 2 (volume.restrict openLowerHalfPlane) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_openLowerHalfPlane.nullMeasurableSet]
    _ ≤ eLpNorm q 2 (volume.restrict upperHalfPlane) +
        (reflectedLowerJetL2Constant order *
          eLpNorm q 2 (volume.restrict upperHalfPlane)) := by
      gcongr
      exact eLpNorm_reflectedLowerJet_le order hq
    _ = reflectedJetL2Constant order * eLpNorm q 2
        (volume.restrict upperHalfPlane) := by
      simp only [reflectedJetL2Constant]
      ring

@[simp] theorem reflectedJetExtension_of_mem_upper (order : ℕ) (q : CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    reflectedJetExtension order q x = q x := by
  simp only [upperHalfPlane, Set.mem_ofPred_eq] at hx
  simp [reflectedJetExtension, hx]

/-- Number of normal differentiations in one coordinate slot. -/
def normalMultiplicity₁ (i : Fin 2) : ℕ := if i = 0 then 1 else 0

/-- Number of normal differentiations in an ordered second-coordinate slot. -/
def normalMultiplicity₂ (i j : Fin 2) : ℕ := normalMultiplicity₁ i + normalMultiplicity₁ j

def extendValueJet (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  reflectedJetExtension 0 f

def extendFirstJet (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  reflectedJetExtension (normalMultiplicity₁ i) (g i)

def extendSecondJet (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i j : Fin 2) : CoordinatePlane → ℝ :=
  reflectedJetExtension (normalMultiplicity₂ i j) (h i j)

theorem extendValueJet_eq_on_upper (f : CoordinatePlane → ℝ) {x : CoordinatePlane}
    (hx : x ∈ upperHalfPlane) : extendValueJet f x = f x :=
  reflectedJetExtension_of_mem_upper 0 f hx

theorem extendFirstJet_eq_on_upper (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) : extendFirstJet g i x = g i x :=
  reflectedJetExtension_of_mem_upper _ _ hx

theorem extendSecondJet_eq_on_upper (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) : extendSecondJet h i j x = h i j x :=
  reflectedJetExtension_of_mem_upper _ _ hx

/-- The coefficients match the value, normal first derivative, and normal-normal second derivative
at the seam.  This is why the three-scale formula is appropriate for `W²,²`, unlike plain even
reflection. -/
theorem reflectionCoefficient_sum (m : Fin 3) :
    6 * (-1 : ℝ) ^ (m : ℕ) - 32 * (-(2 : ℝ)⁻¹) ^ (m : ℕ) +
      27 * (-(3 : ℝ)⁻¹) ^ (m : ℕ) = 1 := by
  fin_cases m <;> norm_num

/-- One scalar mollifier simultaneously approximates the entire reflected value/D1/ordered-D2
jet.  All full-plane `MemLp` hypotheses are derived from upper-half-plane data by the actual
Jacobian estimates above. -/
theorem exists_common_bump_reflected_finite_w22_graph
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (hh : ∀ i j, MemLp (h i j) 2 (volume.restrict upperHalfPlane))
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ContDiffBump (0 : CoordinatePlane), β.rOut < δ ∧
      eLpNorm ((β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (extendValueJet f)) -
        extendValueJet f) 2 volume < ENNReal.ofReal ε ∧
      (∀ i, eLpNorm
        ((β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (extendFirstJet g i)) -
          extendFirstJet g i) 2 volume < ENNReal.ofReal ε) ∧
      ∀ i j, eLpNorm
        ((β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (extendSecondJet h i j)) -
          extendSecondJet h i j) 2 volume < ENNReal.ofReal ε := by
  apply exists_bump_all_second
  · exact memLp_reflectedJetExtension 0 hf
  · intro i
    exact memLp_reflectedJetExtension (normalMultiplicity₁ i) (hg i)
  · intro i j
    exact memLp_reflectedJetExtension (normalMultiplicity₂ i j) (hh i j)
  · exact hδ
  · exact hε

end SteklovLean.HalfSpaceW22Extension

section AxiomCheck
/-- info: 'SteklovLean.HalfSpaceW22Extension.det_normalRescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.det_normalRescale
/-- info: 'SteklovLean.HalfSpaceW22Extension.map_normalRescale_restrict_openLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.map_normalRescale_restrict_openLower
/-- info: 'SteklovLean.HalfSpaceW22Extension.eLpNorm_comp_normalRescale_restrict_openLower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.eLpNorm_comp_normalRescale_restrict_openLower_le
/-- info: 'SteklovLean.HalfSpaceW22Extension.memLp_reflectedJetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.memLp_reflectedJetExtension
/-- info: 'SteklovLean.HalfSpaceW22Extension.eLpNorm_reflectedLowerJet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.eLpNorm_reflectedLowerJet_le
/-- info: 'SteklovLean.HalfSpaceW22Extension.eLpNorm_reflectedJetExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.eLpNorm_reflectedJetExtension_le
/-- info: 'SteklovLean.HalfSpaceW22Extension.reflectionCoefficient_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.reflectionCoefficient_sum
/-- info: 'SteklovLean.HalfSpaceW22Extension.exists_common_bump_reflected_finite_w22_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceW22Extension.exists_common_bump_reflected_finite_w22_graph
end AxiomCheck
