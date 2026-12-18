module

public import SteklovLean.WholePlaneWeakW22Elliptic

@[expose] public section

/-!
# Linear transport of a whole-plane weak W²,² jet

Affine Haar transport sends derivatives in an old coordinate axis to the
image of that axis.  This file takes the required inverse-matrix linear
combinations, producing the actual derivatives in the target coordinate
axes.  Both ordered derivative directions are transformed; no symmetry of
the supplied second slots is assumed.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SteklovLean.WholePlaneWeakW22LinearTransport

open WeakDeriv AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open WholePlaneWeakW22Elliptic

/-- Coefficient of the old axis `k` in the inverse image of target axis `i`. -/
def inverseCoeff (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (i k : Fin 2) : ℝ :=
  L.symm (coordinateAxis i) k

def transportedValue (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) : Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  transportL2 volume volume L 0 (valueL2 u)

def transportedFirstRaw (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (k : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  transportL2 volume volume L 0 (firstL2 u k)

def transportedSecondRaw (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (k l : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  transportL2 volume volume L 0 (secondL2 u k l)

/-- The first derivative in a target coordinate axis. -/
def transportedFirst (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (i : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  inverseCoeff L i 0 • transportedFirstRaw L u 0 +
    inverseCoeff L i 1 • transportedFirstRaw L u 1

/-- The ordered second derivative in two target coordinate axes. -/
def transportedSecond (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (i j : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  inverseCoeff L j 0 •
      (inverseCoeff L i 0 • transportedSecondRaw L u 0 0 +
       inverseCoeff L i 1 • transportedSecondRaw L u 1 0) +
    inverseCoeff L j 1 •
      (inverseCoeff L i 0 • transportedSecondRaw L u 0 1 +
       inverseCoeff L i 1 • transportedSecondRaw L u 1 1)

private theorem linearPair_coe (a b : ℝ)
    (f g : Lp ℝ 2 (volume : Measure CoordinatePlane)) :
    (fun x ↦ a * f x + b * g x) =ᵐ[volume]
      ((a • f + b • g : Lp ℝ 2 volume) : CoordinatePlane → ℝ) := by
  have ha := Lp.coeFn_smul a f
  have hb := Lp.coeFn_smul b g
  have hab := Lp.coeFn_add (a • f) (b • g)
  filter_upwards [ha, hb, hab] with x hax hbx habx
  calc
    a * f x + b * g x = (a • (f : CoordinatePlane → ℝ)) x +
        (b • (g : CoordinatePlane → ℝ)) x := by simp [smul_eq_mul]
    _ = (a • f : Lp ℝ 2 volume) x + (b • g : Lp ℝ 2 volume) x := by
      rw [hax, hbx]
    _ = (a • f + b • g : Lp ℝ 2 volume) x := habx.symm

/-- Pointwise inverse-coordinate recombination of an ordered Hessian array.
This is the scalar formula represented by `transportedSecond`. -/
def transformedSecondValue (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  inverseCoeff L j 0 *
      (inverseCoeff L i 0 * h 0 0 + inverseCoeff L i 1 * h 1 0) +
    inverseCoeff L j 1 *
      (inverseCoeff L i 0 * h 0 1 + inverseCoeff L i 1 * h 1 1)

private theorem coordinatePlane_eq_axis_sum (x : CoordinatePlane) :
    x = x 0 • coordinateAxis 0 + x 1 • coordinateAxis 1 := by
  ext k
  fin_cases k <;> simp [coordinateAxis]

private theorem inverseCoeff_symm_contract
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (k a : Fin 2) :
    inverseCoeff L.symm k 0 * inverseCoeff L 0 a +
      inverseCoeff L.symm k 1 * inverseCoeff L 1 a =
        if k = a then 1 else 0 := by
  have hv := coordinatePlane_eq_axis_sum (L (coordinateAxis k))
  calc
    _ = (L.symm
        (L (coordinateAxis k) 0 • coordinateAxis 0 +
          L (coordinateAxis k) 1 • coordinateAxis 1)) a := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        inverseCoeff, ContinuousLinearEquiv.symm_symm]
    _ = coordinateAxis k a := by rw [← hv, L.symm_apply_apply]
    _ = if k = a then 1 else 0 := by
      fin_cases k <;> fin_cases a <;> simp [coordinateAxis]

/-- Applying the inverse-coordinate Hessian recombination for `L` and then
for `L.symm` recovers every ordered component. -/
theorem transformedSecondValue_symm_transformedSecondValue
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (h : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    transformedSecondValue L.symm
      (fun i j ↦ transformedSecondValue L h i j) k l = h k l := by
  have hk0 := inverseCoeff_symm_contract L k 0
  have hk1 := inverseCoeff_symm_contract L k 1
  have hl0 := inverseCoeff_symm_contract L l 0
  have hl1 := inverseCoeff_symm_contract L l 1
  calc
    _ =
        (inverseCoeff L.symm k 0 * inverseCoeff L 0 0 +
          inverseCoeff L.symm k 1 * inverseCoeff L 1 0) *
        (inverseCoeff L.symm l 0 * inverseCoeff L 0 0 +
          inverseCoeff L.symm l 1 * inverseCoeff L 1 0) * h 0 0 +
        (inverseCoeff L.symm k 0 * inverseCoeff L 0 1 +
          inverseCoeff L.symm k 1 * inverseCoeff L 1 1) *
        (inverseCoeff L.symm l 0 * inverseCoeff L 0 0 +
          inverseCoeff L.symm l 1 * inverseCoeff L 1 0) * h 1 0 +
        (inverseCoeff L.symm k 0 * inverseCoeff L 0 0 +
          inverseCoeff L.symm k 1 * inverseCoeff L 1 0) *
        (inverseCoeff L.symm l 0 * inverseCoeff L 0 1 +
          inverseCoeff L.symm l 1 * inverseCoeff L 1 1) * h 0 1 +
        (inverseCoeff L.symm k 0 * inverseCoeff L 0 1 +
          inverseCoeff L.symm k 1 * inverseCoeff L 1 1) *
        (inverseCoeff L.symm l 0 * inverseCoeff L 0 1 +
          inverseCoeff L.symm l 1 * inverseCoeff L 1 1) * h 1 1 := by
          simp only [transformedSecondValue]
          ring
    _ = h k l := by
      rw [hk0, hk1, hl0, hl1]
      fin_cases k <;> fin_cases l <;> simp

/-- The transported L² Hessian slot is represented almost everywhere by
the literal inverse-coordinate recombination of the original four slots. -/
theorem transportedSecond_coe_ae
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    (i j : Fin 2) :
    ((transportedSecond L u i j : Lp ℝ 2 volume) : CoordinatePlane → ℝ) =ᵐ[volume]
      (fun y ↦ transformedSecondValue L
        (fun k l ↦ u.second k l ((affine L 0).symm y)) i j) := by
  let h0 := inverseCoeff L i 0 • transportedSecondRaw L u 0 0 +
    inverseCoeff L i 1 • transportedSecondRaw L u 1 0
  let h1 := inverseCoeff L i 0 • transportedSecondRaw L u 0 1 +
    inverseCoeff L i 1 • transportedSecondRaw L u 1 1
  have hi0 := (linearPair_coe (inverseCoeff L i 0) (inverseCoeff L i 1)
    (transportedSecondRaw L u 0 0) (transportedSecondRaw L u 1 0)).symm
  have hi1 := (linearPair_coe (inverseCoeff L i 0) (inverseCoeff L i 1)
    (transportedSecondRaw L u 0 1) (transportedSecondRaw L u 1 1)).symm
  have ho := (linearPair_coe (inverseCoeff L j 0) (inverseCoeff L j 1) h0 h1).symm
  have hr := ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦
    transportL2_coe_ae volume volume L 0 (secondL2 u k l)
      (u.second_memLp k l).coeFn_toLp
  filter_upwards [hi0, hi1, ho, hr] with y hy0 hy1 hyo hry
  change (inverseCoeff L j 0 • h0 + inverseCoeff L j 1 • h1 :
    Lp ℝ 2 volume) y = _
  rw [hyo, hy0, hy1]
  simp only [transportedSecondRaw]
  rw [hry 0 0, hry 1 0, hry 0 1, hry 1 1]
  rfl

/-- With the identity coordinate equivalence, the transported Hessian slot
is the original L² slot. -/
theorem transportedSecond_refl_eq (u : WholePlaneWeakW22) (i j : Fin 2) :
    transportedSecond (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u i j =
      secondL2 u i j := by
  apply Lp.ext (μ := (volume : Measure CoordinatePlane))
  filter_upwards [transportedSecond_coe_ae
      (ContinuousLinearEquiv.refl ℝ CoordinatePlane) u i j,
    (u.second_memLp i j).coeFn_toLp] with x hx hs
  rw [hx]
  change _ = ((u.second_memLp i j).toLp (u.second i j)) x
  rw [hs]
  fin_cases i <;> fin_cases j <;>
    simp [transformedSecondValue, inverseCoeff, coordinateAxis,
      AffineHaarWeakTransport.affine_symm_apply]

/-- The transported Hessian is the finite double sum of its four raw
transported slots with inverse-matrix coefficients. -/
theorem transportedSecond_eq_sum
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    (i j : Fin 2) :
    transportedSecond L u i j =
      ∑ a : Fin 2, ∑ b : Fin 2,
        (inverseCoeff L i a * inverseCoeff L j b) •
          transportedSecondRaw L u a b := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two] <;> unfold transportedSecond <;> module

/-- Explicit finite-dimensional norm factor for one ordered Hessian slot
under a linear coordinate transport. -/
def secondTransportNormFactor (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (i j : Fin 2) : ℝ :=
  ((haarFactor (volume : Measure CoordinatePlane) volume L)⁻¹).toReal ^ (1 / (2 : ℝ)) *
    ∑ a : Fin 2, ∑ b : Fin 2, |inverseCoeff L i a * inverseCoeff L j b|

/-- Every transported Hessian slot is bounded by the explicit transport
factor times the sum of the four original Hessian norms. -/
theorem norm_transportedSecond_le_sum_secondL2
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    (i j : Fin 2) :
    ‖transportedSecond L u i j‖ ≤ secondTransportNormFactor L i j *
      ∑ a : Fin 2, ∑ b : Fin 2, ‖secondL2 u a b‖ := by
  let H := ((haarFactor (volume : Measure CoordinatePlane) volume L)⁻¹).toReal ^
    (1 / (2 : ℝ))
  let S := ∑ a : Fin 2, ∑ b : Fin 2, ‖secondL2 u a b‖
  rw [transportedSecond_eq_sum]
  calc
    ‖∑ a : Fin 2, ∑ b : Fin 2,
        (inverseCoeff L i a * inverseCoeff L j b) •
          transportedSecondRaw L u a b‖ ≤
        ∑ a : Fin 2, ∑ b : Fin 2,
          ‖(inverseCoeff L i a * inverseCoeff L j b) •
            transportedSecondRaw L u a b‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ = ∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b| *
            ‖transportedSecondRaw L u a b‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b| *
            (H * ‖secondL2 u a b‖) := by
      gcongr with a b
      exact norm_transportL2_apply_le volume volume L 0 (secondL2 u a b)
    _ = H * ∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b| * ‖secondL2 u a b‖ := by
      simp only [Fin.sum_univ_two]
      ring
    _ ≤ H * (∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b|) * S := by
      have hslot (a b : Fin 2) : ‖secondL2 u a b‖ ≤ S := by
        dsimp [S]
        calc
          _ ≤ ∑ b' : Fin 2, ‖secondL2 u a b'‖ :=
            Finset.single_le_sum (fun c _ ↦ norm_nonneg _) (Finset.mem_univ b)
          _ ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, ‖secondL2 u a' b'‖ :=
            Finset.single_le_sum (fun c _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
              (Finset.mem_univ a)
      have hs : (∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b| * ‖secondL2 u a b‖) ≤
          (∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b|) * S := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_left (hslot a b) (abs_nonneg _)
      calc
        _ ≤ H * ((∑ a : Fin 2, ∑ b : Fin 2,
          |inverseCoeff L i a * inverseCoeff L j b|) * S) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
    _ = secondTransportNormFactor L i j * S := by rfl
    _ = _ := by rfl

private theorem inverse_axis_expansion
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (i : Fin 2) :
    inverseCoeff L i 0 • coordinateAxis 0 +
        inverseCoeff L i 1 • coordinateAxis 1 = L.symm (coordinateAxis i) := by
  ext k
  fin_cases k <;> simp [inverseCoeff, coordinateAxis]

/-- The inverse coefficients recombine transported old axes into the target
coordinate axis. -/
theorem recombine_axes (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (i : Fin 2) :
    inverseCoeff L i 0 • L (coordinateAxis 0) +
        inverseCoeff L i 1 • L (coordinateAxis 1) = coordinateAxis i := by
  rw [← map_smul, ← map_smul, ← map_add, inverse_axis_expansion,
    L.apply_symm_apply]

private theorem raw_weak_second (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (u : WholePlaneWeakW22) (k l : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 volume
      (transportedValue L u) (transportedFirstRaw L u k)
      (transportedSecondRaw L u k l)
      (L (coordinateAxis k)) (L (coordinateAxis l)) univ := by
  have H := (weak_second u k l).toOnLocallyL2 (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (U := univ)
  have HT := transportL2_weakSecond volume volume L 0 _ _ _ H
  simpa [transportedValue, transportedFirstRaw, transportedSecondRaw] using HT

/-- The recombined L² slots are the genuine weak ordered second derivatives
in the target coordinate axes. -/
theorem transported_weak_second
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume (transportedValue L u)
      (transportedFirst L u i) (transportedSecond L u i j)
      (coordinateAxis i) (coordinateAxis j) := by
  let c := inverseCoeff L
  have H (k l : Fin 2) := raw_weak_second L u k l
  have Hfirst (l : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 volume
      (transportedValue L u)
      (fun x ↦ c i 0 * transportedFirstRaw L u 0 x +
        c i 1 * transportedFirstRaw L u 1 x)
      (fun x ↦ c i 0 * transportedSecondRaw L u 0 l x +
        c i 1 * transportedSecondRaw L u 1 l x)
      (coordinateAxis i) (L (coordinateAxis l)) univ := by
    have Hsum := ((H 0 l).const_smul_first_direction (c i 0)).add_first_direction
      ((H 1 l).const_smul_first_direction (c i 1))
    rw [show c i 0 • L (coordinateAxis 0) + c i 1 • L (coordinateAxis 1) =
      coordinateAxis i from recombine_axes L i] at Hsum
    exact Hsum
  have Hsum := ((Hfirst 0).const_smul_second_direction (c j 0)).add_second_direction
    ((Hfirst 1).const_smul_second_direction (c j 1))
  rw [show c j 0 • L (coordinateAxis 0) + c j 1 • L (coordinateAxis 1) =
    coordinateAxis j from recombine_axes L j] at Hsum
  have Hon : HasWeakSecondLineDerivAtOn volume (transportedValue L u)
      (transportedFirst L u i) (transportedSecond L u i j)
      (coordinateAxis i) (coordinateAxis j) univ := by
    have hv : ∀ᵐ x ∂volume, x ∈ (univ : Set CoordinatePlane) →
        (transportedValue L u : CoordinatePlane → ℝ) x = transportedValue L u x :=
      Filter.Eventually.of_forall fun _ _ ↦ rfl
    have hg : ∀ᵐ x ∂volume, x ∈ (univ : Set CoordinatePlane) →
        (c i 0 * transportedFirstRaw L u 0 x + c i 1 * transportedFirstRaw L u 1 x) =
          (transportedFirst L u i : CoordinatePlane → ℝ) x := by
      exact (linearPair_coe (c i 0) (c i 1)
        (transportedFirstRaw L u 0) (transportedFirstRaw L u 1)).mono
          (fun _ hx _ ↦ by simpa [transportedFirst, c] using hx)
    have hh : ∀ᵐ x ∂volume, x ∈ (univ : Set CoordinatePlane) →
        (c j 0 * (c i 0 * transportedSecondRaw L u 0 0 x +
            c i 1 * transportedSecondRaw L u 1 0 x) +
          c j 1 * (c i 0 * transportedSecondRaw L u 0 1 x +
            c i 1 * transportedSecondRaw L u 1 1 x)) =
          (transportedSecond L u i j : CoordinatePlane → ℝ) x := by
      let h0 := inverseCoeff L i 0 • transportedSecondRaw L u 0 0 +
        inverseCoeff L i 1 • transportedSecondRaw L u 1 0
      let h1 := inverseCoeff L i 0 • transportedSecondRaw L u 0 1 +
        inverseCoeff L i 1 • transportedSecondRaw L u 1 1
      have hi0 := linearPair_coe (c i 0) (c i 1)
        (transportedSecondRaw L u 0 0) (transportedSecondRaw L u 1 0)
      have hi1 := linearPair_coe (c i 0) (c i 1)
        (transportedSecondRaw L u 0 1) (transportedSecondRaw L u 1 1)
      have ho := linearPair_coe (c j 0) (c j 1) h0 h1
      filter_upwards [hi0, hi1, ho] with x hx0 hx1 hxo
      intro _
      change _ = (c j 0 • h0 + c j 1 • h1 : Lp ℝ 2 volume) x
      rw [hx0, hx1]
      exact hxo
    exact ⟨Hsum.1.1.congr_ae_on hv hg, Hsum.1.2.congr_ae_on hg hh⟩
  exact ⟨fun φ hφ hφc ↦ Hon.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ Hon.2 φ hφ hφc (subset_univ _)⟩

private theorem affineSymm_quasiMeasurePreserving
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) :
    Measure.QuasiMeasurePreserving (affine L 0).symm
      (volume : Measure CoordinatePlane) (volume : Measure CoordinatePlane) := by
  have heq : (affine L 0).symm = affine L.symm 0 := by
    ext x j
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine L.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume L.symm 0]
  exact Measure.smul_absolutelyContinuous

/-- A common support of the original seven slots is carried to its affine
image by the normalized value, gradient, and Hessian readings. -/
theorem transported_zero_ae_outside
    (L : CoordinatePlane ≃L[ℝ] CoordinatePlane) (u : WholePlaneWeakW22)
    {S : Set CoordinatePlane}
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      u.value x = 0 ∧ (∀ i, u.first i x = 0) ∧
        ∀ i j, u.second i j x = 0) :
    let T := affine L 0
    ∀ᵐ y ∂volume, y ∉ T '' S →
      (transportedValue L u : CoordinatePlane → ℝ) y = 0 ∧
        (∀ i, (transportedFirst L u i : CoordinatePlane → ℝ) y = 0) ∧
          ∀ i j, (transportedSecond L u i j : CoordinatePlane → ℝ) y = 0 := by
  let T := affine L 0
  have hv0 : (valueL2 u : CoordinatePlane → ℝ) =ᵐ[volume] u.value :=
    u.value_memLp.coeFn_toLp
  have hg0 := ae_all_iff.mpr fun i ↦ (u.first_memLp i).coeFn_toLp
  have hh0 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (u.second_memLp i j).coeFn_toLp
  have hzL2 : ∀ᵐ x ∂volume, x ∉ S →
      (valueL2 u : CoordinatePlane → ℝ) x = 0 ∧
        (∀ i, (firstL2 u i : CoordinatePlane → ℝ) x = 0) ∧
          ∀ i j, (secondL2 u i j : CoordinatePlane → ℝ) x = 0 := by
    filter_upwards [hz, hv0, hg0, hh0] with x hx hvx hgx hhx
    intro hnot
    have hzero := hx hnot
    exact ⟨hvx.trans hzero.1, fun i ↦ (hgx i).trans (hzero.2.1 i),
      fun i j ↦ (hhx i j).trans (hzero.2.2 i j)⟩
  have hp := QuasiMeasurePreserving.ae (affineSymm_quasiMeasurePreserving L) hzL2
  have hv := transportL2_coe_ae volume volume L 0 (valueL2 u) (.rfl)
  have hg := ae_all_iff.mpr fun i ↦
    transportL2_coe_ae volume volume L 0 (firstL2 u i) (.rfl)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    transportL2_coe_ae volume volume L 0 (secondL2 u i j) (.rfl)
  have hfirst := ae_all_iff.mpr fun i ↦ linearPair_coe
    (inverseCoeff L i 0) (inverseCoeff L i 1)
    (transportedFirstRaw L u 0) (transportedFirstRaw L u 1)
  have hsecond := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
    let h0 := inverseCoeff L i 0 • transportedSecondRaw L u 0 0 +
      inverseCoeff L i 1 • transportedSecondRaw L u 1 0
    let h1 := inverseCoeff L i 0 • transportedSecondRaw L u 0 1 +
      inverseCoeff L i 1 • transportedSecondRaw L u 1 1
    have hi0 := linearPair_coe (inverseCoeff L i 0) (inverseCoeff L i 1)
      (transportedSecondRaw L u 0 0) (transportedSecondRaw L u 1 0)
    have hi1 := linearPair_coe (inverseCoeff L i 0) (inverseCoeff L i 1)
      (transportedSecondRaw L u 0 1) (transportedSecondRaw L u 1 1)
    have ho := linearPair_coe (inverseCoeff L j 0) (inverseCoeff L j 1) h0 h1
    filter_upwards [hi0, hi1, ho] with y hy0 hy1 hyo
    calc
      (transportedSecond L u i j : CoordinatePlane → ℝ) y =
          (inverseCoeff L j 0 • h0 + inverseCoeff L j 1 • h1 :
            Lp ℝ 2 volume) y := rfl
      _ = inverseCoeff L j 0 * h0 y + inverseCoeff L j 1 * h1 y := hyo.symm
      _ = inverseCoeff L j 0 *
            (inverseCoeff L i 0 * transportedSecondRaw L u 0 0 y +
             inverseCoeff L i 1 * transportedSecondRaw L u 1 0 y) +
          inverseCoeff L j 1 *
            (inverseCoeff L i 0 * transportedSecondRaw L u 0 1 y +
             inverseCoeff L i 1 * transportedSecondRaw L u 1 1 y) := by
              rw [hy0.symm, hy1.symm]
  filter_upwards [hp, hv, hg, hh, hfirst, hsecond] with y hy hvy hgy hhy hfy hsy hnot
  have hnot' : T.symm y ∉ S := by
    intro hm
    exact hnot ⟨T.symm y, hm, T.apply_symm_apply y⟩
  have hzero := hy hnot'
  change ∀ k, (transportedFirstRaw L u k : CoordinatePlane → ℝ) y =
    (firstL2 u k : CoordinatePlane → ℝ) (T.symm y) at hgy
  change ∀ k l, (transportedSecondRaw L u k l : CoordinatePlane → ℝ) y =
    (secondL2 u k l : CoordinatePlane → ℝ) (T.symm y) at hhy
  have hrval : (transportedValue L u : CoordinatePlane → ℝ) y = 0 :=
    hvy.trans hzero.1
  have hrfirst (i : Fin 2) : (transportedFirst L u i : CoordinatePlane → ℝ) y = 0 := by
    change (inverseCoeff L i 0 • transportedFirstRaw L u 0 +
      inverseCoeff L i 1 • transportedFirstRaw L u 1 : Lp ℝ 2 volume) y = 0
    rw [← hfy i, hgy 0, hgy 1, hzero.2.1 0, hzero.2.1 1]
    simp
  have hrsecond (i j : Fin 2) :
      (transportedSecond L u i j : CoordinatePlane → ℝ) y = 0 := by
    rw [hsy i j, hhy 0 0, hhy 1 0, hhy 0 1, hhy 1 1,
      hzero.2.2 0 0, hzero.2.2 1 0, hzero.2.2 0 1, hzero.2.2 1 1]
    simp
  exact ⟨hrval, hrfirst, hrsecond⟩

end SteklovLean.WholePlaneWeakW22LinearTransport

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_coe_ae

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.transformedSecondValue_symm_transformedSecondValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.transformedSecondValue_symm_transformedSecondValue

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_refl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_refl_eq

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.transportedSecond_eq_sum

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.secondTransportNormFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.secondTransportNormFactor

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.norm_transportedSecond_le_sum_secondL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.norm_transportedSecond_le_sum_secondL2

/-- info: 'SteklovLean.WholePlaneWeakW22LinearTransport.transported_weak_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22LinearTransport.transported_weak_second
