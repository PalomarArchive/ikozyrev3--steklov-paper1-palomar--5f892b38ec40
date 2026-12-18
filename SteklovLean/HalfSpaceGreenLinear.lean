module

public import SteklovLean.HalfSpaceSmoothGreenWitness

@[expose] public section

/-! # Linear operations on upper-half-plane Green data

The Green identities are stable under subtraction.  This is the algebraic
operation needed to form a harmonic local packet from a Poisson packet and
its sourced zero-boundary correction.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Function
open scoped ContDiff

namespace SteklovLean.HalfSpaceGreenLinear

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceSmoothGreenWitness

variable {f₁ f₂ : CoordinatePlane → ℝ}
  {J₁ J₂ : Fin 2 → CoordinatePlane → ℝ}
  {H₁ H₂ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Subtraction of two genuine weak `W²,²` Green packets.  The value and
first traces are subtracted together with all interior jet slots. -/
def UpperGreenW22Data.sub
    (Q₁ : UpperGreenW22Data f₁ J₁ H₁)
    (Q₂ : UpperGreenW22Data f₂ J₂ H₂) :
    UpperGreenW22Data (f₁ - f₂) (J₁ - J₂) (H₁ - H₂) where
  valueTrace := Q₁.valueTrace - Q₂.valueTrace
  firstTrace := Q₁.firstTrace - Q₂.firstTrace
  value_memLp := Q₁.value_memLp.sub Q₂.value_memLp
  first_memLp i := (Q₁.first_memLp i).sub (Q₂.first_memLp i)
  second_memLp i j := (Q₁.second_memLp i j).sub (Q₂.second_memLp i j)
  valueTrace_memLp := Q₁.valueTrace_memLp.sub Q₂.valueTrace_memLp
  firstTrace_memLp i := (Q₁.firstTrace_memLp i).sub (Q₂.firstTrace_memLp i)
  firstGreen i φ hφ hφc := by
    let dφ : CoordinatePlane → ℝ := fun x ↦
      fderiv ℝ φ x (coordinateAxis i)
    have hdφ : MemLp dφ 2 (volume.restrict upperHalfPlane) :=
      ((EuclideanClosable.contDiff_fderiv_apply hφ
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
          (EuclideanClosable.hasCompactSupport_fderiv_apply hφc
            (coordinateAxis i))).restrict _
    have hφu : MemLp φ 2 (volume.restrict upperHalfPlane) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
    have hφb : MemLp (fun t ↦ φ (boundaryPoint t)) 2
        (volume : Measure ℝ) := memLp_boundaryComp hφ.continuous hφc
    have hleft :
        (∫ x, (f₁ x - f₂ x) * dφ x ∂(volume.restrict upperHalfPlane)) =
          (∫ x, f₁ x * dφ x ∂(volume.restrict upperHalfPlane)) -
            ∫ x, f₂ x * dφ x ∂(volume.restrict upperHalfPlane) := by
      calc
        _ = ∫ x, f₁ x * dφ x - f₂ x * dφ x
              ∂(volume.restrict upperHalfPlane) := by
            apply integral_congr_ae
            exact .of_forall fun x ↦ by ring
        _ = _ := integral_sub (Q₁.value_memLp.integrable_mul hdφ)
          (Q₂.value_memLp.integrable_mul hdφ)
    have hbulk :
        (∫ x, (J₁ i x - J₂ i x) * φ x
          ∂(volume.restrict upperHalfPlane)) =
          (∫ x, J₁ i x * φ x ∂(volume.restrict upperHalfPlane)) -
            ∫ x, J₂ i x * φ x ∂(volume.restrict upperHalfPlane) := by
      calc
        _ = ∫ x, J₁ i x * φ x - J₂ i x * φ x
              ∂(volume.restrict upperHalfPlane) := by
            apply integral_congr_ae
            exact .of_forall fun x ↦ by ring
        _ = _ := integral_sub ((Q₁.first_memLp i).integrable_mul hφu)
          ((Q₂.first_memLp i).integrable_mul hφu)
    have hboundary :
        boundaryPairing (Q₁.valueTrace - Q₂.valueTrace) φ =
          boundaryPairing Q₁.valueTrace φ - boundaryPairing Q₂.valueTrace φ := by
      unfold boundaryPairing
      calc
        _ = ∫ t, Q₁.valueTrace t * φ (boundaryPoint t) -
              Q₂.valueTrace t * φ (boundaryPoint t) := by
            apply integral_congr_ae
            exact .of_forall fun t ↦ by
              change (Q₁.valueTrace t - Q₂.valueTrace t) *
                φ (boundaryPoint t) = _
              ring
        _ = _ := integral_sub (Q₁.valueTrace_memLp.integrable_mul hφb)
          (Q₂.valueTrace_memLp.integrable_mul hφb)
    rw [show (∫ x, (f₁ - f₂) x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, (f₁ x - f₂ x) * dφ x
          ∂(volume.restrict upperHalfPlane) from rfl]
    rw [hleft, Q₁.firstGreen i φ hφ hφc, Q₂.firstGreen i φ hφ hφc]
    change _ = -(if i = 0 then boundaryPairing
      (Q₁.valueTrace - Q₂.valueTrace) φ else 0) -
        ∫ x, (J₁ i x - J₂ i x) * φ x
          ∂(volume.restrict upperHalfPlane)
    rw [hbulk, hboundary]
    by_cases hi : i = 0 <;> simp [hi] <;> ring
  secondGreen i j φ hφ hφc := by
    let dφ : CoordinatePlane → ℝ := fun x ↦
      fderiv ℝ φ x (coordinateAxis j)
    have hdφ : MemLp dφ 2 (volume.restrict upperHalfPlane) :=
      ((EuclideanClosable.contDiff_fderiv_apply hφ
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
          (EuclideanClosable.hasCompactSupport_fderiv_apply hφc
            (coordinateAxis j))).restrict _
    have hφu : MemLp φ 2 (volume.restrict upperHalfPlane) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
    have hφb : MemLp (fun t ↦ φ (boundaryPoint t)) 2
        (volume : Measure ℝ) := memLp_boundaryComp hφ.continuous hφc
    have hleft :
        (∫ x, (J₁ i x - J₂ i x) * dφ x
          ∂(volume.restrict upperHalfPlane)) =
          (∫ x, J₁ i x * dφ x ∂(volume.restrict upperHalfPlane)) -
            ∫ x, J₂ i x * dφ x ∂(volume.restrict upperHalfPlane) := by
      calc
        _ = ∫ x, J₁ i x * dφ x - J₂ i x * dφ x
              ∂(volume.restrict upperHalfPlane) := by
            apply integral_congr_ae
            exact .of_forall fun x ↦ by ring
        _ = _ := integral_sub ((Q₁.first_memLp i).integrable_mul hdφ)
          ((Q₂.first_memLp i).integrable_mul hdφ)
    have hbulk :
        (∫ x, (H₁ i j x - H₂ i j x) * φ x
          ∂(volume.restrict upperHalfPlane)) =
          (∫ x, H₁ i j x * φ x ∂(volume.restrict upperHalfPlane)) -
            ∫ x, H₂ i j x * φ x ∂(volume.restrict upperHalfPlane) := by
      calc
        _ = ∫ x, H₁ i j x * φ x - H₂ i j x * φ x
              ∂(volume.restrict upperHalfPlane) := by
            apply integral_congr_ae
            exact .of_forall fun x ↦ by ring
        _ = _ := integral_sub ((Q₁.second_memLp i j).integrable_mul hφu)
          ((Q₂.second_memLp i j).integrable_mul hφu)
    have hboundary :
        boundaryPairing ((Q₁.firstTrace - Q₂.firstTrace) i) φ =
          boundaryPairing (Q₁.firstTrace i) φ -
            boundaryPairing (Q₂.firstTrace i) φ := by
      unfold boundaryPairing
      calc
        _ = ∫ t, Q₁.firstTrace i t * φ (boundaryPoint t) -
              Q₂.firstTrace i t * φ (boundaryPoint t) := by
            apply integral_congr_ae
            exact .of_forall fun t ↦ by
              change (Q₁.firstTrace i t - Q₂.firstTrace i t) *
                φ (boundaryPoint t) = _
              ring
        _ = _ := integral_sub ((Q₁.firstTrace_memLp i).integrable_mul hφb)
          ((Q₂.firstTrace_memLp i).integrable_mul hφb)
    rw [show (∫ x, (J₁ - J₂) i x * fderiv ℝ φ x (coordinateAxis j)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, (J₁ i x - J₂ i x) * dφ x
          ∂(volume.restrict upperHalfPlane) from rfl]
    rw [hleft, Q₁.secondGreen i j φ hφ hφc,
      Q₂.secondGreen i j φ hφ hφc]
    change _ = -(if j = 0 then boundaryPairing
      ((Q₁.firstTrace - Q₂.firstTrace) i) φ else 0) -
        ∫ x, (H₁ i j x - H₂ i j x) * φ x
          ∂(volume.restrict upperHalfPlane)
    rw [hbulk, hboundary]
    by_cases hj : j = 0 <;> simp [hj] <;> ring

end SteklovLean.HalfSpaceGreenLinear

/-- info: 'SteklovLean.HalfSpaceGreenLinear.UpperGreenW22Data.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenLinear.UpperGreenW22Data.sub
