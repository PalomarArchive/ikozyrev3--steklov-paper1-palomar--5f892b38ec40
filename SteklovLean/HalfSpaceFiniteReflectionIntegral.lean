module

public import SteklovLean.HalfSpaceFiniteReflectionExtension
public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# Integral formulas for finite-order half-space reflection

These formulas replace the three manually expanded branches of the old
`W²,²` seam proof by a finite sum.  They are the measure-theoretic input for
closing every weak derivative link of a finite reflected jet.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.HalfSpaceFiniteReflectionIntegral

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionCoefficients
open HalfSpaceFiniteReflectionExtension

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane
local notation "ν₋" => volume.restrict openLowerHalfPlane

theorem node_mul_scale (n : ℕ) (l : Fin (n + 1)) :
    node n l * scale n l = -1 := by
  simp only [node, scale]
  have hne : (l : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Expand the lower reflected derivative pairing into its finitely many
normal rescaling branches. -/
theorem integral_reflectedLower_mul_fderiv_axis
    (n order : ℕ) {q φ : CoordinatePlane → ℝ}
    (hq : MemLp q 2 ν) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (i : Fin 2) :
    (∫ x, reflectedLower n order q x *
        fderiv ℝ φ x (coordinateAxis i) ∂ν₋) =
      ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ order *
        ∫ x, q (normalRescale (scale n l) x) *
          fderiv ℝ φ x (coordinateAxis i) ∂ν₋ := by
  let dφ : CoordinatePlane → ℝ := fun x ↦
    fderiv ℝ φ x (coordinateAxis i)
  have hdcont : Continuous dφ :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
  have hdc : HasCompactSupport dφ :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i)
  have hdmem : MemLp dφ 2 ν₋ :=
    (hdcont.memLp_of_hasCompactSupport hdc).restrict _
  have hint (l : Fin (n + 1)) : Integrable
      (fun x ↦ coefficient n l * (node n l) ^ order *
        (q (normalRescale (scale n l) x) * dφ x)) ν₋ := by
    have hcomp := memLp_comp_normalRescale_restrict_openLower (scale_pos n l) hq
    exact (hcomp.integrable_mul hdmem).const_mul _
  calc
    (∫ x, reflectedLower n order q x *
        fderiv ℝ φ x (coordinateAxis i) ∂ν₋) =
      ∫ x, ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ order *
        (q (normalRescale (scale n l) x) * dφ x) ∂ν₋ := by
          apply integral_congr_ae
          exact .of_forall fun x ↦ by
            simp only [reflectedLower, dφ]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro l _
            ring
    _ = ∑ l : Fin (n + 1), ∫ x,
        coefficient n l * (node n l) ^ order *
          (q (normalRescale (scale n l) x) * dφ x) ∂ν₋ :=
      integral_finset_sum _ (fun l _ ↦ hint l)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_const_mul]

/-- Expand the lower reflected value pairing into its finitely many normal
rescaling branches. -/
theorem integral_reflectedLower_mul
    (n order : ℕ) {q φ : CoordinatePlane → ℝ}
    (hq : MemLp q 2 ν) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, reflectedLower n order q x * φ x ∂ν₋) =
      ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ order *
        ∫ x, q (normalRescale (scale n l) x) * φ x ∂ν₋ := by
  have hφmem : MemLp φ 2 ν₋ :=
    (hφ.memLp_of_hasCompactSupport hφc).restrict _
  have hint (l : Fin (n + 1)) : Integrable
      (fun x ↦ coefficient n l * (node n l) ^ order *
        (q (normalRescale (scale n l) x) * φ x)) ν₋ := by
    have hcomp := memLp_comp_normalRescale_restrict_openLower (scale_pos n l) hq
    exact (hcomp.integrable_mul hφmem).const_mul _
  calc
    (∫ x, reflectedLower n order q x * φ x ∂ν₋) =
      ∫ x, ∑ l : Fin (n + 1), coefficient n l * (node n l) ^ order *
        (q (normalRescale (scale n l) x) * φ x) ∂ν₋ := by
          apply integral_congr_ae
          exact .of_forall fun x ↦ by
            simp only [reflectedLower]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro l _
            ring
    _ = ∑ l : Fin (n + 1), ∫ x,
        coefficient n l * (node n l) ^ order *
          (q (normalRescale (scale n l) x) * φ x) ∂ν₋ :=
      integral_finset_sum _ (fun l _ ↦ hint l)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_const_mul]

end SteklovLean.HalfSpaceFiniteReflectionIntegral

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionIntegral.integral_reflectedLower_mul_fderiv_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionIntegral.integral_reflectedLower_mul_fderiv_axis

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionIntegral.integral_reflectedLower_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionIntegral.integral_reflectedLower_mul

end AxiomCheck
