module

public import SteklovLean.HalfSpaceInteriorApproxFirstDerivative
public import SteklovLean.HalfSpaceWeakFirstCalculus
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-! # First-order approximation of a localized variable flux

An `InteriorApprox` supplies a genuine weak Hessian on the open upper
half-plane.  Multiplying its gradient by a globally smooth compactly
supported coefficient matrix therefore gives an honest first-order flux
approximation.  This is the input required to differentiate a localized
divergence equation tangentially without assuming third derivatives.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace SteklovLean.HalfSpaceFluxFirstApproximation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier
open HalfSpaceInteriorApproxFirstDerivative HalfSpaceWeakFirstCalculus
open HalfSpaceWeakFirstApprox WeakDeriv
open VariableEllipticWeakDivergence

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

private theorem memLp_mul_left {c u : CoordinatePlane → ℝ}
    (hc : Continuous c) (hcc : HasCompactSupport c) (hu : MemLp u 2 ν) :
    MemLp (fun x ↦ c x * u x) 2 ν := by
  have htop : MemLp c (⊤ : ℝ≥0∞) ν :=
    hc.memLp_top_of_hasCompactSupport hcc ν
  exact htop.fun_mul hu

public theorem flux_memLp_upper
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hg : ∀ j, MemLp (g j) 2 ν) (i : Fin 2) :
    MemLp (flux a g i) 2 ν := by
  unfold flux
  apply memLp_finsetSum
  intro j hj
  exact memLp_mul_left (has i j).continuous (hac i j) (hg j)

public theorem fluxDerivative_memLp_upper
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g H : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hg : ∀ j, MemLp (g j) 2 ν) (hH : ∀ j, MemLp (H j) 2 ν)
    (k i : Fin 2) :
    MemLp (fluxDirectionalDerivative (coordinateAxis k) a g H i) 2 ν := by
  unfold fluxDirectionalDerivative
  apply memLp_finsetSum
  intro j hj
  apply MemLp.add
  · exact memLp_mul_left (has i j).continuous (hac i j) (hH j)
  · have hdc : Continuous
        (fun x ↦ fderiv ℝ (a i j) x (coordinateAxis k)) :=
      ((has i j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdcc : HasCompactSupport
        (fun x ↦ fderiv ℝ (a i j) x (coordinateAxis k)) :=
      (hac i j).fderiv_apply (𝕜 := ℝ) (coordinateAxis k)
    have hp := memLp_mul_left hdc hdcc (hg j)
    convert hp using 1
    ext x
    simp [mul_comm]

private theorem flux_hasCompactSupport
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) (i : Fin 2) :
    HasCompactSupport (flux a g i) := by
  unfold flux
  apply HasCompactSupport.intro ((hac i 0).union (hac i 1))
  intro x hx
  have hx0 : x ∉ tsupport (a i 0) := fun h ↦ hx (Or.inl h)
  have hx1 : x ∉ tsupport (a i 1) := fun h ↦ hx (Or.inr h)
  rw [Fin.sum_univ_two, image_eq_zero_of_notMem_tsupport hx0,
    image_eq_zero_of_notMem_tsupport hx1]
  simp

public theorem indicator_flux_hasCompactSupport
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) (i : Fin 2) :
    HasCompactSupport (upperHalfPlane.indicator (flux a g i)) := by
  have hc := flux_hasCompactSupport a g hac i
  apply HasCompactSupport.intro hc
  intro x hx
  by_cases hxu : x ∈ upperHalfPlane
  · rw [indicator_of_mem hxu]
    exact image_eq_zero_of_notMem_tsupport hx
  · exact indicator_of_notMem hxu _

/-- First-order half-space approximation of one row of a smooth localized
variable flux.  The derivative slot is the literal weak Leibniz formula. -/
def fluxApprox
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (i : Fin 2) :
    Approx (flux a g i)
      (fun k ↦ fluxDirectionalDerivative (coordinateAxis k) a g
        (fun j ↦ h j k) i) := by
  apply HalfSpaceWeakFirstApprox.approx
    (flux_memLp_upper a g hac has base.first_memLp i)
    (fun k ↦ fluxDerivative_memLp_upper a g (fun j ↦ h j k)
      hac has base.first_memLp (fun j ↦ base.second_memLp j k) k i)
    ?_ (indicator_flux_hasCompactSupport a g hac i)
  intro k
  have hterm (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (fun x ↦ a i j x * g j x)
      (fun x ↦ a i j x * h j k x +
        g j x * fderiv ℝ (a i j) x (coordinateAxis k))
      (coordinateAxis k) openUpperHalfPlane :=
    (weakLine_of_approx (firstDerivativeApprox base j) k).mul_smooth_locallyL2
      (has i j)
  have hadd := (hterm 0).add (hterm 1)
  apply hadd.1.congr_on
  · intro x hx
    simp [flux, Fin.sum_univ_two]
  · intro x hx
    simp [fluxDirectionalDerivative, Fin.sum_univ_two, add_assoc]

end SteklovLean.HalfSpaceFluxFirstApproximation

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFluxFirstApproximation.fluxApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxFirstApproximation.fluxApprox

end AxiomCheck
