module

public import SteklovLean.HalfSpaceInteriorApproxFirstDerivative
public import SteklovLean.HalfSpaceWeakFirstCalculus
public import SteklovLean.HalfSpaceConstantOutsideCompact
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# First-order flux approximation from one-sided coefficient regularity

For a manifold with boundary the physical coefficient is smooth on the
closed half-plane, but need not have a prescribed smooth extension across
the boundary.  This module differentiates its flux intrinsically on the
half-plane, using `withinPartial` for the coefficient derivative.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace SteklovLean.HalfSpaceWithinFluxFirstApproximation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceInteriorApproxFirstDerivative
open HalfSpaceWeakFirstCalculus HalfSpaceWeakFirstApprox WeakDeriv
open HalfSpaceWithinApprox WeakLocalMultiplier
open VariableEllipticWeakDivergence

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- One-sided Leibniz derivative of a coordinate flux row. -/
def withinFluxDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g H : Fin 2 → CoordinatePlane → ℝ) (k i : Fin 2)
    (x : CoordinatePlane) : ℝ :=
  ∑ j : Fin 2,
    (a i j x * H j x + withinPartial (a i j) k x * g j x)

private theorem coefficient_memLp_top
    {a : CoordinatePlane → ℝ} (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hac : HasCompactSupport a) : MemLp a (⊤ : ℝ≥0∞) ν := by
  apply HalfSpaceConstantOutsideCompact.memLp_top
    (K := tsupport a) (c := 0) hac ha.continuousOn
  intro x hx hxc
  exact image_eq_zero_of_notMem_tsupport hxc

private theorem derivative_memLp_top
    {a : CoordinatePlane → ℝ} (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hac : HasCompactSupport a) (k : Fin 2) :
    MemLp (withinPartial a k) (⊤ : ℝ≥0∞) ν := by
  apply HalfSpaceConstantOutsideCompact.withinPartial_memLp_top
    (K := tsupport a) (c := 0) hac ha
  intro x hx hxc
  exact image_eq_zero_of_notMem_tsupport hxc

private theorem memLp_mul_left {a u : CoordinatePlane → ℝ}
    (ha : ContDiffOn ℝ 1 a upperHalfPlane) (hac : HasCompactSupport a)
    (hu : MemLp u 2 ν) : MemLp (fun x ↦ a x * u x) 2 ν := by
  exact (coefficient_memLp_top ha hac).fun_mul hu

private theorem memLp_mul_derivative {a u : CoordinatePlane → ℝ}
    (ha : ContDiffOn ℝ 1 a upperHalfPlane) (hac : HasCompactSupport a)
    (hu : MemLp u 2 ν) (k : Fin 2) :
    MemLp (fun x ↦ withinPartial a k x * u x) 2 ν := by
  exact (derivative_memLp_top ha hac k).fun_mul hu

/-- A compact coefficient matrix smooth from within the closed half-plane
maps an `L²` vector field to an `L²` flux on that half-plane. -/
theorem flux_memLp_upper
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j, MemLp (g j) 2 ν) (i : Fin 2) :
    MemLp (flux a g i) 2 ν := by
  unfold flux
  apply memLp_finsetSum
  intro j _
  exact memLp_mul_left ((has i j).of_le (by norm_num)) (hac i j) (hg j)

public theorem derivative_memLp_upper
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g H : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j, MemLp (g j) 2 ν) (hH : ∀ j, MemLp (H j) 2 ν)
    (k i : Fin 2) : MemLp (withinFluxDerivative a g H k i) 2 ν := by
  unfold withinFluxDerivative
  apply memLp_finsetSum
  intro j _
  apply MemLp.add
  · exact memLp_mul_left ((has i j).of_le (by norm_num)) (hac i j) (hH j)
  · exact memLp_mul_derivative ((has i j).of_le (by norm_num))
      (hac i j) (hg j) k

public theorem flux_hasCompactSupport
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) (i : Fin 2) :
    HasCompactSupport (upperHalfPlane.indicator (flux a g i)) := by
  have hc : HasCompactSupport (flux a g i) := by
    unfold flux
    apply HasCompactSupport.intro ((hac i 0).union (hac i 1))
    intro x hx
    rw [Fin.sum_univ_two,
      image_eq_zero_of_notMem_tsupport (fun h0 ↦ hx (Or.inl h0)),
      image_eq_zero_of_notMem_tsupport (fun h1 ↦ hx (Or.inr h1))]
    simp
  apply HasCompactSupport.intro hc
  intro x hx
  by_cases hxu : x ∈ upperHalfPlane
  · rw [indicator_of_mem hxu]
    exact image_eq_zero_of_notMem_tsupport hx
  · exact indicator_of_notMem hxu _

/-- First-order approximation of a variable flux row using only smoothness
within the physical half-plane. -/
def fluxApprox
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) (i : Fin 2) :
    Approx (flux a g i)
      (fun k ↦ withinFluxDerivative a g (fun j ↦ h j k) k i) := by
  apply HalfSpaceWeakFirstApprox.approx
    (flux_memLp_upper a g hac has base.first_memLp i)
    (fun k ↦ derivative_memLp_upper a g (fun j ↦ h j k)
      hac has base.first_memLp (fun j ↦ base.second_memLp j k) k i)
    ?_ (flux_hasCompactSupport a g hac i)
  intro k
  have hterm (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (fun x ↦ a i j x * g j x)
      (fun x ↦ a i j x * h j k x +
        g j x * fderiv ℝ (a i j) x (coordinateAxis k))
      (coordinateAxis k) openUpperHalfPlane :=
    WeakLocalMultiplier.mul_contDiffOn
      (weakLine_of_approx (firstDerivativeApprox base j) k)
      isOpen_upper ((has i j).mono open_upper_subset)
  have htermWithin (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (fun x ↦ a i j x * g j x)
      (fun x ↦ a i j x * h j k x +
        withinPartial (a i j) k x * g j x)
      (coordinateAxis k) openUpperHalfPlane := by
    apply (hterm j).congr_on
    · intro x hx
      rfl
    · intro x hx
      have hxU : x ∈ upperHalfPlane := open_upper_subset hx
      have he : withinPartial (a i j) k x =
          fderiv ℝ (a i j) x (coordinateAxis k) := by
        rw [withinPartial, fderivWithin_of_mem_nhds (upper_mem_nhds hx)]
      rw [he]
      ring
  have hadd := (htermWithin 0).add (htermWithin 1)
  apply hadd.1.congr_on
  · intro x hx
    simp [flux, Fin.sum_univ_two]
  · intro x hx
    simp [withinFluxDerivative, Fin.sum_univ_two, add_assoc]

end SteklovLean.HalfSpaceWithinFluxFirstApproximation

/-- info: 'SteklovLean.HalfSpaceWithinFluxFirstApproximation.fluxApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinFluxFirstApproximation.fluxApprox
