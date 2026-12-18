module

public import SteklovLean.HalfSpaceWeakFirstOddApproximation
public import SteklovLean.HalfSpaceGreenTangentialTrace

@[expose] public section

/-! # First derivatives of an interior H² approximation as H¹ data

An `InteriorApprox` already approximates every first derivative together
with its two weak first derivatives.  This file packages that row of the
weak Hessian as the first-order datum required by the boundary energy cycle.
The trace supplied by the first-order closure is identified with the
previously constructed `firstTrace` of the original H² approximation.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceInteriorApproxFirstDerivative

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace
open HalfSpaceBoundaryLimits HalfSpaceL2TraceClosure
open HalfSpaceGreenTangentialTrace HalfSpaceWeakFirstOddApproximation
open HalfSpaceDirichletOddExtension

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- A row of an interior H² approximation is genuine first-order
approximation data for the corresponding first derivative. -/
def firstDerivativeApprox (A : InteriorApprox f g h) (i : Fin 2) :
    Approx (g i) (fun j ↦ h i j) where
  seq n x := fderiv ℝ (A.seq n) x (coordinateAxis i)
  seq_contDiff n :=
    EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i)
  seq_hasCompactSupport n :=
    EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
      (coordinateAxis i)
  value_memLp := A.first_memLp i
  first_memLp j := A.second_memLp i j
  tendsto_value := A.tendsto_first i
  tendsto_first j := A.tendsto_second i j

/-- The first-order trace of a derivative row is exactly the old H²
boundary representative, viewed as an L² class. -/
theorem trace_firstDerivativeApprox (A : InteriorApprox f g h) (i : Fin 2) :
    trace (firstDerivativeApprox A i) =
      (exists_firstTrace A i).choose_spec.1.toLp (firstTrace A i) := by
  simpa only [trace, firstDerivativeApprox] using closureTrace_firstPair A i

/-- Pointwise representatives of the two trace constructions agree almost
everywhere. -/
theorem trace_firstDerivativeApprox_ae (A : InteriorApprox f g h) (i : Fin 2) :
    (fun t ↦ trace (firstDerivativeApprox A i) t) =ᵐ[volume] firstTrace A i := by
  rw [trace_firstDerivativeApprox]
  exact (exists_firstTrace A i).choose_spec.1.coeFn_toLp

/-- A vanishing old first trace is a literal zero trace in the first-order
closed trace space. -/
theorem trace_firstDerivativeApprox_eq_zero (A : InteriorApprox f g h) (i : Fin 2)
    (hz : firstTrace A i =ᵐ[volume] (0 : ℝ → ℝ)) :
    trace (firstDerivativeApprox A i) = 0 := by
  apply Lp.ext
  filter_upwards [trace_firstDerivativeApprox_ae A i, hz] with t ht hzt
  simpa using ht.trans hzt

/-- Zero Dirichlet trace of the original field forces the first-order trace
of its tangential derivative to vanish. -/
theorem trace_tangentialDerivative_eq_zero (A : InteriorApprox f g h)
    (hvalue : valueTrace A =ᵐ[volume] (0 : ℝ → ℝ)) :
    trace (firstDerivativeApprox A 1) = 0 := by
  apply trace_firstDerivativeApprox_eq_zero
  exact firstTrace_one_eq_zero_of_valueTrace_eq_zero
    (toUpperGreenW22Data A) hvalue

/-- The tangential derivative therefore admits a genuine first-order smooth
compact approximation whose members vanish pointwise on the boundary.  This
is the non-circular input needed by the tangential boundary energy estimate. -/
theorem exists_tangential_boundary_zero_approx
    (A : InteriorApprox f g h)
    (hvalue : valueTrace A =ᵐ[volume] (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    ∃ B : Approx (g 1) (fun j ↦ h 1 j),
      ∀ n t, B.seq n (boundaryPoint t) = 0 :=
  exists_boundary_zero_approx (firstDerivativeApprox A 1)
    (trace_tangentialDerivative_eq_zero A hvalue) hK hz

/-- A common compact essential support for the tangential gradient component
and its Hessian row supplies the reflected-support premise automatically. -/
theorem exists_tangential_boundary_zero_approx_of_support
    (A : InteriorApprox f g h)
    (hvalue : valueTrace A =ᵐ[volume] (0 : ℝ → ℝ))
    {S : Set CoordinatePlane} (hS : IsCompact S)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ S →
      g 1 x = 0 ∧ ∀ j, h 1 j x = 0) :
    ∃ B : Approx (g 1) (fun j ↦ h 1 j),
      ∀ n t, B.seq n (boundaryPoint t) = 0 := by
  have hv := oddJetExtension_zero_ae_outside 0
    (hz.mono fun x hx hnot ↦ (hx hnot).1)
  have hh := ae_all_iff.mpr fun j ↦ oddJetExtension_zero_ae_outside
    (normalMultiplicity₁ j) (hz.mono fun x hx hnot ↦ (hx hnot).2 j)
  apply exists_tangential_boundary_zero_approx A hvalue
    (oddReflectedSupport_compact hS)
  filter_upwards [hv, hh] with x hvx hhx hnot
  exact ⟨hvx hnot, fun j ↦ hhx j hnot⟩

end SteklovLean.HalfSpaceInteriorApproxFirstDerivative

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox_ae

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_firstDerivativeApprox_eq_zero

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_tangentialDerivative_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.trace_tangentialDerivative_eq_zero

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.exists_tangential_boundary_zero_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.exists_tangential_boundary_zero_approx

/-- info: 'SteklovLean.HalfSpaceInteriorApproxFirstDerivative.exists_tangential_boundary_zero_approx_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceInteriorApproxFirstDerivative.exists_tangential_boundary_zero_approx_of_support
