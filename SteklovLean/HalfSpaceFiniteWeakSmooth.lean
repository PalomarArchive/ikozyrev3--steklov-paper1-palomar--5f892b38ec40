module

public import SteklovLean.HalfSpaceFiniteWeakGreenJet
public import SteklovLean.HalfSpaceFiniteReflectionSobolev

@[expose] public section

/-!
# Smoothness up to the boundary from compact finite weak jets

This is the complete abstract endpoint used by the geometric bootstrap: for
every requested order it suffices to construct a compact finite weak jet on
the upper half-plane.  Boundary traces, seam cancellation, Euclidean
transport, Sobolev gain, and compatibility of the finite-order
representatives are all discharged here.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceFiniteWeakSmooth

open HalfSpaceW22Extension
open AffineHaarWeakTransport
open HalfSpaceFiniteWeakGreenJet
open HalfSpaceFiniteReflectionSobolev

set_option autoImplicit false

theorem contDiffOn_infty_of_compact_finite_weak_jets
    (f : CoordinatePlane → ℝ)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (data : ∀ n, CompactUpperWeakFiniteJet (2 * (n + 1)) (jet n))
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (ψ : EuclideanPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψone : ∀ x ∈ O, ψ x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
      (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  exact contDiffWithinOn_infty_of_finite_green_jets f jet hroot
    (fun n ↦ (data n).toUpperGreenFiniteJet) hO ψ hψ hψc hψone r hr hfr

/-- Pointwise boundary smoothness when the compact finite jet and cutoff
plateau may vary with the requested order. -/
theorem contDiffWithinAt_infty_of_compact_finite_weak_jets_varying
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (data : ∀ n, CompactUpperWeakFiniteJet (2 * (n + 1)) (jet n))
    (x : EuclideanPlane) (hxUpper : x ∈ euclideanUpperHalfPlane)
    (O : ℕ → Set EuclideanPlane) (hO : ∀ n, IsOpen (O n))
    (hxO : ∀ n, x ∈ O n)
    (ψ : ℕ → EuclideanPlane → ℝ) (hψ : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψone : ∀ n y, y ∈ O n → ψ n y = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hroot : ∀ n,
      (fun y ↦ jet n [] ((affine planeEquiv 0).symm y)) =ᵐ[
        volume.restrict (O n ∩ euclideanUpperHalfPlane)] r) :
    ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane x := by
  exact contDiffWithinAt_infty_of_finite_green_jets_varying
    jet (fun n ↦ (data n).toUpperGreenFiniteJet) x hxUpper
      O hO hxO ψ hψ hψc hψone r hr hroot

end SteklovLean.HalfSpaceFiniteWeakSmooth

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteWeakSmooth.contDiffOn_infty_of_compact_finite_weak_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteWeakSmooth.contDiffOn_infty_of_compact_finite_weak_jets

/-- info: 'SteklovLean.HalfSpaceFiniteWeakSmooth.contDiffWithinAt_infty_of_compact_finite_weak_jets_varying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteWeakSmooth.contDiffWithinAt_infty_of_compact_finite_weak_jets_varying

end AxiomCheck
