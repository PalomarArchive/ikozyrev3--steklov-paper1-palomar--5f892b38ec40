module

public import SteklovLean.HalfSpaceSymmetricWeakFiniteJet
public import SteklovLean.HalfSpaceLocalWeakSmooth

@[expose] public section

/-!
# Boundary smoothness from symmetric weak jets

This is the final consumer-facing form of the boundary bootstrap: the PDE
induction supplies only the linearly many symmetric components at every
finite depth, while the existing ordered-jet, cutoff, reflection, and
Sobolev machinery supplies one smooth physical representative.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceSymmetricWeakSmooth

open HalfSpaceW22Extension
open AffineHaarWeakTransport HalfSpaceFiniteReflectionSobolev
open HalfSpaceSymmetricWeakFiniteJet HalfSpaceLocalWeakSmooth

set_option autoImplicit false

/-- Arbitrarily deep symmetric boundary jets imply one `C∞` representative
up to the physical seam. -/
theorem contDiffOn_infty_of_symmetric_upper_weak_jets
    (f : CoordinatePlane → ℝ)
    (V : ℕ → Set CoordinatePlane)
    (data : ∀ n, SymmetricUpperWeakFiniteJet (2 * (n + 1)) (V n))
    (hroot : ∀ n, (data n).slot 0 0 = f)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : ∀ n, tsupport chi ∩ openUpperHalfPlane ⊆ V n)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
          (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ orderedJet (data n)
  have hjetroot (n : ℕ) : jet n [] = f := by
    change (data n).slot 0 ⟨0, by omega⟩ = f
    rw [← hroot n]
    congr 1
  exact contDiffOn_infty_of_local_upper_weak_jets f V jet hjetroot
    (fun n ↦ (data n).toLocal) chi hchi hchic hchiV
      hO psi hpsi hpsic hpsione r hr hfr

/-- The symmetric endpoint with the semantically natural local root
identity.  Equality on each working domain suffices because cutoff
localization replaces the order-zero representative away from the open
upper half-plane before invoking the reflection endpoint. -/
theorem contDiffOn_infty_of_symmetric_upper_weak_jets_eqOn
    (f : CoordinatePlane → ℝ)
    (V : ℕ → Set CoordinatePlane)
    (data : ∀ n, SymmetricUpperWeakFiniteJet (2 * (n + 1)) (V n))
    (hroot : ∀ n, Set.EqOn ((data n).slot 0 0) f (V n))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : ∀ n, tsupport chi ∩ openUpperHalfPlane ⊆ V n)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
          (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ orderedJet (data n)
  have hjetroot (n : ℕ) : Set.EqOn (jet n []) f (V n) := by
    intro x hx
    change (data n).slot 0 ⟨0, by omega⟩ x = f x
    exact hroot n hx
  exact contDiffOn_infty_of_local_upper_weak_jets_eqOn f V jet hjetroot
    (fun n ↦ (data n).toLocal) chi hchi hchic hchiV
      hO psi hpsi hpsic hpsione r hr hfr

end SteklovLean.HalfSpaceSymmetricWeakSmooth

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakSmooth.contDiffOn_infty_of_symmetric_upper_weak_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakSmooth.contDiffOn_infty_of_symmetric_upper_weak_jets

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakSmooth.contDiffOn_infty_of_symmetric_upper_weak_jets_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakSmooth.contDiffOn_infty_of_symmetric_upper_weak_jets_eqOn

end AxiomCheck
