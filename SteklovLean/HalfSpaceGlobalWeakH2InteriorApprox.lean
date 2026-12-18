module

public import SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy
public import SteklovLean.VariableEllipticWeakJetState

@[expose] public section

/-!
# From recursive weak H² states to the boundary approximation interface

The arbitrary-order elliptic recursion stores each differentiated scalar in
`GlobalWeakH2State`, whereas the one-sided boundary energy theorem consumes
an `InteriorApprox`.  Compact support of the scalar value is the only extra
datum needed by the existing inward-mollification constructor.  This file
provides the exact bridge and routes the coefficient-level boundary estimate
through it.

The zero boundary trace remains an explicit premise.  This is essential:
normal derivative components of a Dirichlet solution do not in general have
zero trace.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox

open WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceVariableEllipticBoundaryEnergy
open VariableEllipticWeakDivergence
open VariableEllipticWeakJetState
open WeakCompactLinearExpression

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- A compactly supported whole-plane weak `H²` state has the canonical
inward smooth approximation used by the boundary energy argument. -/
def toInteriorApprox
    (state : GlobalWeakH2State volume coordinateAxis)
    (hcompact : HasCompactSupport state.value) :
    InteriorApprox state.value state.gradient state.hessian :=
  interiorApprox state.value_memLp hcompact state.gradient_memLp
    state.hessian_memLp fun i j ↦
      ⟨(state.first i).toOn, (state.second i j).toOn⟩

/-- A state constructed by compactly localizing a finite weak jet satisfies
the support premise of `toInteriorApprox` automatically. -/
theorem ofCutoffJet_value_hasCompactSupport
    {U : Set CoordinatePlane} (ψ : CoordinatePlane → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2))
    (hjet : ∀ q atomDirections,
      atomDirections.length ≤ directions.length + 1 →
      HasWeakLineDerivAtOnLocallyL2 volume
        (jet atomDirections) (jet (q :: atomDirections))
        (coordinateAxis q) U) :
    HasCompactSupport
      (GlobalWeakH2State.ofCutoffJet volume coordinateAxis
        ψ hψ hψc hψU jet directions hjet).value := by
  exact (CompactLinearExpr.coefficientsLocalized_cutoffJetExpression
    ψ hψ hψc hψU coordinateAxis directions).eval_hasCompactSupport jet

/-- The recursive weak state therefore satisfies the complete scalar
tangential boundary estimate whenever its actual value trace is zero and its
localized equation has the literal coefficient bounds.  No approximation
sequence has to be carried through the recursion. -/
theorem uniform_of_global_state_coefficient_bounds
    (state : GlobalWeakH2State volume coordinateAxis)
    (hcompact : HasCompactSupport state.value)
    (hvalue : valueTrace (toInteriorApprox state hcompact) =ᵐ[volume]
      (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      HalfSpaceDirichletOddExtension.oddExtendValue (state.gradient 1) x = 0 ∧
        ∀ j, HalfSpaceDirichletOddExtension.oddExtendFirst
          (fun k ↦ state.hessian 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (ρ : CoordinatePlane → ℝ) (dρ : Fin 2 → CoordinatePlane → ℝ)
    (loadData : HalfSpaceWeakFirstApprox.Approx ρ dρ)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a state.gradient i x *
            fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    (δ₀ κ A B : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hell : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η →
        κ * (∑ i : Fin 2,
          (HalfSpaceDirichletDifference.difference
            (state.hessian 1 i) s x) ^ 2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2,
            HalfSpaceDirichletDifference.difference
                (state.hessian 1 i) s x *
              a i j (HalfSpaceTangentialTranslation.tangentShift s x) *
              HalfSpaceDirichletDifference.difference
                (state.hessian 1 j) s x)
    (haB : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η → (∑ i : Fin 2, ∑ j : Fin 2,
        (a i j (HalfSpaceTangentialTranslation.tangentShift s x)) ^ 2) ≤ A)
    (hbB : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η → (∑ i : Fin 2, ∑ j : Fin 2,
        (HalfSpaceDirichletDifference.difference (a i j) s x) ^ 2) ≤ B) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (HalfSpaceDirichletDifference.difference
            (state.hessian 1 i) s x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (HalfSpaceDirichletDifference.difference
            (state.hessian 1 i) s x) ^ 2 ∂ν) ≤ N := by
  exact uniform_of_coefficient_bounds
    (toInteriorApprox state hcompact) hvalue hK hz η hη hηc U hU hηU
      D hD hηsq hηderiv a hac has ρ dρ loadData horig
      δ₀ κ A B hδ₀ hκ hA hB hell haB hbB

end SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox

/-- info: 'SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.ofCutoffJet_value_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.ofCutoffJet_value_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.uniform_of_global_state_coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGlobalWeakH2InteriorApprox.uniform_of_global_state_coefficient_bounds

end AxiomCheck
