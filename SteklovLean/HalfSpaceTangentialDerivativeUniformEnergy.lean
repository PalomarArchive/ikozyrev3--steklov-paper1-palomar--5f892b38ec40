module

public import SteklovLean.HalfSpaceInteriorApproxFirstDerivative
public import SteklovLean.HalfSpaceInteriorApproxUniformEnergy
public import SteklovLean.HalfSpaceTangentialDifferentiatedEquation
public import SteklovLean.HalfSpaceVariableEllipticTangentialEquation
public import SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation

@[expose] public section

/-! # Boundary energy for the tangential derivative of H² data

This module specializes the generic first-order boundary energy cycle to the
tangential derivative of an `InteriorApprox`.  Its boundary-zero approximants
are constructed from the original zero Dirichlet trace, so no third weak
derivative is hidden in the hypotheses.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits HalfSpaceDirichletOddExtension
open HalfSpaceInteriorApproxFirstDerivative
open HalfSpaceInteriorApproxUniformEnergy
open HalfSpaceTangentialDifferentiatedEquation
open HalfSpaceVariableEllipticTangentialEquation
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- A localized weak equation for the tangential derivative, together with
the coefficient comparison, yields a uniform tangential difference estimate
for both entries of the corresponding Hessian row. -/
theorem uniform_of_tangential_weak_equation
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (P : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hP : ∀ i, MemLp (P i) 2 ν) (hR : MemLp R 2 ν)
    (hweak : ∀ φ : CoordinatePlane → ℝ,
      ContDiffOn ℝ 2 φ upperHalfPlane → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, P i x * withinPartial φ i x) =
        ∫ x in upperHalfPlane, R x * φ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ a : ℝ, ‖boundaryPoint a‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) a x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2, difference (P i) a x *
          ((η x) ^ 2 * difference (h 1 i) a x +
            fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
              difference (g 1) a x)) +
        B * (∑ i : Fin 2, (h 1 i x) ^ 2) +
          C * D * (difference (g 1) a x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) a x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) a x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨data, hboundary⟩ :=
    exists_tangential_boundary_zero_approx base hvalue hK hz
  exact uniform_of_weak_equation data hboundary η hη hηc U hU hηU
    D hD hηsq hηderiv P R hP hR hweak δ₀ κ B C hδ₀ hκ hC hcompare

/-- The complete first-order bootstrap from an original divergence-form
equation.  First-order approximations of its flux and load justify
tangential differentiation; the resulting differentiated equation then
drives the boundary energy cycle for the tangential Hessian row. -/
theorem uniform_of_flux_approximations
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (A : Fin 2 → CoordinatePlane → ℝ)
    (dA : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ρ : CoordinatePlane → ℝ) (dρ : Fin 2 → CoordinatePlane → ℝ)
    (fluxData : ∀ i, HalfSpaceWeakFirstApprox.Approx (A i) (dA i))
    (loadData : HalfSpaceWeakFirstApprox.Approx ρ dρ)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, A i x * fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ a : ℝ, ‖boundaryPoint a‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) a x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2, difference (dA i 1) a x *
          ((η x) ^ 2 * difference (h 1 i) a x +
            fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
              difference (g 1) a x)) +
        B * (∑ i : Fin 2, (h 1 i x) ^ 2) +
          C * D * (difference (g 1) a x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) a x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) a x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨data, hboundary⟩ :=
    exists_tangential_boundary_zero_approx base hvalue hK hz
  exact uniform_of_smooth_weak_equation data hboundary η hη hηc U hU hηU
    D hD hηsq hηderiv (fun i ↦ dA i 1) (dρ 1)
    (fun i ↦ (fluxData i).first_memLp 1) (loadData.first_memLp 1)
    (fun φ hφ hφc hzero hsupport ↦
      equation fluxData loadData U horig φ hφ hφc hzero hsupport)
    δ₀ κ B C hδ₀ hκ hC hcompare

/-- Boundary energy bootstrap for a variable elliptic equation in its
principal-flux form.  The tangential derivative of the coefficients is
absorbed into `differentiatedSource`; consequently the comparison premise is
needed only for `a ∇(∂₁u)`, rather than for the full differentiated flux. -/
theorem uniform_of_variable_equation
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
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
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (ρ : CoordinatePlane → ℝ) (dρ : Fin 2 → CoordinatePlane → ℝ)
    (loadData : HalfSpaceWeakFirstApprox.Approx ρ dρ)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a g i x * fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2,
          difference (flux a (fun j ↦ h j 1) i) s x *
            ((η x) ^ 2 * difference (h 1 i) s x +
              fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
                difference (g 1) s x)) +
        B * (∑ i : Fin 2, (h 1 i x) ^ 2) +
          C * D * (difference (g 1) s x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨data, hboundary⟩ :=
    exists_tangential_boundary_zero_approx base hvalue hK hz
  exact uniform_of_smooth_weak_equation data hboundary η hη hηc U hU hηU
    D hD hηsq hηderiv (fun i ↦ flux a (fun j ↦ h j 1) i)
    (differentiatedSource coordinateAxis (coordinateAxis 1) a g h (dρ 1))
    (fun i ↦ principalFlux_memLp base a hac has 1 i)
    (differentiatedSource_memLp_upper base a hac has loadData 1)
    (fun φ hφ hφc hzero hsupport ↦
      HalfSpaceVariableEllipticTangentialEquation.equation
        base a hac has loadData U horig φ hφ hφc hzero hsupport)
    δ₀ κ B C hδ₀ hκ hC hcompare

/-- The same complete boundary bootstrap with coefficient regularity required
only within the physical closed half-plane. -/
theorem uniform_of_within_variable_equation
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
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
          ∑ i : Fin 2, flux a g i x * fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    (δ₀ κ B C : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hcompare : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν,
        κ ^ 2 * ((η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ≤
        2 * κ * (∑ i : Fin 2,
          difference (flux a (fun j ↦ h j 1) i) s x *
            ((η x) ^ 2 * difference (h 1 i) s x +
              fderiv ℝ (fun y ↦ (η y) ^ 2) x (coordinateAxis i) *
                difference (g 1) s x)) +
        B * (∑ i : Fin 2, (h 1 i x) ^ 2) +
          C * D * (difference (g 1) s x) ^ 2) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2 ∂ν) ≤ N := by
  obtain ⟨data, hboundary⟩ :=
    exists_tangential_boundary_zero_approx base hvalue hK hz
  exact uniform_of_smooth_weak_equation data hboundary η hη hηc U hU hηU
    D hD hηsq hηderiv (fun i ↦ flux a (fun j ↦ h j 1) i)
    (HalfSpaceWithinVariableEllipticTangentialEquation.differentiatedSource
      a g h (dρ 1))
    (fun i ↦
      HalfSpaceWithinVariableEllipticTangentialEquation.principalFlux_memLp
        base a hac has i)
    (HalfSpaceWithinVariableEllipticTangentialEquation.differentiatedSource_memLp
      base a hac has loadData)
    (fun φ hφ hφc hzero hsupport ↦
      HalfSpaceWithinVariableEllipticTangentialEquation.equation
        base a hac has loadData U horig φ hφ hφc hzero hsupport)
    δ₀ κ B C hδ₀ hκ hC hcompare

end SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy

/-- info: 'SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_tangential_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_tangential_weak_equation

/-- info: 'SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_flux_approximations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_flux_approximations

/-- info: 'SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_variable_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_variable_equation

/-- info: 'SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_within_variable_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy.uniform_of_within_variable_equation
