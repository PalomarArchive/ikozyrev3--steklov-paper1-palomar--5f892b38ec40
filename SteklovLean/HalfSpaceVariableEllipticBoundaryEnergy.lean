module

public import SteklovLean.HalfSpaceTangentialDerivativeUniformEnergy
public import SteklovLean.HalfSpaceVariableEllipticEnergyComparison

@[expose] public section

/-!
# Boundary energy from literal variable-coefficient bounds

This is the coefficient-level interface for one tangential boundary bootstrap.
It turns ellipticity and two matrix bounds into the pointwise comparison and
then invokes the principal-flux differentiated equation and energy cycle.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation
open VariableEllipticWeakDivergence
open HalfSpaceVariableEllipticEnergyComparison
open HalfSpaceTangentialDerivativeUniformEnergy

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Complete tangential boundary energy estimate from literal coefficient
bounds.  No differentiated full-flux comparison is an input. -/
theorem uniform_of_coefficient_bounds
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
    (δ₀ κ A B : ℝ) (hδ₀ : 0 < δ₀) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hell : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η →
        κ * (∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2,
            difference (h 1 i) s x * a i j (tangentShift s x) *
              difference (h 1 j) s x)
    (haB : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η → (∑ i : Fin 2, ∑ j : Fin 2,
        (a i j (tangentShift s x)) ^ 2) ≤ A)
    (hbB : ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
      ∀ᵐ x ∂ν, x ∈ tsupport η → (∑ i : Fin 2, ∑ j : Fin 2,
        (difference (a i j) s x) ^ 2) ≤ B) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2) ν ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2 ∂ν) ≤ N := by
  apply uniform_of_within_variable_equation base hvalue hK hz η hη hηc U hU hηU
    D hD hηsq hηderiv a hac has ρ dρ loadData horig
    δ₀ κ ((2 + κ) * B) ((2 * A + κ) * 4) hδ₀ hκ (by positivity)
  intro s hs
  have hsymm : ∀ᵐ x ∂ν, ∀ j, h 1 j x = h j 1 x := by
    have hm := HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data base) 1 0
    filter_upwards [hm] with x hx
    intro j
    fin_cases j
    · exact hx
    · rfl
  have hsymmShift :=
    (tangentShift_upper_measurePreserving s).quasiMeasurePreserving.ae hsymm
  filter_upwards [hell s hs, haB s hs, hbB s hs, hsymm, hsymmShift]
    with x hxell hxa hxb hxs hxss
  by_cases ht : x ∈ tsupport η
  · have hflux (i : Fin 2) :
        difference (flux a (fun j ↦ h 1 j) i) s x =
          difference (flux a (fun j ↦ h j 1) i) s x := by
      simp only [difference, flux, Fin.sum_univ_two]
      rw [hxs 0, hxs 1, hxss 0, hxss 1]
    have hc := comparison η (hη.of_le (by norm_num)) a (fun i ↦ h 1 i) (g 1)
      κ A B D s hκ hA x (hηsq x) (hxell ht) (hxa ht) (hxb ht) (hηderiv x)
    simpa only [hflux] using hc
  · have hz := image_eq_zero_of_notMem_tsupport ht
    simp only [CutoffSourceAbsorption.derivative_square η
      (hη.differentiable (by norm_num)), hz, zero_pow (by decide : 2 ≠ 0),
      zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    positivity

end SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy

/-- info: 'SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy.uniform_of_coefficient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy.uniform_of_coefficient_bounds
