module

public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.HalfSpaceWithinFluxFirstApproximation
public import SteklovLean.HalfSpaceTangentialDifferentiatedEquation

@[expose] public section

/-!
# Tangential principal-flux equation with one-sided coefficients

The coefficient matrix is required to be smooth only on the closed physical
half-plane.  Tangential differentiation uses `withinPartial`; the coefficient
correction is integrated by parts with the one-sided Green formula and moved
into an actual `L²` source.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox HalfSpaceBoundaryLimits
open HalfSpaceWithinApprox HalfSpaceC1FluxGreen
open HalfSpaceTangentialDifferentiatedEquation
open HalfSpaceWithinFluxFirstApproximation
open VariableEllipticWeakDivergence

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  {ρ : CoordinatePlane → ℝ} {dρ : Fin 2 → CoordinatePlane → ℝ}

/-- Tangential derivative of the coefficient, taken within the physical
closed half-plane. -/
def tangentialCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j ↦ withinPartial (a i j) 1

/-- Divergence source of the coefficient-derivative correction flux. -/
def correctionSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  -∑ i : Fin 2, ∑ j : Fin 2,
    (tangentialCoefficient a i j x * h j i x +
      withinPartial (tangentialCoefficient a i j) i x * g j x)

/-- Source after removing the coefficient-derivative correction from the
full tangentially differentiated flux. -/
def differentiatedSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (R : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  R x - correctionSource a g h x

private theorem tangentialCoefficient_hasCompactSupport
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) :
    ∀ i j, HasCompactSupport (tangentialCoefficient a i j) := by
  intro i j
  exact hasCompactSupport_withinPartial (hac i j) 1

private theorem tangentialCoefficient_contDiffOn
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) :
    ∀ i j, ContDiffOn ℝ ∞ (tangentialCoefficient a i j) upperHalfPlane := by
  intro i j
  exact ((has i j).fderivWithin uniqueDiffOn_upper (by simp)).clm_apply
    contDiffOn_const

/-- The principal Hessian-column flux is genuine half-plane `L²` data. -/
theorem principalFlux_memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) (i : Fin 2) :
    MemLp (flux a (fun j ↦ h j 1) i) 2 ν := by
  let b := tangentialCoefficient a
  have hbc := tangentialCoefficient_hasCompactSupport a hac
  have hbs := tangentialCoefficient_contDiffOn a has
  have hd := (HalfSpaceWithinFluxFirstApproximation.fluxApprox
    base a hac has i).first_memLp 1
  have hc := (HalfSpaceWithinFluxFirstApproximation.fluxApprox
    base b hbc hbs i).value_memLp
  have hs := hd.sub hc
  convert hs using 1
  ext x
  simp only [withinFluxDerivative, flux, b, tangentialCoefficient,
    Fin.sum_univ_two, Pi.sub_apply]
  ring

/-- The correction divergence represented by the old gradient and Hessian is
actual half-plane `L²` data. -/
theorem correctionSource_memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) :
    MemLp (correctionSource a g h) 2 ν := by
  let b := tangentialCoefficient a
  have hbc := tangentialCoefficient_hasCompactSupport a hac
  have hbs := tangentialCoefficient_contDiffOn a has
  have hd : ∀ i, MemLp
      (withinFluxDerivative b g (fun j ↦ h j i) i i) 2 ν :=
    fun i ↦ (HalfSpaceWithinFluxFirstApproximation.fluxApprox
      base b hbc hbs i).first_memLp i
  have hs := (memLp_finsetSum Finset.univ fun i _ ↦ hd i).neg
  convert hs using 1
  ext x
  simp only [correctionSource, withinFluxDerivative, b,
    tangentialCoefficient, Fin.sum_univ_two]
  rfl

/-- The final principal-flux source is genuine half-plane `L²`. -/
theorem differentiatedSource_memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (loadData : Approx ρ dρ) :
    MemLp (differentiatedSource a g h (dρ 1)) 2 ν := by
  exact (loadData.first_memLp 1).sub (correctionSource_memLp base a hac has)

/-- Tangential differentiation of the original equation, normalized so that
only `a ∇(∂₁u)` remains in the flux. -/
theorem equation
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (loadData : Approx ρ dρ)
    (U : Set CoordinatePlane)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a g i x * fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hzero : ∀ t, φ (boundaryPoint t) = 0)
    (hsupport : tsupport φ ∩ upperHalfPlane ⊆ U) :
    (∫ x in upperHalfPlane,
        ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
          fderiv ℝ φ x (coordinateAxis i)) =
      ∫ x in upperHalfPlane,
        differentiatedSource a g h (dρ 1) x * φ x := by
  let b := tangentialCoefficient a
  have hbc := tangentialCoefficient_hasCompactSupport a hac
  have hbs := tangentialCoefficient_contDiffOn a has
  let fluxData : ∀ i, Approx (flux a g i)
      (fun k ↦ withinFluxDerivative a g (fun j ↦ h j k) k i) :=
    fun i ↦ HalfSpaceWithinFluxFirstApproximation.fluxApprox base a hac has i
  let corrData : ∀ i, Approx (flux b g i)
      (fun k ↦ withinFluxDerivative b g (fun j ↦ h j k) k i) :=
    fun i ↦ HalfSpaceWithinFluxFirstApproximation.fluxApprox base b hbc hbs i
  have hfull := HalfSpaceTangentialDifferentiatedEquation.equation
    fluxData loadData U horig φ hφ hφc hzero hsupport
  have hφLp : MemLp φ 2 ν :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hφdLp (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2 ν :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))).restrict _
  have hcorrFluxLp (i : Fin 2) : MemLp (flux b g i) 2 ν :=
    (corrData i).value_memLp
  have hmainFluxLp (i : Fin 2) :
      MemLp (flux a (fun j ↦ h j 1) i) 2 ν :=
    principalFlux_memLp base a hac has i
  have hsourceLp : MemLp (correctionSource a g h) 2 ν :=
    correctionSource_memLp base a hac has
  have hmainInt : Integrable
      (fun x ↦ ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
        fderiv ℝ φ x (coordinateAxis i)) ν :=
    integrable_finsetSum _ fun i _ ↦ (hmainFluxLp i).integrable_mul (hφdLp i)
  have hcorrInt : Integrable
      (fun x ↦ ∑ i : Fin 2, flux b g i x *
        fderiv ℝ φ x (coordinateAxis i)) ν :=
    integrable_finsetSum _ fun i _ ↦ (hcorrFluxLp i).integrable_mul (hφdLp i)
  have hloadInt : Integrable (fun x ↦ dρ 1 x * φ x) ν :=
    (loadData.first_memLp 1).integrable_mul hφLp
  have hsourceInt : Integrable (fun x ↦ correctionSource a g h x * φ x) ν :=
    hsourceLp.integrable_mul hφLp
  have hgreen := HalfSpaceC1FluxGreen.flux_green
    (toUpperGreenW22Data base) (A := b)
      (fun i j ↦ (hbs i j).of_le (by norm_num))
      (hφ.of_le (by norm_num)).contDiffOn hφc
  have hboundary :
      (∫ t, ∑ j : Fin 2, b 0 j (boundaryPoint t) *
        (toUpperGreenW22Data base).firstTrace j t * φ (boundaryPoint t)) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun t ↦ by simp [hzero t]
  rw [hboundary, neg_zero, zero_sub] at hgreen
  have hcorr :
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux b g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, correctionSource a g h x * φ x := by
    calc
      _ = ∫ x in upperHalfPlane,
          ∑ i : Fin 2, ∑ j : Fin 2,
            b i j x * g j x * withinPartial φ i x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        apply Finset.sum_congr rfl
        intro i _
        rw [withinPartial,
          (hφ.differentiable (by simp) x).fderivWithin (uniqueDiffOn_upper x hx)]
        simp only [flux, Fin.sum_univ_two]
        ring
      _ = -∫ x in upperHalfPlane, ∑ i : Fin 2, ∑ j : Fin 2,
          (b i j x * h j i x + withinPartial (b i j) i x * g j x) * φ x := hgreen
      _ = ∫ x in upperHalfPlane, correctionSource a g h x * φ x := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          simp only [correctionSource, b, Fin.sum_univ_two]
          ring
  have hdecomp :
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, withinFluxDerivative a g (fun j ↦ h j 1) 1 i x *
            fderiv ℝ φ x (coordinateAxis i)) =
        (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
            fderiv ℝ φ x (coordinateAxis i)) +
        ∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux b g i x * fderiv ℝ φ x (coordinateAxis i) := by
    rw [← integral_add hmainInt hcorrInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [withinFluxDerivative, flux, b, tangentialCoefficient,
        Fin.sum_univ_two]
      ring
  rw [hdecomp, hcorr] at hfull
  have hrhs :
      (∫ x in upperHalfPlane,
          differentiatedSource a g h (dρ 1) x * φ x) =
        (∫ x in upperHalfPlane, dρ 1 x * φ x) -
          ∫ x in upperHalfPlane, correctionSource a g h x * φ x := by
    rw [← integral_sub hloadInt hsourceInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [differentiatedSource]
      ring
  rw [hrhs]
  linarith

end SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation

/-- info: 'SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.principalFlux_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.principalFlux_memLp

/-- info: 'SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.correctionSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.correctionSource_memLp

/-- info: 'SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.differentiatedSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.differentiatedSource_memLp

/-- info: 'SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation.equation
