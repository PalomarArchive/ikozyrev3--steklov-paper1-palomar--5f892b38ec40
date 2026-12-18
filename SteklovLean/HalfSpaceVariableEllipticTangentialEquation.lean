module

public import SteklovLean.HalfSpaceC1FluxGreen
public import SteklovLean.HalfSpaceFluxFirstApproximation
public import SteklovLean.HalfSpaceTangentialDifferentiatedEquation
public import SteklovLean.VariableEllipticDifferentiatedWeakEquation

@[expose] public section

/-!
# Principal-flux equation for a tangential derivative on a half-plane

Tangential differentiation first gives the derivative of the *full* variable
flux.  The coefficient-derivative part is then integrated by parts with the
already available half-space Green formula.  Thus the equation used by the
boundary energy estimate has principal flux `a ∇(∂₁u)` and an honest `L²`
source; no third derivative of `u` occurs.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceVariableEllipticTangentialEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox
open HalfSpaceBoundaryLimits
open HalfSpaceFluxFirstApproximation HalfSpaceTangentialDifferentiatedEquation
open VariableEllipticWeakDivergence
open VariableEllipticDifferentiatedWeakEquation

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  {ρ : CoordinatePlane → ℝ} {dρ : Fin 2 → CoordinatePlane → ℝ}

/-- A principal flux formed from any Hessian column of an `InteriorApprox` is
genuine half-space `L²` data. -/
theorem principalFlux_memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) (k i : Fin 2) :
    MemLp (flux a (fun j ↦ h j k) i) 2 ν := by
  let b := coefficientDirectionalDerivative (coordinateAxis k) a
  have hbc : ∀ p q, HasCompactSupport (b p q) :=
    coefficientDirectionalDerivative_hasCompactSupport (coordinateAxis k) a hac
  have hbs : ∀ p q, ContDiff ℝ ∞ (b p q) :=
    coefficientDirectionalDerivative_contDiff (coordinateAxis k) a has
  have hd := (fluxApprox base a hac has i).first_memLp k
  have hc := (fluxApprox base b hbc hbs i).value_memLp
  have hs := hd.sub hc
  convert hs using 1
  ext x
  simp only [fluxDirectionalDerivative, flux, b, coefficientDirectionalDerivative,
    Fin.sum_univ_two, Pi.sub_apply]
  ring

/-- The lower-order source produced by tangential differentiation is actual
half-space `L²` data. -/
theorem differentiatedSource_memLp_upper
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (loadData : Approx ρ dρ) (k : Fin 2) :
    MemLp (differentiatedSource coordinateAxis (coordinateAxis k)
      a g h (dρ k)) 2 ν := by
  let b := coefficientDirectionalDerivative (coordinateAxis k) a
  have hbc : ∀ p q, HasCompactSupport (b p q) :=
    coefficientDirectionalDerivative_hasCompactSupport (coordinateAxis k) a hac
  have hbs : ∀ p q, ContDiff ℝ ∞ (b p q) :=
    coefficientDirectionalDerivative_contDiff (coordinateAxis k) a has
  have hd : ∀ i, MemLp
      (fluxDirectionalDerivative (coordinateAxis i) b g (fun j ↦ h j i) i) 2 ν :=
    fun i ↦ (fluxApprox base b hbc hbs i).first_memLp i
  have hs : MemLp (source coordinateAxis b g h) 2 ν := by
    have hsum := (memLp_finsetSum Finset.univ fun i _ ↦ hd i).neg
    convert hsum using 1
    ext x
    simp only [source, fluxDirectionalDerivative, Fin.sum_univ_two]
    rfl
  have hout := (loadData.first_memLp k).sub hs
  convert hout using 1
  ext x
  simp only [differentiatedSource, b, Pi.sub_apply]

/-- The differentiated half-space equation with only the principal Hessian
column in its flux.  Derivatives of the coefficient matrix are moved into
`differentiatedSource`, which is built solely from the old gradient, Hessian,
and differentiated load. -/
theorem equation
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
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
        differentiatedSource coordinateAxis (coordinateAxis 1) a g h (dρ 1) x * φ x := by
  let b := coefficientDirectionalDerivative (coordinateAxis 1) a
  have hbc : ∀ i j, HasCompactSupport (b i j) :=
    coefficientDirectionalDerivative_hasCompactSupport (coordinateAxis 1) a hac
  have hbs : ∀ i j, ContDiff ℝ ∞ (b i j) :=
    coefficientDirectionalDerivative_contDiff (coordinateAxis 1) a has
  let fluxData : ∀ i, Approx (flux a g i)
      (fun k ↦ fluxDirectionalDerivative (coordinateAxis k) a g
        (fun j ↦ h j k) i) := fun i ↦ fluxApprox base a hac has i
  let corrData : ∀ i, Approx (flux b g i)
      (fun k ↦ fluxDirectionalDerivative (coordinateAxis k) b g
        (fun j ↦ h j k) i) := fun i ↦ fluxApprox base b hbc hbs i
  have hfull := HalfSpaceTangentialDifferentiatedEquation.equation
    fluxData loadData U horig
    φ hφ hφc hzero hsupport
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
      MemLp (flux a (fun j ↦ h j 1) i) 2 ν := by
    have hd := (fluxData i).first_memLp 1
    have hc := hcorrFluxLp i
    have hs := hd.sub hc
    convert hs using 1
    ext x
    simp only [fluxDirectionalDerivative, flux, b, coefficientDirectionalDerivative,
      Fin.sum_univ_two, Pi.sub_apply]
    ring
  have hsourceLp : MemLp (source coordinateAxis b g h) 2 ν := by
    have hd : ∀ i, MemLp
        (fluxDirectionalDerivative (coordinateAxis i) b g (fun j ↦ h j i) i) 2 ν :=
      fun i ↦ (corrData i).first_memLp i
    have hs := (memLp_finsetSum Finset.univ fun i _ ↦ hd i).neg
    convert hs using 1
    ext x
    simp only [source, fluxDirectionalDerivative, Fin.sum_univ_two]
    rfl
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
  have hsourceInt : Integrable
      (fun x ↦ source coordinateAxis b g h x * φ x) ν :=
    hsourceLp.integrable_mul hφLp
  have hgreen := HalfSpaceC1FluxGreen.flux_green
    (toUpperGreenW22Data base)
    (A := b) (fun i j ↦
      ((coefficientDirectionalDerivative_contDiff (coordinateAxis 1) a has i j).of_le
        (by norm_num)).contDiffOn)
    (hφ.of_le (by norm_num)).contDiffOn hφc
  have hboundary :
      (∫ t, ∑ j : Fin 2,
        b 0 j (boundaryPoint t) *
          (toUpperGreenW22Data base).firstTrace j t *
            φ (boundaryPoint t)) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun t ↦ by simp [hzero t]
  rw [hboundary, neg_zero, zero_sub] at hgreen
  have hcorr :
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux b g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, source coordinateAxis b g h x * φ x := by
    calc
      _ = ∫ x in upperHalfPlane,
          ∑ i : Fin 2, ∑ j : Fin 2,
            b i j x * g j x * withinPartial φ i x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        apply Finset.sum_congr rfl
        intro i hi
        rw [withinPartial,
          (hφ.differentiable (by simp) x).fderivWithin
            (uniqueDiffOn_upper x hx)]
        simp only [flux, Fin.sum_univ_two]
        ring
      _ = -∫ x in upperHalfPlane, ∑ i : Fin 2, ∑ j : Fin 2,
          (b i j x * h j i x + withinPartial (b i j) i x * g j x) * φ x := hgreen
      _ = ∫ x in upperHalfPlane, source coordinateAxis b g h x * φ x := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        simp only [source, Fin.sum_univ_two]
        have hbderiv (i j : Fin 2) :
            withinPartial (b i j) i x =
              fderiv ℝ (b i j) x (coordinateAxis i) := by
          rw [withinPartial,
            ((coefficientDirectionalDerivative_contDiff (coordinateAxis 1) a has i j).differentiable
              (by simp) x).fderivWithin (uniqueDiffOn_upper x hx)]
        rw [hbderiv 0 0, hbderiv 0 1, hbderiv 1 0, hbderiv 1 1]
        ring
  have hdecomp :
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2,
            fluxDirectionalDerivative (coordinateAxis 1) a g (fun j ↦ h j 1) i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
            fderiv ℝ φ x (coordinateAxis i)) +
        ∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux b g i x * fderiv ℝ φ x (coordinateAxis i) := by
    rw [← integral_add hmainInt hcorrInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [fluxDirectionalDerivative, flux, b, coefficientDirectionalDerivative,
        Fin.sum_univ_two]
      ring
  rw [hdecomp, hcorr] at hfull
  have hrhs :
      (∫ x in upperHalfPlane,
          differentiatedSource coordinateAxis (coordinateAxis 1) a g h (dρ 1) x * φ x) =
        (∫ x in upperHalfPlane, dρ 1 x * φ x) -
          ∫ x in upperHalfPlane, source coordinateAxis b g h x * φ x := by
    rw [← integral_sub hloadInt hsourceInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [differentiatedSource, b]
      ring
  rw [hrhs]
  linarith

end SteklovLean.HalfSpaceVariableEllipticTangentialEquation

/-- info: 'SteklovLean.HalfSpaceVariableEllipticTangentialEquation.principalFlux_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticTangentialEquation.principalFlux_memLp

/-- info: 'SteklovLean.HalfSpaceVariableEllipticTangentialEquation.differentiatedSource_memLp_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticTangentialEquation.differentiatedSource_memLp_upper

/-- info: 'SteklovLean.HalfSpaceVariableEllipticTangentialEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceVariableEllipticTangentialEquation.equation
