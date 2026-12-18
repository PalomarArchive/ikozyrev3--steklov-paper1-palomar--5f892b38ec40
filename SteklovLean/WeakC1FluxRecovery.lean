module

public import SteklovLean.WeakC1Multiplier
public import SteklovLean.WeakNormalFluxRecovery

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace SteklovLean.WeakC1FluxRecovery
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Direction-parametric C¹ Leibniz rule for one flux row. -/
theorem rowWithDirections {U : Set E} (hU : IsOpen U) (w : Fin 2 → E)
    (a : Fin 2 → E → ℝ) (J H : Fin 2 → E → ℝ)
    (ha : ∀ j, ContDiffOn ℝ 1 (a j) U)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 μ (J j) (H j) (w 1) U) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ ∑ j : Fin 2, a j x * J j x)
      (fun x ↦ ∑ j : Fin 2,
        (a j x * H j x + J j x * fderiv ℝ (a j) x (w 1))) (w 1) U := by
  exact HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ
    (fun j ↦ WeakC1Multiplier.mul_contDiffOn (hJ j) hU (ha j))

/-- Direction-parametric recovery of the first flux row from a two-direction
divergence equation. -/
theorem normalWithDirections {U : Set E} (hU : IsOpen U) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) (J H : Fin 2 → E → ℝ)
    (R : E → ℝ) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 μ (J j) (H j) (w 1) U)
    (hR : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp R 2 (μ.restrict K))
    (he : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2,
        (∑ j : Fin 2, a i j x * J j x) * fderiv ℝ φ x (w i) ∂μ) =
          ∫ x, R x * φ x ∂μ) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ ∑ j : Fin 2, a 0 j x * J j x)
      (fun x ↦ -R x - ∑ j : Fin 2,
        (a 1 j x * H j x + J j x * fderiv ℝ (a 1 j) x (w 1))) (w 0) U := by
  have hrow (i : Fin 2) := rowWithDirections hU w (a i) J H (ha i) hJ
  exact WeakNormalFluxRecovery.recoverWithDirections μ w
    (fun i x ↦ ∑ j : Fin 2, a i j x * J j x) R _
    (fun K hK hKU i ↦ ((hrow i).2 K hK hKU).1) hR (hrow 1) he

/-- Differentiate an actual coefficient-weighted flux row with C1 coefficients
on the open test domain. No smooth coefficient replacement is used. -/
theorem row {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → CoordinatePlane → ℝ) (J H : Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ j, ContDiffOn ℝ 1 (a j) U)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U) :
    HasWeakLineDerivAtOnLocallyL2 volume (fun x ↦ ∑ j : Fin 2, a j x*J j x)
      (fun x ↦ ∑ j : Fin 2, (a j x*H j x+J j x*fderiv ℝ (a j) x (coordinateAxis 1)))
      (coordinateAxis 1) U := by
  exact HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ
    (fun j ↦ WeakC1Multiplier.mul_contDiffOn (hJ j) hU (ha j))

/-- Combine the C1 flux Leibniz rule with the divergence equation. The normal
flux derivative is derived from original first readings and their tangent derivatives. -/
theorem normal {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (J H : Fin 2 → CoordinatePlane → ℝ)
    (R : CoordinatePlane → ℝ) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U)
    (hR : ∀ K : Set CoordinatePlane, IsCompact K → K ⊆ U → MemLp R 2 (volume.restrict K))
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x*J j x)*fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x*φ x) :
    HasWeakLineDerivAtOnLocallyL2 volume (fun x ↦ ∑ j : Fin 2, a 0 j x*J j x)
      (fun x ↦ -R x-∑ j : Fin 2, (a 1 j x*H j x+J j x*fderiv ℝ (a 1 j) x (coordinateAxis 1)))
      (coordinateAxis 0) U := by
  have hrow (i : Fin 2) := row hU (a i) J H (ha i) hJ
  exact WeakNormalFluxRecovery.recover volume (fun i x ↦ ∑ j : Fin 2, a i j x*J j x) R _
    (fun K hK hKU i ↦ ((hrow i).2 K hK hKU).1) hR (hrow 1) he

end SteklovLean.WeakC1FluxRecovery

/-- info: 'SteklovLean.WeakC1FluxRecovery.rowWithDirections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1FluxRecovery.rowWithDirections

/-- info: 'SteklovLean.WeakC1FluxRecovery.normalWithDirections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1FluxRecovery.normalWithDirections

/-- info: 'SteklovLean.WeakC1FluxRecovery.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1FluxRecovery.row

/-- info: 'SteklovLean.WeakC1FluxRecovery.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1FluxRecovery.normal
