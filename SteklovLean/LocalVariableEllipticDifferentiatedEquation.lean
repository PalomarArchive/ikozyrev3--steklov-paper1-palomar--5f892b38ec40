module

public import SteklovLean.WeakC1Multiplier
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# Differentiating a local divergence equation in an interior direction

Tests are compactly supported in an open set.  Consequently every coordinate
direction, including the boundary-normal direction, can be used without a
boundary term.  Coefficients need only be `C²` on that open set and all field
integrability is compact-local.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology

namespace SteklovLean.LocalVariableEllipticDifferentiatedEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open WeakDeriv EuclideanClosable VariableEllipticWeakDivergence

set_option autoImplicit false

/-- Coordinate derivative of a local coefficient matrix. -/
def coefficientDerivative (k : Fin 2)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j x ↦ fderiv ℝ (a i j) x (coordinateAxis k)

/-- Lower-order flux produced by differentiating the coefficients. -/
def correctionFlux (k : Fin 2)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (G : Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → CoordinatePlane → ℝ :=
  fun i x ↦ ∑ j : Fin 2, coefficientDerivative k a i j x * G j x

/-- Divergence of the coefficient-derivative correction.  This is the source
in the equation for the `k`-th first derivative of the unknown. -/
def source (k : Fin 2)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (G : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    CoordinatePlane → ℝ :=
  fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
    (coefficientDerivative k a i j x * H j i x +
      G j x * fderiv ℝ (coefficientDerivative k a i j) x (coordinateAxis i))

private theorem fderiv_direction_comm
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : CoordinatePlane) (i k : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (coordinateAxis k)) x (coordinateAxis i) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (coordinateAxis i)) x (coordinateAxis k) := by
  have hflip (u t : CoordinatePlane) :
      fderiv ℝ (fun y ↦ fderiv ℝ φ y u) x t =
        fderiv ℝ (fderiv ℝ φ) x t u := by
    have hc : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have hu : DifferentiableAt ℝ (fun _ : CoordinatePlane ↦ u) x :=
      differentiableAt_const _
    have happly := fderiv_clm_apply (c := fderiv ℝ φ)
      (u := fun _ : CoordinatePlane ↦ u) hc hu
    have happly_t := congrArg (fun L ↦ L t) happly
    calc
      fderiv ℝ (fun y ↦ fderiv ℝ φ y u) x t =
          (fderiv ℝ φ x ∘SL fderiv ℝ (fun _ : CoordinatePlane ↦ u) x +
            (fderiv ℝ (fderiv ℝ φ) x).flip u) t := happly_t
      _ = fderiv ℝ (fderiv ℝ φ) x t u := by
        rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
          ContinuousLinearMap.comp_zero, zero_apply, zero_add,
          ContinuousLinearMap.flip_apply]
  rw [hflip (coordinateAxis k) (coordinateAxis i),
    hflip (coordinateAxis i) (coordinateAxis k)]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (coordinateAxis i) (coordinateAxis k)

/-- The differentiated source is compact-locally `L²`, and the corresponding
Hessian column satisfies the exact local weak equation. -/
theorem equation
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (k : Fin 2)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (G : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (hweak : ∀ j i, HasWeakLineDerivAtOnLocallyL2 volume
      (G j) (H j i) (coordinateAxis i) U)
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x,
        flux a G i x * fderiv ℝ φ x (coordinateAxis i)) = 0) :
    (∀ K : Set CoordinatePlane, IsCompact K → K ⊆ U →
      MemLp (source k a G H) 2 (volume.restrict K)) ∧
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x,
        flux a (fun j ↦ H j k) i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, source k a G H x * φ x := by
  have hda (i j : Fin 2) :
      ContDiffOn ℝ 1 (coefficientDerivative k a i j) U := by
    exact ((ha i j).fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply
      contDiffOn_const
  have hflux (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (flux a G i)
      (fun x ↦ ∑ j : Fin 2,
        (a i j x * H j k x + G j x * coefficientDerivative k a i j x))
      (coordinateAxis k) U := by
    have ht (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn
      (hweak j k) hU ((ha i j).of_le (by norm_num))
    have hs := HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ ht
    convert hs using 1 <;>
      ext x <;> simp only [flux, coefficientDerivative, Fin.sum_univ_two]
  have hcorr (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (correctionFlux k a G i)
      (fun x ↦ ∑ j : Fin 2,
        (coefficientDerivative k a i j x * H j i x +
          G j x * fderiv ℝ (coefficientDerivative k a i j) x
            (coordinateAxis i)))
      (coordinateAxis i) U := by
    have ht (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn
      (hweak j i) hU (hda i j)
    have hs := HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ ht
    convert hs using 1 <;>
      ext x <;> simp only [correctionFlux, Fin.sum_univ_two]
  constructor
  · intro K hK hKU
    have h0 := ((hcorr 0).2 K hK hKU).2
    have h1 := ((hcorr 1).2 K hK hKU).2
    convert h0.add h1 using 1
    ext x
    simp only [source, Fin.sum_univ_two, Pi.add_apply]
  intro φ hφ hφc hφU
  let dm : CoordinatePlane → ℝ :=
    fun x ↦ fderiv ℝ φ x (coordinateAxis k)
  have hdm : ContDiff ℝ ∞ dm := contDiff_fderiv_apply hφ (coordinateAxis k)
  have hdmc : HasCompactSupport dm :=
    hφc.fderiv_apply (𝕜 := ℝ) (coordinateAxis k)
  have hdmU : tsupport dm ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (coordinateAxis k)).trans hφU
  have ho := horig dm hdm hdmc hdmU
  have hrow (i : Fin 2) := (hflux i).1
    (fun x ↦ fderiv ℝ φ x (coordinateAxis i))
    (contDiff_fderiv_apply hφ (coordinateAxis i))
    (hφc.fderiv_apply (𝕜 := ℝ) (coordinateAxis i))
    ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)).trans hφU)
  have hcomm (i : Fin 2) :
      (∫ x, flux a G i x * fderiv ℝ dm x (coordinateAxis i)) =
        ∫ x, flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (coordinateAxis i)) x
            (coordinateAxis k) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      dsimp only [dm]
      rw [fderiv_direction_comm hφ x i k]
  have hpzero : (∑ i : Fin 2, ∫ x,
      (∑ j : Fin 2,
        (a i j x * H j k x + G j x * coefficientDerivative k a i j x)) *
          fderiv ℝ φ x (coordinateAxis i)) = 0 := by
    have hs : (∑ i : Fin 2, ∫ x, flux a G i x *
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (coordinateAxis i)) x
          (coordinateAxis k)) =
        -(∑ i : Fin 2, ∫ x,
          (∑ j : Fin 2,
            (a i j x * H j k x + G j x * coefficientDerivative k a i j x)) *
              fderiv ℝ φ x (coordinateAxis i)) := by
      calc
        _ = ∑ i : Fin 2, -(∫ x,
            (∑ j : Fin 2,
              (a i j x * H j k x + G j x * coefficientDerivative k a i j x)) *
                fderiv ℝ φ x (coordinateAxis i)) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = _ := by rw [Finset.sum_neg_distrib]
    rw [← Finset.sum_congr rfl (fun i _ ↦ hcomm i)] at hs
    rw [ho] at hs
    linarith
  have hcgreen (i : Fin 2) := (hcorr i).1 φ hφ hφc hφU
  have hcint (i : Fin 2) : Integrable
      (fun x ↦ (∑ j : Fin 2,
        (coefficientDerivative k a i j x * H j i x +
          G j x * fderiv ℝ (coefficientDerivative k a i j) x
            (coordinateAxis i))) * φ x) :=
    integrable_mul_test_of_memLp_restrict
      ((hcorr i).2 (tsupport φ) hφc hφU).2 hφ.continuous hφc Subset.rfl
  have hcsum : (∑ i : Fin 2, ∫ x,
      correctionFlux k a G i x * fderiv ℝ φ x (coordinateAxis i)) =
      -(∫ x, source k a G H x * φ x) := by
    simp only [Fin.sum_univ_two, source]
    rw [hcgreen 0, hcgreen 1, ← neg_add, ← integral_add (hcint 0) (hcint 1)]
    apply congrArg Neg.neg
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [Fin.sum_univ_two]
      ring
  have hmainLp (i : Fin 2) : MemLp (flux a (fun j ↦ H j k) i) 2
      (volume.restrict (tsupport φ)) := by
    have hs := ((hflux i).2 (tsupport φ) hφc hφU).2.sub
      ((hcorr i).2 (tsupport φ) hφc hφU).1
    convert hs using 1
    ext x
    simp only [flux, correctionFlux, coefficientDerivative, Fin.sum_univ_two,
      Pi.sub_apply]
    ring
  have hmainInt (i : Fin 2) : Integrable
      (fun x ↦ flux a (fun j ↦ H j k) i x *
        fderiv ℝ φ x (coordinateAxis i)) :=
    integrable_mul_fderiv_test_of_memLp_restrict (coordinateAxis i)
      (hmainLp i) hφ hφc Subset.rfl
  have hcorrInt (i : Fin 2) : Integrable
      (fun x ↦ correctionFlux k a G i x *
        fderiv ℝ φ x (coordinateAxis i)) :=
    integrable_mul_fderiv_test_of_memLp_restrict (coordinateAxis i)
      ((hcorr i).2 (tsupport φ) hφc hφU).1 hφ hφc Subset.rfl
  have hrowDecomp (i : Fin 2) :
      (∫ x, (∑ j : Fin 2,
        (a i j x * H j k x + G j x * coefficientDerivative k a i j x)) *
          fderiv ℝ φ x (coordinateAxis i)) =
      (∫ x, flux a (fun j ↦ H j k) i x *
          fderiv ℝ φ x (coordinateAxis i)) +
        ∫ x, correctionFlux k a G i x *
          fderiv ℝ φ x (coordinateAxis i) := by
    rw [← integral_add (hmainInt i) (hcorrInt i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [flux, correctionFlux, coefficientDerivative, Fin.sum_univ_two]
      ring
  have hdecomp : (∑ i : Fin 2, ∫ x,
      (∑ j : Fin 2,
        (a i j x * H j k x + G j x * coefficientDerivative k a i j x)) *
          fderiv ℝ φ x (coordinateAxis i)) =
      (∑ i : Fin 2, ∫ x,
        flux a (fun j ↦ H j k) i x * fderiv ℝ φ x (coordinateAxis i)) +
      ∑ i : Fin 2, ∫ x,
        correctionFlux k a G i x * fderiv ℝ φ x (coordinateAxis i) := by
    calc
      _ = ((∫ x, flux a (fun j ↦ H j k) 0 x *
              fderiv ℝ φ x (coordinateAxis 0)) +
            ∫ x, correctionFlux k a G 0 x *
              fderiv ℝ φ x (coordinateAxis 0)) +
          ((∫ x, flux a (fun j ↦ H j k) 1 x *
              fderiv ℝ φ x (coordinateAxis 1)) +
            ∫ x, correctionFlux k a G 1 x *
              fderiv ℝ φ x (coordinateAxis 1)) := by
        rw [Fin.sum_univ_two, hrowDecomp 0, hrowDecomp 1]
      _ = _ := by
        simp only [Fin.sum_univ_two]
        ring
  rw [hdecomp, hcsum] at hpzero
  linarith

end SteklovLean.LocalVariableEllipticDifferentiatedEquation

section AxiomCheck

/-- info: 'SteklovLean.LocalVariableEllipticDifferentiatedEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalVariableEllipticDifferentiatedEquation.equation

end AxiomCheck
