module

public import SteklovLean.VariableEllipticWeakDivergence
public import SteklovLean.WeakMixedDerivativeRecovery
public import SteklovLean.WeakC1Multiplier

@[expose] public section

/-!
# Differentiating a weak variable-coefficient divergence equation

The differentiated principal flux uses the already known Hessian.  Its source
contains only the weak derivative of the old source and lower-order products
of the gradient, Hessian, and smooth coefficient derivatives.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology ENNReal

namespace SteklovLean.VariableEllipticDifferentiatedWeakEquation

open WeakDeriv EuclideanClosable VariableEllipticWeakDivergence

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Real directional derivative of every coefficient. -/
def coefficientDirectionalDerivative (m : E)
    (a : Fin 2 → Fin 2 → E → ℝ) : Fin 2 → Fin 2 → E → ℝ :=
  fun i j x ↦ fderiv ℝ (a i j) x m

/-- The `L²` source in the equation for the directional derivative of the
unknown.  The sign follows `∑ ∫ Dᵢφ Aᵢ = ∫ φ ρ`. -/
def differentiatedSource (w : Fin 2 → E) (m : E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (R : E → ℝ) (x : E) : ℝ :=
  R x - source w (coefficientDirectionalDerivative m a) G H x

theorem coefficientDirectionalDerivative_hasCompactSupport
    (m : E) (a : Fin 2 → Fin 2 → E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) :
    ∀ i j, HasCompactSupport (coefficientDirectionalDerivative m a i j) := by
  intro i j
  exact (hac i j).fderiv_apply (𝕜 := ℝ) m

theorem coefficientDirectionalDerivative_contDiff
    (m : E) (a : Fin 2 → Fin 2 → E → ℝ)
    (has : ∀ i j, ContDiff ℝ ∞ (a i j)) :
    ∀ i j, ContDiff ℝ ∞ (coefficientDirectionalDerivative m a i j) := by
  intro i j
  exact contDiff_fderiv_apply (has i j) m

/-- The differentiated source is genuinely global `L²`. -/
theorem differentiatedSource_memLp
    (w : Fin 2 → E) (m : E) (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ) (R : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hR : MemLp R 2 μ) : MemLp (differentiatedSource w m a G H R) 2 μ := by
  apply hR.sub
  exact source_memLp w (coefficientDirectionalDerivative m a) G H
    (coefficientDirectionalDerivative_hasCompactSupport m a hac)
    (coefficientDirectionalDerivative_contDiff m a has) hG hH

/-- The Hessian column produced by differentiating every gradient component
in direction `w k` is also a genuine weak gradient of the single component
`G k`.  This is mixed weak-derivative commutation, proved from the common
underlying scalar rather than assumed as pointwise Hessian symmetry. -/
theorem mixedDerivative
    (w : Fin 2 → E) {f : E → ℝ}
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (hfirst : ∀ i, HasWeakLineDerivAt μ f (G i) (w i))
    (hsecond : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (k j : Fin 2) : HasWeakLineDerivAt μ (G k) (H j k) (w j) := by
  intro φ hφ hφc
  rw [WeakMixedDerivativeRecovery.curl μ (hfirst k).toOn (hfirst j).toOn
    φ hφ hφc (fun x _ ↦ Set.mem_univ x)]
  exact hsecond j k φ hφ hφc

private theorem fderiv_direction_comm
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y w) x v := by
  have hflip (u t : E) :
      fderiv ℝ (fun y ↦ fderiv ℝ φ y u) x t =
        fderiv ℝ (fderiv ℝ φ) x t u := by
    have hc : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have hu : DifferentiableAt ℝ (fun _ : E ↦ u) x := differentiableAt_const _
    have happly := fderiv_clm_apply (c := fderiv ℝ φ) (u := fun _ : E ↦ u) hc hu
    have happly_t := congrArg (fun L ↦ L t) happly
    calc
      fderiv ℝ (fun y ↦ fderiv ℝ φ y u) x t =
          (fderiv ℝ φ x ∘SL fderiv ℝ (fun _ : E ↦ u) x +
            (fderiv ℝ (fderiv ℝ φ) x).flip u) t := happly_t
      _ = fderiv ℝ (fderiv ℝ φ) x t u := by
        rw [ContinuousLinearMap.add_apply, fderiv_const_apply,
          ContinuousLinearMap.comp_zero, zero_apply, zero_add,
          ContinuousLinearMap.flip_apply]
  rw [hflip v w, hflip w v]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-- Fully local differentiation of a retained divergence equation.  The
coefficient is required to be `C²` only on the open equation domain, and all
integrability conclusions are compact-local there.  This is the arbitrary
direction-basis, nonzero-source form of the older coordinate theorem
`LocalVariableEllipticDifferentiatedEquation.equation`. -/
theorem equationOnLocallyL2_smooth
    {U : Set E} (hU : IsOpen U)
    (w : Fin 2 → E) (k : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (hweak : ∀ j i, HasWeakLineDerivAtOnLocallyL2 μ
      (G j) (H j i) (w i) U)
    (hρweak : HasWeakLineDerivAtOnLocallyL2 μ ρ R (w k) U)
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ) :
    (∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp (differentiatedSource w (w k) a G H R) 2 (μ.restrict K)) ∧
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  let b := coefficientDirectionalDerivative (w k) a
  let C : Fin 2 → E → ℝ := fun i ↦ flux b G i
  let D : Fin 2 → E → ℝ := fun i x ↦ ∑ j : Fin 2,
    (b i j x * H j i x + G j x * fderiv ℝ (b i j) x (w i))
  have hb (i j : Fin 2) : ContDiffOn ℝ 1 (b i j) U := by
    exact ((ha i j).fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply
      contDiffOn_const
  have hflux (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (flux a G i)
      (fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i)
      (w k) U := by
    have ht (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn
      (hweak j k) hU ((ha i j).of_le (by norm_num))
    have hs := HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ ht
    convert hs using 1 <;>
      ext x <;> simp only [flux, fluxDirectionalDerivative,
        coefficientDirectionalDerivative, b, Fin.sum_univ_two]
  have hcorr (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (C i) (D i) (w i) U := by
    have ht (j : Fin 2) := WeakC1Multiplier.mul_contDiffOn
      (hweak j i) hU (hb i j)
    have hs := HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ ht
    convert hs using 1 <;>
      ext x <;> simp only [C, D, flux, Fin.sum_univ_two]
  have hsourceLocal (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (source w b G H) 2 (μ.restrict K) := by
    have hsum := memLp_finsetSum Finset.univ fun i _ ↦
      ((hcorr i).2 K hK hKU).2
    have hneg := hsum.neg
    convert hneg using 1
    ext x
    simp only [source, D, b, Fin.sum_univ_two, Pi.neg_apply]
  constructor
  · intro K hK hKU
    have hm := ((hρweak.2 K hK hKU).2).sub (hsourceLocal K hK hKU)
    convert hm using 1
    ext x
    rfl
  intro φ hφ hφc hφU
  let dm : E → ℝ := fun x ↦ fderiv ℝ φ x (w k)
  have hdm : ContDiff ℝ ∞ dm := contDiff_fderiv_apply hφ (w k)
  have hdmc : HasCompactSupport dm := hφc.fderiv_apply (𝕜 := ℝ) (w k)
  have hdmU : tsupport dm ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (w k)).trans hφU
  have ho := horig dm hdm hdmc hdmU
  have hrow (i : Fin 2) := (hflux i).1
    (fun x ↦ fderiv ℝ φ x (w i))
    (contDiff_fderiv_apply hφ (w i))
    (hφc.fderiv_apply (𝕜 := ℝ) (w i))
    ((tsupport_fderiv_apply_subset ℝ (w i)).trans hφU)
  have hcomm (i : Fin 2) :
      (∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
        ∫ x, flux a G i x *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      change fderiv ℝ dm x (w i) * flux a G i x = _
      rw [show fderiv ℝ dm x (w i) =
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) from
          fderiv_direction_comm hφ x (w k) (w i)]
      ring
  have hfull :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * R x ∂μ := by
    have hleft :
        (∑ i : Fin 2, ∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
          -(∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G
              (fun j ↦ H j k) i x ∂μ) := by
      calc
        _ = ∑ i : Fin 2, -(∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G
              (fun j ↦ H j k) i x ∂μ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcomm i]
          simpa only [mul_comm] using hrow i
        _ = _ := by rw [Finset.sum_neg_distrib]
    have hright : (∫ x, dm x * ρ x ∂μ) = -(∫ x, φ x * R x ∂μ) := by
      calc
        _ = ∫ x, ρ x * fderiv ℝ φ x (w k) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
        _ = -(∫ x, R x * φ x ∂μ) := hρweak.1 φ hφ hφc hφU
        _ = -(∫ x, φ x * R x ∂μ) := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
    rw [hleft, hright] at ho
    linarith
  have hcorrEq :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * C i x ∂μ) =
        ∫ x, φ x * source w b G H x ∂μ := by
    have hi (i : Fin 2) := (hcorr i).1 φ hφ hφc hφU
    have hDint (i : Fin 2) : Integrable (fun x ↦ D i x * φ x) μ :=
      integrable_mul_test_of_memLp_restrict
        ((hcorr i).2 (tsupport φ) hφc hφU).2
          hφ.continuous hφc Subset.rfl
    have hsum :
        (∑ i : Fin 2, ∫ x, C i x * fderiv ℝ φ x (w i) ∂μ) =
          -(∑ i : Fin 2, ∫ x, D i x * φ x ∂μ) := by
      calc
        _ = ∑ i : Fin 2, -(∫ x, D i x * φ x ∂μ) :=
          Finset.sum_congr rfl fun i _ ↦ hi i
        _ = _ := by rw [Finset.sum_neg_distrib]
    calc
      _ = ∑ i : Fin 2, ∫ x, C i x * fderiv ℝ φ x (w i) ∂μ := by
        apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
      _ = -(∑ i : Fin 2, ∫ x, D i x * φ x ∂μ) := hsum
      _ = -(∫ x, ∑ i : Fin 2, D i x * φ x ∂μ) := by
        rw [integral_finsetSum Finset.univ (fun i _ ↦ hDint i)]
      _ = ∫ x, φ x * source w b G H x ∂μ := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          simp only [source, D, b, Fin.sum_univ_two]
          ring
  have hmainLp (i : Fin 2) : MemLp
      (flux a (fun j ↦ H j k) i) 2 (μ.restrict (tsupport φ)) := by
    have hs := ((hflux i).2 (tsupport φ) hφc hφU).2.sub
      ((hcorr i).2 (tsupport φ) hφc hφU).1
    convert hs using 1
    ext x
    simp only [fluxDirectionalDerivative, flux, C, b,
      coefficientDirectionalDerivative, Fin.sum_univ_two, Pi.sub_apply]
    ring
  have hmainInt (i : Fin 2) : Integrable
      (fun x ↦ fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x) μ := by
    have hi := integrable_mul_fderiv_test_of_memLp_restrict (w i)
      (hmainLp i) hφ hφc Subset.rfl
    simpa only [mul_comm] using hi
  have hcorrInt (i : Fin 2) : Integrable
      (fun x ↦ fderiv ℝ φ x (w i) * C i x) μ := by
    have hi := integrable_mul_fderiv_test_of_memLp_restrict (w i)
      ((hcorr i).2 (tsupport φ) hφc hφU).1 hφ hφc Subset.rfl
    simpa only [mul_comm] using hi
  have hdecomp :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) +
      ∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * C i x ∂μ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_add (hmainInt i) (hcorrInt i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [fluxDirectionalDerivative, flux, C, b,
        coefficientDirectionalDerivative, Fin.sum_univ_two]
      ring
  have hRL := (hρweak.2 (tsupport φ) hφc hφU).2
  have hsourceL := hsourceLocal (tsupport φ) hφc hφU
  have hRInt : Integrable (fun x ↦ φ x * R x) μ := by
    have hi := integrable_mul_test_of_memLp_restrict hRL hφ.continuous hφc Subset.rfl
    simpa only [mul_comm] using hi
  have hsourceInt : Integrable (fun x ↦ φ x * source w b G H x) μ := by
    have hi := integrable_mul_test_of_memLp_restrict hsourceL
      hφ.continuous hφc Subset.rfl
    simpa only [mul_comm] using hi
  have hrhs :
      (∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ) =
        (∫ x, φ x * R x ∂μ) - ∫ x, φ x * source w b G H x ∂μ := by
    rw [← integral_sub hRInt hsourceInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [differentiatedSource, b]
      ring
  rw [hdecomp, hcorrEq] at hfull
  rw [hrhs]
  linarith

/-- Smooth-test differentiated equation.  No derivative of the Hessian is an
assumption: differentiating the old flux uses only its already known weak
first derivative. -/
theorem equation
    (w : Fin 2 → E) (k : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hweak : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (_hρ : MemLp ρ 2 μ) (hR : MemLp R 2 μ)
    (hρweak : HasWeakLineDerivAt μ ρ R (w k))
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  let dm : E → ℝ := fun x ↦ fderiv ℝ φ x (w k)
  have hdm : ContDiff ℝ ∞ dm := contDiff_fderiv_apply hφ (w k)
  have hdmc : HasCompactSupport dm := hφc.fderiv_apply (𝕜 := ℝ) (w k)
  have ho := horig dm (hdm.of_le (by norm_num)) hdmc
  have hrow (i : Fin 2) :
      (∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
        -(∫ x, fderiv ℝ φ x (w i) *
          fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
    have hi := flux_hasWeakLineDerivAt (μ := μ) (w k) a G (fun j ↦ H j k)
      hac has hG (fun j ↦ hH j k) (fun j ↦ hweak j k) i
      (fun x ↦ fderiv ℝ φ x (w i))
      (contDiff_fderiv_apply hφ (w i))
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
    calc
      (∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
          ∫ x, flux a G i x *
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          change fderiv ℝ dm x (w i) * flux a G i x =
            flux a G i x *
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k)
          rw [show fderiv ℝ dm x (w i) =
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) from
              fderiv_direction_comm hφ x (w k) (w i)]
          ring
      _ = -(∫ x, fluxDirectionalDerivative (w k) a G
          (fun j ↦ H j k) i x * fderiv ℝ φ x (w i) ∂μ) := hi
      _ = -(∫ x, fderiv ℝ φ x (w i) *
          fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
  have hfull :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * R x ∂μ := by
    have hleft :
        (∑ i : Fin 2, ∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
          -(∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
      calc
        _ = ∑ i : Fin 2, -(∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = _ := by rw [Finset.sum_neg_distrib]
    have hright : (∫ x, dm x * ρ x ∂μ) = -(∫ x, φ x * R x ∂μ) := by
      calc
        (∫ x, dm x * ρ x ∂μ) = ∫ x, ρ x * fderiv ℝ φ x (w k) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
        _ = -(∫ x, R x * φ x ∂μ) := hρweak φ hφ hφc
        _ = -(∫ x, φ x * R x ∂μ) := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
    rw [hleft, hright] at ho
    linarith
  let b := coefficientDirectionalDerivative (w k) a
  have hb := VariableEllipticWeakDivergence.equation w b G H
    (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
    (coefficientDirectionalDerivative_contDiff (w k) a has) hG hH hweak φ hφ hφc
  have hdecomp :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) +
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux b G i x ∂μ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hdLp : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (μ := μ) (p := 2) (hφc.fderiv_apply (𝕜 := ℝ) (w i))
    have hmain := hdLp.integrable_mul
      (flux_memLp a (fun j ↦ H j k) hac has (fun j ↦ hH j k) i)
    have hcorr := hdLp.integrable_mul
      (flux_memLp b G
        (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
        (coefficientDirectionalDerivative_contDiff (w k) a has) hG i)
    have hmain' : Integrable (fun x ↦ fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x) μ := by
      exact hmain.congr (Eventually.of_forall fun _ ↦ rfl)
    have hcorr' : Integrable (fun x ↦ fderiv ℝ φ x (w i) * flux b G i x) μ := by
      exact hcorr.congr (Eventually.of_forall fun _ ↦ rfl)
    calc
      _ = ∫ x, (fderiv ℝ φ x (w i) * flux a (fun j ↦ H j k) i x +
          fderiv ℝ φ x (w i) * flux b G i x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          simp only [fluxDirectionalDerivative, flux, b, coefficientDirectionalDerivative,
            Fin.sum_univ_two]
          ring
      _ = _ := integral_add hmain' hcorr'
  have hsourceInt : Integrable (fun x ↦ φ x * source w b G H x) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc).integrable_mul
      (source_memLp w b G H
        (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
        (coefficientDirectionalDerivative_contDiff (w k) a has) hG hH)
  have hRInt : Integrable (fun x ↦ φ x * R x) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc).integrable_mul hR
  rw [hdecomp, hb] at hfull
  have hrhs :
      (∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ) =
        (∫ x, φ x * R x ∂μ) - ∫ x, φ x * source w b G H x ∂μ := by
    rw [← integral_sub hRInt hsourceInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [differentiatedSource, b]
      ring
  rw [hrhs]
  linarith

/-- Compatibility form of `equationOnLocallyL2_smooth` for an original
equation stated on compact `C²` tests. -/
theorem equationOnLocallyL2
    {U : Set E} (hU : IsOpen U)
    (w : Fin 2 → E) (k : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (hweak : ∀ j i, HasWeakLineDerivAtOnLocallyL2 μ
      (G j) (H j i) (w i) U)
    (hρweak : HasWeakLineDerivAtOnLocallyL2 μ ρ R (w k) U)
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ) :
    (∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp (differentiatedSource w (w k) a G H R) 2 (μ.restrict K)) ∧
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  exact equationOnLocallyL2_smooth hU w k a G H ρ R ha hweak hρweak
    (fun ψ hψ hψc hψU ↦ horig ψ (hψ.of_le (by norm_num)) hψc hψU)

/-- Local smooth-test differentiated equation. The derivative of a test
function has support inside the support of the test itself, so a divergence
equation and source derivative retained only on `U` suffice. -/
theorem equationOn
    (w : Fin 2 → E) (k : Fin 2) (U : Set E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hweak : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (_hρ : MemLp ρ 2 μ) (hR : MemLp R 2 μ)
    (hρweak : HasWeakLineDerivAtOn μ ρ R (w k) U)
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  let dm : E → ℝ := fun x ↦ fderiv ℝ φ x (w k)
  have hdm : ContDiff ℝ ∞ dm := contDiff_fderiv_apply hφ (w k)
  have hdmc : HasCompactSupport dm := hφc.fderiv_apply (𝕜 := ℝ) (w k)
  have hdmU : tsupport dm ⊆ U :=
    (tsupport_fderiv_apply_subset (w k)).trans hφU
  have ho := horig dm (hdm.of_le (by norm_num)) hdmc hdmU
  have hrow (i : Fin 2) :
      (∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
        -(∫ x, fderiv ℝ φ x (w i) *
          fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
    have hi := flux_hasWeakLineDerivAt (μ := μ) (w k) a G (fun j ↦ H j k)
      hac has hG (fun j ↦ hH j k) (fun j ↦ hweak j k) i
      (fun x ↦ fderiv ℝ φ x (w i))
      (contDiff_fderiv_apply hφ (w i))
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
    calc
      (∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
          ∫ x, flux a G i x *
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          change fderiv ℝ dm x (w i) * flux a G i x =
            flux a G i x *
              fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k)
          rw [show fderiv ℝ dm x (w i) =
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (w i)) x (w k) from
              fderiv_direction_comm hφ x (w k) (w i)]
          ring
      _ = -(∫ x, fluxDirectionalDerivative (w k) a G
          (fun j ↦ H j k) i x * fderiv ℝ φ x (w i) ∂μ) := hi
      _ = -(∫ x, fderiv ℝ φ x (w i) *
          fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ mul_comm _ _
  have hfull :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * R x ∂μ := by
    have hleft :
        (∑ i : Fin 2, ∫ x, fderiv ℝ dm x (w i) * flux a G i x ∂μ) =
          -(∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) := by
      calc
        _ = ∑ i : Fin 2, -(∫ x, fderiv ℝ φ x (w i) *
            fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = _ := by rw [Finset.sum_neg_distrib]
    have hright : (∫ x, dm x * ρ x ∂μ) = -(∫ x, φ x * R x ∂μ) := by
      calc
        (∫ x, dm x * ρ x ∂μ) = ∫ x, ρ x * fderiv ℝ φ x (w k) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
        _ = -(∫ x, R x * φ x ∂μ) := hρweak φ hφ hφc hφU
        _ = -(∫ x, φ x * R x ∂μ) := by
          congr 1
          apply integral_congr_ae
          exact Eventually.of_forall fun x ↦ mul_comm _ _
    rw [hleft, hright] at ho
    linarith
  let b := coefficientDirectionalDerivative (w k) a
  have hb := VariableEllipticWeakDivergence.equation w b G H
    (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
    (coefficientDirectionalDerivative_contDiff (w k) a has) hG hH hweak φ hφ hφc
  have hdecomp :
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        fluxDirectionalDerivative (w k) a G (fun j ↦ H j k) i x ∂μ) =
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) +
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux b G i x ∂μ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hdLp : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (μ := μ) (p := 2) (hφc.fderiv_apply (𝕜 := ℝ) (w i))
    have hmain := hdLp.integrable_mul
      (flux_memLp a (fun j ↦ H j k) hac has (fun j ↦ hH j k) i)
    have hcorr := hdLp.integrable_mul
      (flux_memLp b G
        (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
        (coefficientDirectionalDerivative_contDiff (w k) a has) hG i)
    have hmain' : Integrable (fun x ↦ fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x) μ := by
      exact hmain.congr (Eventually.of_forall fun _ ↦ rfl)
    have hcorr' : Integrable (fun x ↦ fderiv ℝ φ x (w i) * flux b G i x) μ := by
      exact hcorr.congr (Eventually.of_forall fun _ ↦ rfl)
    calc
      _ = ∫ x, (fderiv ℝ φ x (w i) * flux a (fun j ↦ H j k) i x +
          fderiv ℝ φ x (w i) * flux b G i x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          simp only [fluxDirectionalDerivative, flux, b, coefficientDirectionalDerivative,
            Fin.sum_univ_two]
          ring
      _ = _ := integral_add hmain' hcorr'
  have hsourceInt : Integrable (fun x ↦ φ x * source w b G H x) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc).integrable_mul
      (source_memLp w b G H
        (coefficientDirectionalDerivative_hasCompactSupport (w k) a hac)
        (coefficientDirectionalDerivative_contDiff (w k) a has) hG hH)
  have hRInt : Integrable (fun x ↦ φ x * R x) μ :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hφc).integrable_mul hR
  rw [hdecomp, hb] at hfull
  have hrhs :
      (∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ) =
        (∫ x, φ x * R x ∂μ) - ∫ x, φ x * source w b G H x ∂μ := by
    rw [← integral_sub hRInt hsourceInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      simp only [differentiatedSource, b]
      ring
  rw [hrhs]
  linarith


/-- The differentiated equation for compact `C¹` tests.  The extension uses
one common-support smooth approximation and continuity of the two `L²`
pairings. -/
theorem equation_contDiff_one
    (w : Fin 2 → E) (k : Fin 2)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hweak : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (hρ : MemLp ρ 2 μ) (hR : MemLp R 2 μ)
    (hρweak : HasWeakLineDerivAt μ ρ R (w k))
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  obtain ⟨K, hK, _, _, s, hs, hval, hfirst⟩ :=
    WeakC1TestApprox.exists_approx (U := Set.univ) μ hφ hφc isOpen_univ
      (fun x _ ↦ Set.mem_univ x)
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
  have hsLp (n : ℕ) : MemLp (s n) 2 μ :=
    (hs n).1.continuous.memLp_of_hasCompactSupport (hsc n)
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdLp (n : ℕ) (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ (s n) x (w i)) 2 μ :=
    (contDiff_fderiv_apply (hs n).1 (w i)).continuous.memLp_of_hasCompactSupport
      ((hsc n).fderiv_apply (𝕜 := ℝ) (w i))
  have hdφLp (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have htoReal {q : ℕ → E → ℝ}
      (hq : Tendsto (fun n ↦ eLpNorm (q n) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (eLpNorm (q n) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hq
  have hfluxLp (i : Fin 2) : MemLp (flux a (fun j ↦ H j k) i) 2 μ :=
    flux_memLp a (fun j ↦ H j k) hac has (fun j ↦ hH j k) i
  have hsourceLp : MemLp (differentiatedSource w (w k) a G H R) 2 μ :=
    differentiatedSource_memLp w (w k) a G H R hac has hG hH hR
  have hleft (i : Fin 2) : Tendsto
      (fun n ↦ ∫ x, fderiv ℝ (s n) x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (w i) * flux a (fun j ↦ H j k) i x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      (hfluxLp i) (fun n ↦ hdLp n i) (hdφLp i) (htoReal (hfirst (w i)))
  have hleftSum : Tendsto
      (fun n ↦ ∑ i : Fin 2, ∫ x, fderiv ℝ (s n) x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) atTop
      (𝓝 (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hleft i
  have hright : Tendsto
      (fun n ↦ ∫ x, s n x * differentiatedSource w (w k) a G H R x ∂μ) atTop
      (𝓝 (∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      hsourceLp hsLp hφLp (htoReal hval)
  exact tendsto_nhds_unique hleftSum
    (hright.congr fun n ↦ (equation w k a G H ρ R hac has hG hH hweak hρ hR hρweak
      horig (s n) (hs n).1 (hsc n)).symm)
/-- Local differentiated equation for compact `C¹` tests. A common-support
smooth approximation stays inside the same open equation domain. -/
theorem equationOn_contDiff_one
    (w : Fin 2 → E) (k : Fin 2) (U : Set E) (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G : Fin 2 → E → ℝ) (H : Fin 2 → Fin 2 → E → ℝ)
    (ρ R : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hG : ∀ j, MemLp (G j) 2 μ) (hH : ∀ j i, MemLp (H j i) 2 μ)
    (hweak : ∀ j i, HasWeakLineDerivAt μ (G j) (H j i) (w i))
    (hρ : MemLp ρ 2 μ) (hR : MemLp R 2 μ)
    (hρweak : HasWeakLineDerivAtOn μ ρ R (w k) U)
    (horig : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ ψ x (w i) * flux a G i x ∂μ) =
        ∫ x, ψ x * ρ x ∂μ)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
      flux a (fun j ↦ H j k) i x ∂μ) =
        ∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ := by
  obtain ⟨K, hK, hKU, _, s, hs, hval, hfirst⟩ :=
    WeakC1TestApprox.exists_approx μ hφ hφc hU hφU
  have hsc (n : ℕ) : HasCompactSupport (s n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n).2
  have hsLp (n : ℕ) : MemLp (s n) 2 μ :=
    (hs n).1.continuous.memLp_of_hasCompactSupport (hsc n)
  have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdLp (n : ℕ) (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ (s n) x (w i)) 2 μ :=
    (contDiff_fderiv_apply (hs n).1 (w i)).continuous.memLp_of_hasCompactSupport
      ((hsc n).fderiv_apply (𝕜 := ℝ) (w i))
  have hdφLp (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have htoReal {q : ℕ → E → ℝ}
      (hq : Tendsto (fun n ↦ eLpNorm (q n) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (eLpNorm (q n) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hq
  have hfluxLp (i : Fin 2) : MemLp (flux a (fun j ↦ H j k) i) 2 μ :=
    flux_memLp a (fun j ↦ H j k) hac has (fun j ↦ hH j k) i
  have hsourceLp : MemLp (differentiatedSource w (w k) a G H R) 2 μ :=
    differentiatedSource_memLp w (w k) a G H R hac has hG hH hR
  have hleft (i : Fin 2) : Tendsto
      (fun n ↦ ∫ x, fderiv ℝ (s n) x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (w i) * flux a (fun j ↦ H j k) i x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      (hfluxLp i) (fun n ↦ hdLp n i) (hdφLp i) (htoReal (hfirst (w i)))
  have hleftSum : Tendsto
      (fun n ↦ ∑ i : Fin 2, ∫ x, fderiv ℝ (s n) x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ) atTop
      (𝓝 (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) *
        flux a (fun j ↦ H j k) i x ∂μ)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hleft i
  have hright : Tendsto
      (fun n ↦ ∫ x, s n x * differentiatedSource w (w k) a G H R x ∂μ) atTop
      (𝓝 (∫ x, φ x * differentiatedSource w (w k) a G H R x ∂μ)) :=
    HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      hsourceLp hsLp hφLp (htoReal hval)
  exact tendsto_nhds_unique hleftSum
    (hright.congr fun n ↦ (equationOn w k U a G H ρ R hac has hG hH hweak hρ hR
      hρweak horig (s n) (hs n).1 (hsc n) ((hs n).2.trans hKU)).symm)


end SteklovLean.VariableEllipticDifferentiatedWeakEquation

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.differentiatedSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.differentiatedSource_memLp

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.mixedDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.mixedDerivative

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equation

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOn

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equation_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equation_contDiff_one

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOn_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOn_contDiff_one

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2

/-- info: 'SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2_smooth
