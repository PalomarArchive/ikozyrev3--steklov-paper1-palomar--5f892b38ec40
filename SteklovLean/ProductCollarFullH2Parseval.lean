module

public import SteklovLean.FiniteCurvedProductCollarConormalFromW22
public import SteklovLean.CylinderFourierODE
public import SteklovLean.HalfSpaceW22Extension

@[expose] public section

/-!
# Full H2 Parseval on one actual product-collar slice

The conormal estimate needs all six scalar H2 slots: value, two tangential derivatives, normal
derivative, mixed derivative, and second normal derivative.  This file proves the exact Parseval
identity for those actual `L2` circle slices.  The frequency factors are derived from explicit
Fourier readings, rather than hidden in a final energy-comparison premise.

This is the load-bearing Fourier step for a curved collar pullback.  The final section now also
carries out the **Tonelli interchange** in the collar variable: from the collar-time integral of
the single per-mode density sum to the sum, over Fourier modes, of the per-mode H2 integrals
(`integral_tsum_modeDensity`), together with the algebraic bridge identifying that mode sum with the
six-slot slice energy (`tsum_sliceModeDensity_eq_fullFourierSliceEnergy`) and their combination
(`integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity`).  The interchange carries the
summability of the mode integrals as an explicit hypothesis (an unsummable `∑'` is `0`, so the
statement would otherwise be false), and *proves* rather than assumes the nonnegativity and
per-mode integrability side conditions from continuity of the coefficient slices.

What is still NOT done here: this file remains entirely on the flat Fourier side.  It does not
identify the six differentiated slice readings with the derivatives of an actual curved collar
pullback, and transporting the flat product measure through a curved chart still requires the weak
seam-closure/density theorem.  `HalfSpaceW22Extension` supplies the bounded reflected jets and
common mollifier, but (correctly) does not yet identify those reflected jets as weak derivatives
across the boundary seam.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace SteklovLean.ProductCollarFullH2Parseval

open SteklovLean.CircleFourierL2

abbrev CircleL2 :=
  Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) CircleFourierL2.circleFact)

/-- The six actual circle slices comprising the flat H2 jet at one collar time. -/
structure ActualCircleH2Jet where
  value : CircleL2
  tangential : CircleL2
  tangential₂ : CircleL2
  normal : CircleL2
  mixed : CircleL2
  normal₂ : CircleL2

/-- Exact Fourier readings of an actual H2 slice jet.  These are the differentiated Fourier
identities produced by a genuine smooth collar pullback; no norm or Parseval conclusion is a
field. -/
structure ActualCircleH2Jet.FourierReadings (J : ActualCircleH2Jet)
    (c cnormal cnormal₂ : ℤ → ℂ) : Prop where
  value : ∀ n, fourierCoeff J.value n = c n
  tangential : ∀ n,
    fourierCoeff J.tangential n = Complex.I * (n : ℂ) * c n
  tangential₂ : ∀ n,
    fourierCoeff J.tangential₂ n = -((n : ℂ) ^ 2) * c n
  normal : ∀ n, fourierCoeff J.normal n = cnormal n
  mixed : ∀ n,
    fourierCoeff J.mixed n = Complex.I * (n : ℂ) * cnormal n
  normal₂ : ∀ n, fourierCoeff J.normal₂ n = cnormal₂ n

/-- Full frequency-side H2 energy at one collar time. -/
def fullFourierSliceEnergy (c cnormal cnormal₂ : ℤ → ℂ) : ℝ :=
  (∑' n : ℤ, ‖c n‖ ^ 2) +
    2 * (∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
    (∑' n : ℤ, (n : ℝ) ^ 4 * ‖c n‖ ^ 2) +
    (∑' n : ℤ, ‖cnormal n‖ ^ 2) +
    (∑' n : ℤ, (n : ℝ) ^ 2 * ‖cnormal n‖ ^ 2) +
    (∑' n : ℤ, ‖cnormal₂ n‖ ^ 2)

/-- Full physical H2 energy of the six actual circle slices. -/
def fullPhysicalSliceEnergy (J : ActualCircleH2Jet) : ℝ :=
  (∫ x, ‖J.value x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    2 * (∫ x, ‖J.tangential x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.tangential₂ x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.normal x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.mixed x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.normal₂ x‖ ^ 2 ∂AddCircle.haarAddCircle)

private theorem norm_sq_I_mul_intCast_mul (n : ℤ) (z : ℂ) :
    ‖Complex.I * (n : ℂ) * z‖ ^ 2 = (n : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow]
  norm_cast
  rw [sq_abs]

private theorem norm_sq_neg_intCast_sq_mul (n : ℤ) (z : ℂ) :
    ‖-((n : ℂ) ^ 2) * z‖ ^ 2 = (n : ℝ) ^ 4 * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_neg, norm_pow, mul_pow]
  norm_cast
  rw [sq_abs]
  ring

theorem tsum_sq_value_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, ‖c n‖ ^ 2) =
      ∫ x, ‖J.value x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.value]
  exact tsum_congr (fun n => by rw [R.value n])

theorem tsum_sq_tangential_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2) =
      ∫ x, ‖J.tangential x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.tangential]
  exact tsum_congr (fun n => by rw [R.tangential n, norm_sq_I_mul_intCast_mul])

theorem tsum_sq_tangential₂_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, (n : ℝ) ^ 4 * ‖c n‖ ^ 2) =
      ∫ x, ‖J.tangential₂ x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.tangential₂]
  exact tsum_congr (fun n => by rw [R.tangential₂ n, norm_sq_neg_intCast_sq_mul])

theorem tsum_sq_normal_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, ‖cnormal n‖ ^ 2) =
      ∫ x, ‖J.normal x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.normal]
  exact tsum_congr (fun n => by rw [R.normal n])

theorem tsum_sq_mixed_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, (n : ℝ) ^ 2 * ‖cnormal n‖ ^ 2) =
      ∫ x, ‖J.mixed x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.mixed]
  exact tsum_congr (fun n => by rw [R.mixed n, norm_sq_I_mul_intCast_mul])

theorem tsum_sq_normal₂_eq (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    (∑' n : ℤ, ‖cnormal₂ n‖ ^ 2) =
      ∫ x, ‖J.normal₂ x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← tsum_sq_circle_fourierCoeff J.normal₂]
  exact tsum_congr (fun n => by rw [R.normal₂ n])

/-- Exact full H2 Parseval identity for one actual product-collar slice.  Every term is an
integral over the genuine normalized Haar measure on the period-2*pi circle. -/
theorem fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy
    (J : ActualCircleH2Jet) {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) :
    fullFourierSliceEnergy c cnormal cnormal₂ = fullPhysicalSliceEnergy J := by
  unfold fullFourierSliceEnergy fullPhysicalSliceEnergy
  rw [tsum_sq_value_eq J R, tsum_sq_tangential_eq J R,
    tsum_sq_tangential₂_eq J R, tsum_sq_normal_eq J R,
    tsum_sq_mixed_eq J R, tsum_sq_normal₂_eq J R]

/-- The full mode density is exactly the six frequency-side H2 slots.  This is the algebraic
bridge from the Parseval identity above to `fullProductCollarH2ModeEnergy` after integration in
the collar variable. -/
theorem full_mode_density_expansion (n : ℤ) (z znormal znormal₂ : ℂ) :
    (1 + (n : ℝ) ^ 2) ^ 2 * ‖z‖ ^ 2 +
        (1 + (n : ℝ) ^ 2) * ‖znormal‖ ^ 2 + ‖znormal₂‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖z‖ ^ 2) +
        (n : ℝ) ^ 4 * ‖z‖ ^ 2 + ‖znormal‖ ^ 2 +
        (n : ℝ) ^ 2 * ‖znormal‖ ^ 2 + ‖znormal₂‖ ^ 2 := by
  ring

/-- An actual product-collar H2 jet, sliced by the inward collar coordinate.  The Fourier
readings are pointwise consequences of differentiating a smooth pullback; no Parseval or energy
identity is stored. -/
structure ActualProductCollarH2Jet where
  width : ℝ
  width_pos : 0 < width
  slice : ℝ → ActualCircleH2Jet
  coeff : ℤ → ℝ → ℂ
  normalCoeff : ℤ → ℝ → ℂ
  normal₂Coeff : ℤ → ℝ → ℂ
  readings : ∀ t, (slice t).FourierReadings
    (fun n => coeff n t) (fun n => normalCoeff n t) (fun n => normal₂Coeff n t)

/-- Integrating the exact slice Parseval identity gives the full physical collar identity before
the final Tonelli interchange.  The latter is deliberately separate: it requires measurability
and finite total H2 energy, and is precisely the remaining weak seam-closure input. -/
theorem integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy
    (P : ActualProductCollarH2Jet) :
    (∫ t in (0 : ℝ)..P.width,
        fullFourierSliceEnergy (fun n => P.coeff n t)
          (fun n => P.normalCoeff n t) (fun n => P.normal₂Coeff n t)) =
      ∫ t in (0 : ℝ)..P.width, fullPhysicalSliceEnergy (P.slice t) := by
  apply intervalIntegral.integral_congr
  intro t _
  exact fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy
    (P.slice t) (P.readings t)

/-! ## The Tonelli interchange for the mode-energy sum

The slice energy `fullFourierSliceEnergy` is a finite sum of six `∑'`; its natural single-`∑'`
form is the nonnegative per-mode density below.  The Tonelli step then swaps the collar-time
integral with that per-mode sum.  Both the summability of the mode integrals and the continuity of
the coefficient slices are carried as EXPLICIT hypotheses; from continuity we PROVE the per-mode
integrability (hence measurability), and from `sliceModeDensity_nonneg` we PROVE the nonnegativity
that lets the norm in `integral_tsum_of_summable_integral_norm` be discharged.  Nothing here is
assumed. -/

/-- The nonnegative per-mode H2 density: exactly the summand whose `∑'` over `n` recombines the six
frequency-side slice slots (see `full_mode_density_expansion`). -/
def sliceModeDensity (c cnormal cnormal₂ : ℤ → ℂ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) ^ 2 * ‖c n‖ ^ 2 +
    (1 + (n : ℝ) ^ 2) * ‖cnormal n‖ ^ 2 + ‖cnormal₂ n‖ ^ 2

theorem sliceModeDensity_nonneg (c cnormal cnormal₂ : ℤ → ℂ) (n : ℤ) :
    0 ≤ sliceModeDensity c cnormal cnormal₂ n := by
  unfold sliceModeDensity
  positivity

/-- The per-mode H2 density of an actual product-collar jet, read at collar time `t`.  This is the
single-`∑'` mode density of the slice at time `t`. -/
def ActualProductCollarH2Jet.modeDensity
    (P : ActualProductCollarH2Jet) (n : ℤ) (t : ℝ) : ℝ :=
  sliceModeDensity (fun m => P.coeff m t) (fun m => P.normalCoeff m t)
    (fun m => P.normal₂Coeff m t) n

theorem ActualProductCollarH2Jet.modeDensity_nonneg
    (P : ActualProductCollarH2Jet) (n : ℤ) (t : ℝ) :
    0 ≤ P.modeDensity n t :=
  sliceModeDensity_nonneg _ _ _ n

/-- If the three coefficient slices depend continuously on the collar time, so does each per-mode
density.  Continuity is exactly what supplies interval integrability (and thus measurability)
below. -/
theorem ActualProductCollarH2Jet.continuous_modeDensity
    (P : ActualProductCollarH2Jet) (n : ℤ)
    (hc : Continuous (P.coeff n)) (hcn : Continuous (P.normalCoeff n))
    (hcn₂ : Continuous (P.normal₂Coeff n)) :
    Continuous (P.modeDensity n) := by
  unfold ActualProductCollarH2Jet.modeDensity sliceModeDensity
  exact ((continuous_const.mul (hc.norm.pow 2)).add
      (continuous_const.mul (hcn.norm.pow 2))).add (hcn₂.norm.pow 2)

/-- **Tonelli interchange for the mode-energy sum.**  From the collar-time integral of the per-mode
density sum to the sum of the per-mode integrals.

The summability hypothesis `hsum` is carried explicitly: an unsummable `∑'` collapses to `0`, so
without it the right-hand side would be a false statement rather than an unproved one.  The
continuity hypotheses supply the per-mode interval integrability (via
`Continuous.intervalIntegrable`), and `modeDensity_nonneg` lets the `‖·‖` in the underlying
`integral_tsum_of_summable_integral_norm` be removed.  No measurability is assumed. -/
theorem integral_tsum_modeDensity
    (P : ActualProductCollarH2Jet)
    (hc : ∀ n, Continuous (P.coeff n)) (hcn : ∀ n, Continuous (P.normalCoeff n))
    (hcn₂ : ∀ n, Continuous (P.normal₂Coeff n))
    (hsum : Summable fun n : ℤ => ∫ t in (0 : ℝ)..P.width, P.modeDensity n t) :
    (∫ t in (0 : ℝ)..P.width, ∑' n : ℤ, P.modeDensity n t) =
      ∑' n : ℤ, ∫ t in (0 : ℝ)..P.width, P.modeDensity n t := by
  have hle : (0 : ℝ) ≤ P.width := P.width_pos.le
  -- interval integral over `0..width` is Bochner integration against this restricted measure
  have hint : ∀ n, Integrable (P.modeDensity n)
      (volume.restrict (Set.Ioc (0 : ℝ) P.width)) := fun n =>
    ((P.continuous_modeDensity n (hc n) (hcn n) (hcn₂ n)).intervalIntegrable 0 P.width).1
  -- rewrite the carried real summability as the norm-summability the Mathlib lemma wants
  have hsum' : Summable fun n : ℤ =>
      ∫ t, ‖P.modeDensity n t‖ ∂volume.restrict (Set.Ioc (0 : ℝ) P.width) := by
    refine hsum.congr (fun n => ?_)
    rw [intervalIntegral.integral_of_le hle]
    exact integral_congr_ae
      (Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg (P.modeDensity_nonneg n t)).symm))
  have key := integral_tsum_of_summable_integral_norm hint hsum'
  -- `key : ∑' n, ∫ t, modeDensity n t ∂μ = ∫ t, ∑' n, modeDensity n t ∂μ`
  rw [intervalIntegral.integral_of_le hle]
  simp only [intervalIntegral.integral_of_le hle]
  exact key.symm

/-- Finite slice H2 energy, stated as summability of the six frequency-side sums.  This is exactly
the hypothesis that lets the single mode-density `∑'` be split into the six Parseval slots; without
it an unsummable `∑'` would silently collapse to `0` and the identity below would be false. -/
structure SliceH2Summable (c cnormal cnormal₂ : ℤ → ℂ) : Prop where
  value : Summable fun n : ℤ => ‖c n‖ ^ 2
  tangential : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2
  tangential₂ : Summable fun n : ℤ => (n : ℝ) ^ 4 * ‖c n‖ ^ 2
  normal : Summable fun n : ℤ => ‖cnormal n‖ ^ 2
  mixed : Summable fun n : ℤ => (n : ℝ) ^ 2 * ‖cnormal n‖ ^ 2
  normal₂ : Summable fun n : ℤ => ‖cnormal₂ n‖ ^ 2

/-- Reading a genuine L² jet proves all six summability conditions;
these conditions need not be supplied separately by its constructor. -/
theorem ActualCircleH2Jet.FourierReadings.sliceH2Summable
    {J : ActualCircleH2Jet} {c cnormal cnormal₂ : ℤ → ℂ}
    (R : J.FourierReadings c cnormal cnormal₂) : SliceH2Summable c cnormal cnormal₂ := by
  constructor
  · exact (summable_sq_circle_fourierCoeff J.value).congr (fun n ↦ by rw [R.value n])
  · exact (summable_sq_circle_fourierCoeff J.tangential).congr
      (fun n ↦ by rw [R.tangential n, norm_sq_I_mul_intCast_mul])
  · exact (summable_sq_circle_fourierCoeff J.tangential₂).congr
      (fun n ↦ by rw [R.tangential₂ n, norm_sq_neg_intCast_sq_mul])
  · exact (summable_sq_circle_fourierCoeff J.normal).congr (fun n ↦ by rw [R.normal n])
  · exact (summable_sq_circle_fourierCoeff J.mixed).congr
      (fun n ↦ by rw [R.mixed n, norm_sq_I_mul_intCast_mul])
  · exact (summable_sq_circle_fourierCoeff J.normal₂).congr (fun n ↦ by rw [R.normal₂ n])

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.ActualCircleH2Jet.FourierReadings.sliceH2Summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ActualCircleH2Jet.FourierReadings.sliceH2Summable

theorem SliceH2Summable.summable_sliceModeDensity {c cnormal cnormal₂ : ℤ → ℂ}
    (h : SliceH2Summable c cnormal cnormal₂) :
    Summable (sliceModeDensity c cnormal cnormal₂) :=
  (((((h.value.add (h.tangential.mul_left 2)).add h.tangential₂).add h.normal).add h.mixed).add
    h.normal₂).congr (fun n ↦ (full_mode_density_expansion n (c n) (cnormal n) (cnormal₂ n)).symm)

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.SliceH2Summable.summable_sliceModeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SliceH2Summable.summable_sliceModeDensity

/-- The mode-density `∑'` IS the six-slot frequency slice energy — provided the six sums are
summable.  The summability is carried explicitly through `SliceH2Summable`: it is what justifies
splitting a single `∑'` of a six-term sum into six separate `∑'`, and drops nothing on the floor. -/
theorem tsum_sliceModeDensity_eq_fullFourierSliceEnergy (c cnormal cnormal₂ : ℤ → ℂ)
    (h : SliceH2Summable c cnormal cnormal₂) :
    (∑' n : ℤ, sliceModeDensity c cnormal cnormal₂ n) =
      fullFourierSliceEnergy c cnormal cnormal₂ := by
  have hb : Summable (fun n : ℤ => 2 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2)) := h.tangential.mul_left 2
  have hab := h.value.add hb
  have habc := hab.add h.tangential₂
  have habcd := habc.add h.normal
  have habcde := habcd.add h.mixed
  calc (∑' n : ℤ, sliceModeDensity c cnormal cnormal₂ n)
      = ∑' n : ℤ, (‖c n‖ ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2)
          + (n : ℝ) ^ 4 * ‖c n‖ ^ 2 + ‖cnormal n‖ ^ 2
          + (n : ℝ) ^ 2 * ‖cnormal n‖ ^ 2 + ‖cnormal₂ n‖ ^ 2) :=
        tsum_congr (fun n => full_mode_density_expansion n (c n) (cnormal n) (cnormal₂ n))
    _ = fullFourierSliceEnergy c cnormal cnormal₂ := by
        rw [fullFourierSliceEnergy, habcde.tsum_add h.normal₂,
          habcd.tsum_add h.mixed, habc.tsum_add h.normal,
          hab.tsum_add h.tangential₂, h.value.tsum_add hb, tsum_mul_left]

/-- **The mode-energy interchange, in slice-energy form.**  The collar-time integral of the actual
six-slot frequency slice energy equals the sum, over Fourier modes, of the per-mode H2 integrals.

This is the honest capstone of the Tonelli step: the left side is the integral of the genuine
Parseval slice energy (`fullFourierSliceEnergy`), and the right side is the mode-energy sum.  Every
side condition is a carried hypothesis proved to be genuinely used — `hslice` finiteness of each
slice's H2 energy (so the mode sum is not a collapsed `0`), the three continuities (supplying
integrability/measurability), and `hsum` summability of the mode integrals (so the outer `∑'` is
honest). -/
theorem integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity
    (P : ActualProductCollarH2Jet)
    (hc : ∀ n, Continuous (P.coeff n)) (hcn : ∀ n, Continuous (P.normalCoeff n))
    (hcn₂ : ∀ n, Continuous (P.normal₂Coeff n))
    (hslice : ∀ t, SliceH2Summable (fun m => P.coeff m t)
      (fun m => P.normalCoeff m t) (fun m => P.normal₂Coeff m t))
    (hsum : Summable fun n : ℤ => ∫ t in (0 : ℝ)..P.width, P.modeDensity n t) :
    (∫ t in (0 : ℝ)..P.width,
        fullFourierSliceEnergy (fun n => P.coeff n t)
          (fun n => P.normalCoeff n t) (fun n => P.normal₂Coeff n t)) =
      ∑' n : ℤ, ∫ t in (0 : ℝ)..P.width, P.modeDensity n t := by
  rw [← integral_tsum_modeDensity P hc hcn hcn₂ hsum]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  exact (tsum_sliceModeDensity_eq_fullFourierSliceEnergy _ _ _ (hslice t)).symm

/-! ## Realizability of the Fourier readings

The `FourierReadings` interface is only ever *consumed* above.  The theorem below shows it is
genuinely *inhabited*: whenever the six frequency-side H2 sums are summable (`SliceH2Summable`,
i.e. the slice carries finite H2 energy) there is an actual six-slot circle `L²` jet whose exact
Fourier readings are the prescribed `c`, `cnormal`, `cnormal₂`.  The jet is built by honest `L²`
Fourier synthesis (`circleSynthesize`), so nothing is assumed: the readings hold because the
coefficients of a synthesized slice are its input sequence (`fourierCoeff_circleSynthesize`).

This closes the vacuity question for the whole Parseval/Tonelli chain above — its slice-energy
hypotheses are satisfiable by genuine `L²` slices exactly under finite slice H2 energy.  It stays
entirely on the flat Fourier side: it does not identify these synthesized slots with derivatives of
an actual curved collar pullback (see the module header for what that step still needs). -/

/-- Square-summability of a complex sequence is `ℓ²` membership. -/
private theorem memℓp_two_of_summable_sq {f : ℤ → ℂ}
    (h : Summable fun n : ℤ ↦ ‖f n‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  have hcongr : (fun n : ℤ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal) = fun n : ℤ ↦ ‖f n‖ ^ 2 := by
    funext n
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast]
  rw [hcongr]
  exact h

/-- Package a square-summable sequence as an `ℓ²` vector. -/
private noncomputable def lpMk (f : ℤ → ℂ) (hf : Memℓp f 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨(f : PreLp (fun _ : ℤ ↦ ℂ)), by change Memℓp f 2; exact hf⟩

private theorem fourierCoeff_circleSynthesize_lpMk (f : ℤ → ℂ) (hf : Memℓp f 2) (n : ℤ) :
    fourierCoeff (circleSynthesize (lpMk f hf)) n = f n :=
  fourierCoeff_circleSynthesize (lpMk f hf) n

/-- **The `FourierReadings` interface is inhabited under finite slice H2 energy.**  Given the six
summability conditions of `SliceH2Summable`, there is an actual six-slot circle `L²` jet whose
exact Fourier readings are `c`, `cnormal`, `cnormal₂`.  Built by `L²` Fourier synthesis; the
readings then hold via `fourierCoeff_circleSynthesize`.  The angular multipliers on the synthesized
tangential/mixed/second-tangential slots are `ℓ²` precisely because of the corresponding weighted
sums in `SliceH2Summable` (through `norm_sq_I_mul_intCast_mul`/`norm_sq_neg_intCast_sq_mul`).

This is a flat-side non-vacuity witness for the Parseval/Tonelli statements above; it makes no
claim that the six slots are the differentiated readings of a genuine curved collar pullback. -/
theorem exists_fourierReadings_of_sliceH2Summable
    (c cnormal cnormal₂ : ℤ → ℂ) (h : SliceH2Summable c cnormal cnormal₂) :
    ∃ J : ActualCircleH2Jet, J.FourierReadings c cnormal cnormal₂ := by
  have hv : Memℓp c 2 := memℓp_two_of_summable_sq h.value
  have ht : Memℓp (fun n : ℤ ↦ Complex.I * (n : ℂ) * c n) 2 :=
    memℓp_two_of_summable_sq (f := fun n : ℤ ↦ Complex.I * (n : ℂ) * c n)
      (h.tangential.congr (fun n ↦ (norm_sq_I_mul_intCast_mul n (c n)).symm))
  have ht2 : Memℓp (fun n : ℤ ↦ -((n : ℂ) ^ 2) * c n) 2 :=
    memℓp_two_of_summable_sq (f := fun n : ℤ ↦ -((n : ℂ) ^ 2) * c n)
      (h.tangential₂.congr (fun n ↦ (norm_sq_neg_intCast_sq_mul n (c n)).symm))
  have hnv : Memℓp cnormal 2 := memℓp_two_of_summable_sq h.normal
  have hm : Memℓp (fun n : ℤ ↦ Complex.I * (n : ℂ) * cnormal n) 2 :=
    memℓp_two_of_summable_sq (f := fun n : ℤ ↦ Complex.I * (n : ℂ) * cnormal n)
      (h.mixed.congr (fun n ↦ (norm_sq_I_mul_intCast_mul n (cnormal n)).symm))
  have hn2 : Memℓp cnormal₂ 2 := memℓp_two_of_summable_sq h.normal₂
  refine ⟨{ value := circleSynthesize (lpMk c hv)
          , tangential := circleSynthesize (lpMk (fun n ↦ Complex.I * (n : ℂ) * c n) ht)
          , tangential₂ := circleSynthesize (lpMk (fun n ↦ -((n : ℂ) ^ 2) * c n) ht2)
          , normal := circleSynthesize (lpMk cnormal hnv)
          , mixed := circleSynthesize (lpMk (fun n ↦ Complex.I * (n : ℂ) * cnormal n) hm)
          , normal₂ := circleSynthesize (lpMk cnormal₂ hn2) }, ?_⟩
  exact
    { value := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ hv n
    , tangential := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ ht n
    , tangential₂ := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ ht2 n
    , normal := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ hnv n
    , mixed := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ hm n
    , normal₂ := fun n ↦ fourierCoeff_circleSynthesize_lpMk _ hn2 n }

end SteklovLean.ProductCollarFullH2Parseval

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.fullFourierSliceEnergy_eq_fullPhysicalSliceEnergy

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.full_mode_density_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.full_mode_density_expansion

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.sliceModeDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.sliceModeDensity_nonneg

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.ActualProductCollarH2Jet.modeDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.ActualProductCollarH2Jet.modeDensity_nonneg

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.ActualProductCollarH2Jet.continuous_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.ActualProductCollarH2Jet.continuous_modeDensity

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.integral_tsum_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.integral_tsum_modeDensity

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.tsum_sliceModeDensity_eq_fullFourierSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.tsum_sliceModeDensity_eq_fullFourierSliceEnergy

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity

/-- info: 'SteklovLean.ProductCollarFullH2Parseval.exists_fourierReadings_of_sliceH2Summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFullH2Parseval.exists_fourierReadings_of_sliceH2Summable

end AxiomCheck
