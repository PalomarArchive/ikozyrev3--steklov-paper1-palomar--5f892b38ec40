module

public import SteklovLean.ProductCollarPoissonCutoffJet
public import SteklovLean.ProductCollarFullH2Parseval

@[expose] public section

/-!
# Physical six-slot energy of the finite cutoff Poisson lift

This file packages one finite cutoff Poisson field as an actual product-collar `H²` jet.  All six
circle `L²` slots are obtained by Fourier synthesis from the finite coefficient family and its
first two radial derivatives.  The value slot is then identified in `L²` with the concrete real
field `cutoffPoissonRealField`.

The exact Parseval--Tonelli identity identifies the integrated physical six-slot energy with the
sum of the already controlled coefficient energies `fullProductCollarH2ModeEnergy`.  Finite Fourier
support proves every summability premise used in this passage.
-/

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

namespace SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy

open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale
open SteklovLean.CircleFourierL2
open SteklovLean.ProductCollarFinitePoissonField
open SteklovLean.ProductCollarPoissonCutoff
open SteklovLean.ProductCollarPoissonCutoffJet
open SteklovLean.ProductCollarFullH2Parseval

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The cutoff Poisson coefficient family restricted to the finite symmetric frequency window. -/
def finiteCutoffPoissonCoeff {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ)
    (n : ℤ) (t : ℝ) : ℂ :=
  if n ∈ frequencyWindow N then cutoffPoissonCoeff ha f k n t else 0

theorem finiteCutoffPoissonCoeff_contDiff_two {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    ContDiff ℝ 2 (finiteCutoffPoissonCoeff ha f k N n) := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    exact cutoffPoissonCoeff_contDiff_two ha f k n
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ => (0 : ℂ) := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    exact contDiff_const

@[simp] theorem finiteCutoffPoissonCoeff_deriv {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) (t : ℝ) :
    deriv (finiteCutoffPoissonCoeff ha f k N n) t =
      if n ∈ frequencyWindow N then deriv (cutoffPoissonCoeff ha f k n) t else 0 := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext s
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    simp [hn]
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ => (0 : ℂ) := by
      funext s
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    simp [hn]

@[simp] theorem finiteCutoffPoissonCoeff_second_deriv {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) (t : ℝ) :
    deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t =
      if n ∈ frequencyWindow N then
        deriv (deriv (cutoffPoissonCoeff ha f k n)) t else 0 := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext s
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    simp [hn]
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ => (0 : ℂ) := by
      funext s
      simp [finiteCutoffPoissonCoeff, hn]
    rw [heq]
    simp [hn]

/-- Every fixed radial slice has finite full `H²` Fourier energy because its three coefficient
families have support in `frequencyWindow N`. -/
theorem finiteCutoffPoissonCoeff_sliceH2Summable {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) :
    SliceH2Summable
      (fun n => finiteCutoffPoissonCoeff ha f k N n t)
      (fun n => deriv (finiteCutoffPoissonCoeff ha f k N n) t)
      (fun n => deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t) := by
  constructor <;>
    refine summable_of_ne_finset_zero (s := frequencyWindow N) (fun n hn => ?_) <;>
    simp [finiteCutoffPoissonCoeff, hn]

/-- The actual six-slot circle-`L²` jet of one finite cutoff Poisson lift.  Its normal slots are
the first and second radial derivatives of the same finite coefficient family. -/
def finiteCutoffPoissonJet {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) :
    ActualProductCollarH2Jet where
  width := a
  width_pos := ha
  coeff := finiteCutoffPoissonCoeff ha f k N
  normalCoeff := fun n t => deriv (finiteCutoffPoissonCoeff ha f k N n) t
  normal₂Coeff := fun n t => deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t
  slice := fun t => (exists_fourierReadings_of_sliceH2Summable
    (fun n => finiteCutoffPoissonCoeff ha f k N n t)
    (fun n => deriv (finiteCutoffPoissonCoeff ha f k N n) t)
    (fun n => deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t)
    (finiteCutoffPoissonCoeff_sliceH2Summable ha f k N t)).choose
  readings := fun t => (exists_fourierReadings_of_sliceH2Summable
    (fun n => finiteCutoffPoissonCoeff ha f k N n t)
    (fun n => deriv (finiteCutoffPoissonCoeff ha f k N n) t)
    (fun n => deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)) t)
    (finiteCutoffPoissonCoeff_sliceH2Summable ha f k N t)).choose_spec

/-- The concrete cutoff real field, embedded in the actual complex circle `L²` space. -/
def cutoffPoissonRealFieldLp {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ)
    (t : ℝ) : CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
    ⟨fun θ => (cutoffPoissonRealField ha f k N t θ : ℂ), by
      rw [show (fun θ : AddCircle (2 * Real.pi) =>
          (cutoffPoissonRealField ha f k N t θ : ℂ)) =
        fun θ => (collarCutoff ha t : ℂ) * finitePoissonField f k N t θ by
          funext θ
          simp only [cutoffPoissonRealField]
          push_cast
          rw [ofReal_finitePoissonRealField]]
      exact continuous_const.mul (finitePoissonField_continuous_angular f k N t)⟩

/-- The value slot of the synthesized jet is exactly the concrete finite cutoff Poisson field in
`L²`, not merely an abstract function with unrelated Fourier data. -/
theorem finiteCutoffPoissonJet_value_eq_realFieldLp {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) :
    ((finiteCutoffPoissonJet ha f k N).slice t).value =
      cutoffPoissonRealFieldLp ha f k N t := by
  apply circleFourierEquiv.injective
  ext n
  rw [circleFourierEquiv_apply, circleFourierEquiv_apply]
  rw [(finiteCutoffPoissonJet ha f k N).readings t |>.value n]
  rw [show fourierCoeff (cutoffPoissonRealFieldLp ha f k N t) n =
      fourierCoeff (fun θ => (cutoffPoissonRealField ha f k N t θ : ℂ)) n by
    exact fourierCoeff_toLp _ n]
  rw [fourierCoeff_cutoffPoissonRealField]
  rfl

/-- One integrated mode density of the physical jet is exactly the previously defined full
coefficient `H²` mode energy. -/
theorem integral_modeDensity_finiteCutoffPoissonJet {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    (∫ t in (0 : ℝ)..a, (finiteCutoffPoissonJet ha f k N).modeDensity n t) =
      fullProductCollarH2ModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
  let c := finiteCutoffPoissonCoeff ha f k N n
  have hc : ContDiff ℝ 2 c := finiteCutoffPoissonCoeff_contDiff_two ha f k N n
  have h0 : IntervalIntegrable (fun t => ‖c t‖ ^ 2) volume 0 a :=
    (hc.continuous.norm.pow 2).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun t => ‖deriv c t‖ ^ 2) volume 0 a :=
    ((hc.continuous_deriv (by norm_num)).norm.pow 2).intervalIntegrable _ _
  have hc2 : Continuous (deriv (deriv c)) := by
    simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
      hc.continuous_iteratedDeriv 2 (by norm_num)
  have h2 : IntervalIntegrable (fun t => ‖deriv (deriv c) t‖ ^ 2) volume 0 a :=
    (hc2.norm.pow 2).intervalIntegrable _ _
  change (∫ t in (0 : ℝ)..a,
      (1 + (n : ℝ) ^ 2) ^ 2 * ‖c t‖ ^ 2 +
        (1 + (n : ℝ) ^ 2) * ‖deriv c t‖ ^ 2 + ‖deriv (deriv c) t‖ ^ 2) = _
  rw [intervalIntegral.integral_add (h0.const_mul _ |>.add (h1.const_mul _)) h2,
    intervalIntegral.integral_add (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- The finite coefficient family is summable in the full integrated product-collar energy. -/
theorem summable_fullProductCollarH2ModeEnergy_finiteCutoffPoissonCoeff {a : ℝ}
    (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) :
    Summable fun n : ℤ =>
      fullProductCollarH2ModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
  refine summable_of_ne_finset_zero (s := frequencyWindow N) (fun n hn => ?_)
  simp [fullProductCollarH2ModeEnergy, productCollarH2ModeEnergy,
    finiteCutoffPoissonCoeff, hn]

theorem fullProductCollarH2ModeEnergy_finiteCutoffPoissonCoeff_le {a : ℝ}
    (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    fullProductCollarH2ModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n ≤
      fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    simp only [fullProductCollarH2ModeEnergy, productCollarH2ModeEnergy]
    rw [heq]
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ => (0 : ℂ) := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    have hleft : fullProductCollarH2ModeEnergy a
        (finiteCutoffPoissonCoeff ha f k N) n = 0 := by
      unfold fullProductCollarH2ModeEnergy productCollarH2ModeEnergy
      rw [heq]
      simp
    rw [hleft]
    exact fullProductCollarH2ModeEnergy_nonneg ha.le (cutoffPoissonCoeff ha f k) n

/-- Exact physical/coefficient identity for the finite cutoff Poisson lift: its integrated
six-slot circle `L²` energy equals the sum of the full radial Fourier-mode energies. -/
theorem integral_physicalEnergy_finiteCutoffPoissonJet_eq_tsum_fullEnergy {a : ℝ}
    (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) :
    (∫ t in (0 : ℝ)..a,
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) =
      ∑' n : ℤ,
        fullProductCollarH2ModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
  let P := finiteCutoffPoissonJet ha f k N
  have hc (n : ℤ) : Continuous (P.coeff n) :=
    (finiteCutoffPoissonCoeff_contDiff_two ha f k N n).continuous
  have hcn (n : ℤ) : Continuous (P.normalCoeff n) :=
    (finiteCutoffPoissonCoeff_contDiff_two ha f k N n).continuous_deriv (by norm_num)
  have hcn₂ (n : ℤ) : Continuous (P.normal₂Coeff n) := by
    change Continuous (deriv (deriv (finiteCutoffPoissonCoeff ha f k N n)))
    simpa [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ] using
      (finiteCutoffPoissonCoeff_contDiff_two ha f k N n).continuous_iteratedDeriv 2
        (by norm_num)
  have hslice (t : ℝ) : SliceH2Summable
      (fun n => P.coeff n t) (fun n => P.normalCoeff n t)
      (fun n => P.normal₂Coeff n t) :=
    finiteCutoffPoissonCoeff_sliceH2Summable ha f k N t
  have hsumFull :=
    summable_fullProductCollarH2ModeEnergy_finiteCutoffPoissonCoeff ha f k N
  have hwidth : P.width = a := rfl
  have hsumMode : Summable fun n : ℤ => ∫ t in (0 : ℝ)..P.width, P.modeDensity n t :=
    hsumFull.congr (fun n => by
      rw [hwidth]
      exact (integral_modeDensity_finiteCutoffPoissonJet ha f k N n).symm)
  calc
    (∫ t in (0 : ℝ)..a, fullPhysicalSliceEnergy (P.slice t)) =
        ∫ t in (0 : ℝ)..P.width, fullFourierSliceEnergy
          (fun n => P.coeff n t) (fun n => P.normalCoeff n t)
          (fun n => P.normal₂Coeff n t) := by
      simpa only [hwidth] using
        (integral_fullFourierSliceEnergy_eq_integral_fullPhysicalSliceEnergy P).symm
    _ = ∑' n : ℤ, ∫ t in (0 : ℝ)..P.width, P.modeDensity n t :=
      integral_fullFourierSliceEnergy_eq_tsum_integral_modeDensity
        P hc hcn hcn₂ hslice hsumMode
    _ = ∑' n : ℤ,
        fullProductCollarH2ModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
      apply tsum_congr
      intro n
      rw [hwidth]
      exact integral_modeDensity_finiteCutoffPoissonJet ha f k N n

/-- The physical energy of every finite cutoff lift is bounded by the already proved total
coefficient energy of the untruncated cutoff Poisson lift. -/
theorem integral_physicalEnergy_finiteCutoffPoissonJet_le_totalCoeffEnergy {a : ℝ}
    (ha : 0 < a) (C : ℝ) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (N : ℕ) :
    (∫ t in (0 : ℝ)..a,
      fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) ≤
      ∑' p : κ × ℤ,
        fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2 := by
  have hsFinite :=
    summable_fullProductCollarH2ModeEnergy_finiteCutoffPoissonCoeff ha f k N
  have hsAll := summable_fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_of_jet_bound
    ha C hC hjet f
  have hinj : Function.Injective (fun n : ℤ => (k, n)) := by
    intro m n h
    exact congrArg Prod.snd h
  have hsFixed : Summable fun n : ℤ =>
      fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n := by
    change Summable ((fun p : κ × ℤ =>
      fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2) ∘
        fun n : ℤ => (k, n))
    exact hsAll.comp_injective hinj
  rw [integral_physicalEnergy_finiteCutoffPoissonJet_eq_tsum_fullEnergy ha f k N]
  calc
    (∑' n : ℤ, fullProductCollarH2ModeEnergy a
        (finiteCutoffPoissonCoeff ha f k N) n) ≤
        ∑' n : ℤ, fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n :=
      Summable.tsum_le_tsum
        (fullProductCollarH2ModeEnergy_finiteCutoffPoissonCoeff_le ha f k N)
        hsFinite hsFixed
    _ ≤ ∑' p : κ × ℤ,
        fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2 := by
      change (∑' n : ℤ, ((fun p : κ × ℤ =>
        fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f p.1) p.2) ∘
          fun m : ℤ => (k, m)) n) ≤ _
      exact tsum_comp_le_tsum_of_inj hsAll
        (fun p => fullProductCollarH2ModeEnergy_nonneg ha.le
          (cutoffPoissonCoeff ha f p.1) p.2) hinj

/-- Uniform physical six-slot energy bound for every finite cutoff representative.  The constant
depends only on the collar width and is the same cutoff-jet constant used in the coefficient-level
estimate. -/
theorem exists_integral_physicalEnergy_finiteCutoffPoissonJet_le_boundaryNorm {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : B32 κ) (k : κ) (N : ℕ),
      (∫ t in (0 : ℝ)..a,
        fullPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) ≤
          15 * C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_cutoffPoissonCoeff_fullEnergy_bound
    (κ := κ) ha
  obtain ⟨D, hD, hjet⟩ := exists_collarCutoff_jet_bound ha
  refine ⟨C, hC, fun f k N => ?_⟩
  exact (integral_physicalEnergy_finiteCutoffPoissonJet_le_totalCoeffEnergy
    ha D hD hjet f k N).trans (hbound f).2

end SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.finiteCutoffPoissonJet_value_eq_realFieldLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.finiteCutoffPoissonJet_value_eq_realFieldLp

/-- info: 'SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.integral_physicalEnergy_finiteCutoffPoissonJet_eq_tsum_fullEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.integral_physicalEnergy_finiteCutoffPoissonJet_eq_tsum_fullEnergy

/-- info: 'SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.exists_integral_physicalEnergy_finiteCutoffPoissonJet_le_boundaryNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFiniteCutoffPhysicalEnergy.exists_integral_physicalEnergy_finiteCutoffPoissonJet_le_boundaryNorm

end AxiomCheck
