module

public import SteklovLean.FinitePoissonFirstCompactWindowEstimate

@[expose] public section

/-! # First energy of the same Poisson field at boundary H¹ᐟ² regularity

The existing full second-jet estimate retains the radial exponential decay.
Dividing its modewise bound by `1 + n²` controls the first jet at H¹ᐟ².
All coefficients, cutoffs, finite scalars, and physical energies are unchanged.
-/

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SteklovLean.ProductCollarPoissonHalfEnergy
open BoundaryCircle ActualBoundarySobolevScale
open ProductCollarPoissonCutoff ProductCollarPoissonCutoffJet
open ProductCollarFinitePoissonField ProductCollarFiniteCutoffPhysicalEnergy
open ProductCollarPoissonFirstJetEstimate ProductCollarFirstJetParseval
open FinitePoissonFirstJetEstimate FinitePoissonFirstCompactWindowEstimate
open FullChartH32PoissonApproximation FinitePoissonClassicalJet
open FinitePoissonCircleJetIdentification SmoothPeriodicPlaneJet SmoothPeriodicCircleJet
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open HalfSpaceW22Extension HalfSpaceSmoothGreenWitness
open FinitePoissonClassicalCompactEnergy PeriodicWindowEnergy ScaledClassicalJet

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The first energy multiplied by one Fourier weight is a subenergy of the
already constructed full second jet. -/
theorem weighted_firstJetModeEnergy_le_full {a : ℝ} (ha : 0 ≤ a)
    (c : ℤ → ℝ → ℂ) (n : ℤ) (hc : ContDiff ℝ 2 (c n)) :
    (1 + (n : ℝ) ^ 2) * firstJetModeEnergy a c n ≤
      fullProductCollarH2ModeEnergy a c n := by
  have hv : IntervalIntegrable (fun t ↦ ‖c n t‖ ^ 2) volume 0 a :=
    (hc.continuous.norm.pow 2).intervalIntegrable 0 a
  have hd : IntervalIntegrable (fun t ↦ ‖deriv (c n) t‖ ^ 2) volume 0 a :=
    ((hc.continuous_deriv (by norm_num)).norm.pow 2).intervalIntegrable 0 a
  have hsecond : 0 ≤ ∫ t in (0 : ℝ)..a, ‖deriv (deriv (c n)) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ ↦ sq_nonneg _)
  unfold firstJetModeEnergy fullProductCollarH2ModeEnergy productCollarH2ModeEnergy
  rw [intervalIntegral.integral_add (hv.const_mul (1 + (n : ℝ) ^ 2)) hd,
    intervalIntegral.integral_const_mul]
  nlinarith only [hsecond]

/-- Integrating the radial decay gains half a boundary derivative. -/
theorem cutoff_mode_le {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (n : ℤ) :
    firstJetModeEnergy a (cutoffPoissonCoeff ha f k) n ≤
      15 * C ^ 2 * ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖f.1 (k, n)‖ ^ 2) := by
  have hw : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hp : (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + (n : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw,
      Real.rpow_one]
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ fullProductCollarH2ModeEnergy a (cutoffPoissonCoeff ha f k) n :=
      weighted_firstJetModeEnergy_le_full ha.le _ n (cutoffPoissonCoeff_contDiff_two ha f k n)
    _ ≤ 15 * C ^ 2 * (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖f.1 (k, n)‖ ^ 2 :=
      fullProductCollarH2ModeEnergy_cutoffPoissonCoeff_le_boundary ha C hC hjet f k n
    _ = _ := by rw [hp]; ring

/-- The same bound holds uniformly for every finite Fourier approximant. -/
theorem finite_mode_le {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n ≤
      15 * C ^ 2 * ((1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * ‖f.1 (k, n)‖ ^ 2) := by
  by_cases hn : n ∈ frequencyWindow N
  · have heq : finiteCutoffPoissonCoeff ha f k N n = cutoffPoissonCoeff ha f k n := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [firstJetModeEnergy, heq]
    exact cutoff_mode_le ha hC hjet f k n
  · have heq : finiteCutoffPoissonCoeff ha f k N n = fun _ ↦ (0 : ℂ) := by
      funext t
      simp [finiteCutoffPoissonCoeff, hn]
    rw [firstJetModeEnergy, heq]
    simp
    positivity


/-- The total mode energy is bounded by the datum’s coefficient H¹ᐟ² norm. -/
theorem tsum_mode_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (N : ℕ) :
    (∑' p : κ × ℤ,
      firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) ≤
      15 * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f‖ ^ 2 := by
  let f1 := conjugateSymmetricFiniteHsInclusion
    (κ := κ) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f
  have hright : Summable (fun p : κ × ℤ ↦
      15 * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f.1 p‖ ^ 2)) := by
    have hs := (summable_finiteHs_weight f1.1).mul_left (15 * C ^ 2)
    simpa only [f1, conjugateSymmetricFiniteHsInclusion_apply_coeff] using hs
  have hleft : Summable (fun p : κ × ℤ ↦
      firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) :=
    hright.of_nonneg_of_le
      (fun p ↦ firstJetModeEnergy_nonneg ha.le _ _)
      (fun p ↦ finite_mode_le
        ha hC hjet f p.1 N p.2)
  calc
    (∑' p : κ × ℤ,
        firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f p.1 N) p.2) ≤
      ∑' p : κ × ℤ, 15 * C ^ 2 *
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f.1 p‖ ^ 2) :=
      Summable.tsum_le_tsum
        (fun p ↦ finite_mode_le
          ha hC hjet f p.1 N p.2) hleft hright
    _ = 15 * C ^ 2 * ∑' p : κ × ℤ,
        ((1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f1.1 p‖ ^ 2) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      rw [conjugateSymmetricFiniteHsInclusion_apply_coeff]
    _ = 15 * C ^ 2 * ‖f1‖ ^ 2 := by
      rw [show ‖f1‖ = ‖f1.1‖ from rfl, finiteHs_norm_sq_eq_tsum]
    _ = 15 * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f‖ ^ 2 := rfl

/-- The existing Parseval identity transfers the half-order bound to physical slices. -/
theorem sum_physical_energy_le
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (N : ℕ) :
    (∑ k : κ, ∫ t in (0 : ℝ)..a,
      firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) ≤
      15 * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f‖ ^ 2 := by
  have hphysical :
      (∑ k : κ, ∫ t in (0 : ℝ)..a,
        firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) =
        ∑ k : κ, ∑ n ∈ frequencyWindow N,
          firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
    apply Finset.sum_congr rfl
    intro k hk
    exact integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum ha f k N
  rw [hphysical]
  calc
    (∑ k : κ, ∑ n ∈ frequencyWindow N,
        firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n) =
        ∑ p ∈ Finset.univ ×ˢ frequencyWindow N,
          firstJetModeEnergy a
            (finiteCutoffPoissonCoeff ha f p.1 N) p.2 := by
      rw [Finset.sum_product]
    _ = ∑' p : κ × ℤ,
        firstJetModeEnergy a
          (finiteCutoffPoissonCoeff ha f p.1 N) p.2 := by
      symm
      apply tsum_eq_sum
      intro p hp
      have hp2 : p.2 ∉ frequencyWindow N := by
        intro hp2
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, hp2⟩)
      have heq : finiteCutoffPoissonCoeff ha f p.1 N p.2 =
          fun _ ↦ (0 : ℂ) := by
        funext t
        simp [finiteCutoffPoissonCoeff, hp2]
      rw [firstJetModeEnergy, heq]
      simp
    _ ≤ 15 * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) f‖ ^ 2 :=
      tsum_mode_le
        ha hC hjet f N

/-- The literal finite Poisson scalars satisfy the same bound on their actual first jets. -/
theorem sum_actual_jet_energy_le
    {r : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (g : Data r (3 / 2)) (N : ℕ) :
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
      firstPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
      15 * C ^ 2 *
        ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
  have hi (i : Fin r) :
      (∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
        15 * C ^ 2 *
          ‖conjugateSymmetricFiniteHsInclusion
            (κ := Unit) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 := by
    rw [show (∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) =
        ∫ s in (0 : ℝ)..a,
          firstPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s) by
      apply intervalIntegral.integral_congr
      intro s hs
      exact congrArg firstPhysicalSliceEnergy
        (actualJet_eq_finiteCutoffPoissonJet ha g N i s)]
    have h :=
      sum_physical_energy_le
        (κ := Unit) ha hC hjet (g i) N
    simpa using h
  calc
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
        ∑ i : Fin r, 15 * C ^ 2 *
          ‖conjugateSymmetricFiniteHsInclusion
            (κ := Unit) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hi i
    _ = 15 * C ^ 2 * ∑ i : Fin r,
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := Unit) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = 15 * C ^ 2 *
        ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
      rw [norm_data_sq]
      apply congrArg (fun x : ℝ ↦ 15 * C ^ 2 * x)
      apply Finset.sum_congr rfl
      intro i hi
      rw [inclusion_apply]

/-- The bound uses the actual classical value and first derivatives. -/
theorem sum_classical_energy_le
    {r : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (g : Data r (3 / 2)) (N : ℕ) :
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
      classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s) ≤
      15 * C ^ 2 *
        ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
  rw [show (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
      classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s) =
      ∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s) by
    apply Finset.sum_congr rfl
    intro i hi
    apply intervalIntegral.integral_congr
    intro s hs
    exact (firstPhysicalSliceEnergy_actualJet_eq
      (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s).symm]
  exact sum_actual_jet_energy_le
    ha hC hjet g N

/-- One constant controls each compact physical window at boundary H¹ᐟ² regularity. -/
theorem exists_compact_energy_bound
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        D * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
  obtain ⟨n, hn, hsub⟩ := exists_nat_window_cover hK
    (mul_pos hscale Real.pi_pos)
  obtain ⟨C, hC, hjet⟩ := exists_collarCutoff_jet_bound ha
  let A : ℝ := n * (2 * Real.pi * scale) * (1 + scale⁻¹ ^ 2)
  let D : ℝ := A * (15 * C ^ 2)
  refine ⟨D, by dsimp [D, A]; positivity, fun g N ↦ ?_⟩
  have hslice (i : Fin r) (s : ℝ) :
      compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s ≤
        A * classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s := by
    exact compactClassicalScaledFirstSliceEnergy_le
      (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i)
      hscale s n hsub
  have hleft (i : Fin r) : IntervalIntegrable
      (compactClassicalScaledFirstSliceEnergy scale K
        (unscaledFinitePoisson ha g N i)) volume 0 a :=
    (compactClassicalScaledFirstSliceEnergy_continuous
      (unscaledFinitePoisson_smooth ha g N i) scale hK).intervalIntegrable 0 a
  have hright (i : Fin r) : IntervalIntegrable
      (fun s ↦ A * classicalFirstSliceEnergy
        (unscaledFinitePoisson ha g N i) s) volume 0 a := by
    have hc : Continuous (fun s ↦ classicalFirstSliceEnergy
        (unscaledFinitePoisson ha g N i) s) := by
      rw [show (fun s ↦ classicalFirstSliceEnergy
          (unscaledFinitePoisson ha g N i) s) =
          fun s ↦ firstPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s) by
        funext s
        rw [← firstPhysicalSliceEnergy_actualJet_eq
          (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s,
          actualJet_eq_finiteCutoffPoissonJet ha g N i s]]
      exact continuous_firstPhysicalSliceEnergy_finiteCutoffPoissonJet
        ha (g i) () N
    exact (hc.const_mul A).intervalIntegrable 0 a
  have hi (i : Fin r) :
      (∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        A * ∫ s in (0 : ℝ)..a,
          classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..a, A * classicalFirstSliceEnergy
          (unscaledFinitePoisson ha g N i) s :=
        intervalIntegral.integral_mono_on ha.le (hleft i) (hright i)
          (fun s hs ↦ hslice i s)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  calc
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        ∑ i : Fin r, A * ∫ s in (0 : ℝ)..a,
          classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s :=
      Finset.sum_le_sum fun i _ ↦ hi i
    _ = A * (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s) := by
      rw [Finset.mul_sum]
    _ ≤ A * (15 * C ^ 2 *
        ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2) := by
      gcongr
      exact sum_classical_energy_le
        ha hC hjet g N
    _ = D * ‖inclusion r (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
      simp only [D]
      ring

end SteklovLean.ProductCollarPoissonHalfEnergy

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.weighted_firstJetModeEnergy_le_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.weighted_firstJetModeEnergy_le_full

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.cutoff_mode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.cutoff_mode_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.finite_mode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.finite_mode_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.tsum_mode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.tsum_mode_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.sum_physical_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.sum_physical_energy_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.sum_actual_jet_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.sum_actual_jet_energy_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.sum_classical_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.sum_classical_energy_le

/-- info: 'SteklovLean.ProductCollarPoissonHalfEnergy.exists_compact_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarPoissonHalfEnergy.exists_compact_energy_bound

end AxiomCheck
