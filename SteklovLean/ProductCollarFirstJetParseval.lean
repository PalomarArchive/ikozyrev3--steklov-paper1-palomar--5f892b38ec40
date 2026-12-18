module

public import SteklovLean.FinitePoissonCircleJetIdentification
public import SteklovLean.ProductCollarPoissonFirstJetEstimate

@[expose] public section

/-!
# First-jet Parseval identity for finite collar Poisson fields

This is the lower-order physical counterpart of the existing six-slot H²
Parseval theorem.  It keeps only value, tangential derivative, and normal
derivative, exactly the slots entering the plateau Laplacian remainder.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SteklovLean.ProductCollarFirstJetParseval

open BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale
open ProductCollarFullH2Parseval
open ProductCollarFinitePoissonField
open ProductCollarFiniteCutoffPhysicalEnergy
open ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet
open ProductCollarPoissonFirstJetEstimate

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- Physical circle `L²` energy of the value and two first derivatives. -/
def firstPhysicalSliceEnergy (J : ActualCircleH2Jet) : ℝ :=
  (∫ x, ‖J.value x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.tangential x‖ ^ 2 ∂AddCircle.haarAddCircle) +
    (∫ x, ‖J.normal x‖ ^ 2 ∂AddCircle.haarAddCircle)

/-- First-jet Fourier density of one mode. -/
def firstSliceModeDensity (c cnormal : ℤ → ℂ) (n : ℤ) : ℝ :=
  (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2 + ‖cnormal n‖ ^ 2

/-- For the finite Poisson jet, physical first-jet energy is exactly the
finite sum of its coefficient densities. -/
theorem firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) :
    firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t) =
      ∑ n ∈ frequencyWindow N,
        firstSliceModeDensity
          (fun m ↦ finiteCutoffPoissonCoeff ha f k N m t)
          (fun m ↦ deriv (finiteCutoffPoissonCoeff ha f k N m) t) n := by
  let P := finiteCutoffPoissonJet ha f k N
  let c : ℤ → ℂ := fun n ↦ finiteCutoffPoissonCoeff ha f k N n t
  let cn : ℤ → ℂ := fun n ↦ deriv (finiteCutoffPoissonCoeff ha f k N n) t
  have R := P.readings t
  have hv := tsum_sq_value_eq (P.slice t) R
  have ht := tsum_sq_tangential_eq (P.slice t) R
  have hn := tsum_sq_normal_eq (P.slice t) R
  have hvfin : (∑' n : ℤ, ‖c n‖ ^ 2) = ∑ n ∈ frequencyWindow N, ‖c n‖ ^ 2 := by
    apply tsum_eq_sum
    intro n hnmem
    simp [c, finiteCutoffPoissonCoeff, hnmem]
  have htfin : (∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2) =
      ∑ n ∈ frequencyWindow N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    apply tsum_eq_sum
    intro n hnmem
    simp [c, finiteCutoffPoissonCoeff, hnmem]
  have hnfin : (∑' n : ℤ, ‖cn n‖ ^ 2) = ∑ n ∈ frequencyWindow N, ‖cn n‖ ^ 2 := by
    apply tsum_eq_sum
    intro n hnmem
    simp [cn, finiteCutoffPoissonCoeff_deriv, hnmem]
  unfold firstPhysicalSliceEnergy
  rw [← hv, ← ht, ← hn]
  change (∑' n : ℤ, ‖c n‖ ^ 2) +
      (∑' n : ℤ, (n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
      (∑' n : ℤ, ‖cn n‖ ^ 2) = _
  rw [hvfin, htfin, hnfin]
  simp only [firstSliceModeDensity, c, cn, Finset.sum_add_distrib, add_mul, one_mul]

/-- The three-slot physical energy of a finite Poisson jet is continuous in
the normal collar coordinate. -/
theorem continuous_firstPhysicalSliceEnergy_finiteCutoffPoissonJet
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) :
    Continuous (fun t ↦
      firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) := by
  rw [show (fun t ↦
      firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) =
      fun t ↦ ∑ n ∈ frequencyWindow N,
        firstSliceModeDensity
          (fun m ↦ finiteCutoffPoissonCoeff ha f k N m t)
          (fun m ↦ deriv (finiteCutoffPoissonCoeff ha f k N m) t) n by
    funext t
    exact firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum ha f k N t]
  apply continuous_finsetSum
  intro n hn
  let c := finiteCutoffPoissonCoeff ha f k N n
  have hc : ContDiff ℝ 2 c := finiteCutoffPoissonCoeff_contDiff_two ha f k N n
  change Continuous (fun t : ℝ ↦
    (1 + (n : ℝ) ^ 2) * ‖c t‖ ^ 2 + ‖deriv c t‖ ^ 2)
  exact (continuous_const.mul (hc.continuous.norm.pow 2)).add
    ((hc.continuous_deriv (by norm_num)).norm.pow 2)

/-- One integrated finite first-jet density is the coefficient mode energy
defined in `ProductCollarPoissonFirstJetEstimate`. -/
theorem integral_firstSliceModeDensity_finiteCutoffPoissonJet
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) (n : ℤ) :
    (∫ t in (0 : ℝ)..a,
      firstSliceModeDensity
        (fun m ↦ finiteCutoffPoissonCoeff ha f k N m t)
        (fun m ↦ deriv (finiteCutoffPoissonCoeff ha f k N m) t) n) =
      firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
  rfl

/-- Integrated physical first-jet energy equals the finite sum of coefficient
mode energies. -/
theorem integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum
    {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ) (N : ℕ) :
    (∫ t in (0 : ℝ)..a,
      firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) =
      ∑ n ∈ frequencyWindow N,
        firstJetModeEnergy a (finiteCutoffPoissonCoeff ha f k N) n := by
  rw [show (fun t ↦ firstPhysicalSliceEnergy
      ((finiteCutoffPoissonJet ha f k N).slice t)) =
      fun t ↦ ∑ n ∈ frequencyWindow N,
        firstSliceModeDensity
          (fun m ↦ finiteCutoffPoissonCoeff ha f k N m t)
          (fun m ↦ deriv (finiteCutoffPoissonCoeff ha f k N m) t) n by
    funext t
    exact firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum ha f k N t]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    exact integral_firstSliceModeDensity_finiteCutoffPoissonJet ha f k N n
  · intro n hn
    let c := finiteCutoffPoissonCoeff ha f k N n
    have hc : ContDiff ℝ 2 c := finiteCutoffPoissonCoeff_contDiff_two ha f k N n
    change IntervalIntegrable (fun t : ℝ ↦
      (1 + (n : ℝ) ^ 2) * ‖c t‖ ^ 2 + ‖deriv c t‖ ^ 2) volume 0 a
    exact ((continuous_const.mul (hc.continuous.norm.pow 2)).add
      ((hc.continuous_deriv (by norm_num)).norm.pow 2)).intervalIntegrable 0 a

/-- Summing the physical first-jet energy over all boundary components gives
the uniform boundary `H¹` estimate for the finite Poisson approximants. -/
theorem sum_integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_le_boundaryH1Norm
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (f : B32 κ) (N : ℕ) :
    (∑ k : κ, ∫ t in (0 : ℝ)..a,
      firstPhysicalSliceEnergy ((finiteCutoffPoissonJet ha f k N).slice t)) ≤
      5 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 := by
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
    _ ≤ 5 * a * C ^ 2 *
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := κ) (by norm_num : (1 : ℝ) ≤ 3 / 2) f‖ ^ 2 :=
      tsum_firstJetModeEnergy_finiteCutoffPoissonCoeff_le_boundaryH1Norm
        ha hC hjet f N

end SteklovLean.ProductCollarFirstJetParseval

section AxiomCheck

/-- info: 'SteklovLean.ProductCollarFirstJetParseval.firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFirstJetParseval.firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum

/-- info: 'SteklovLean.ProductCollarFirstJetParseval.continuous_firstPhysicalSliceEnergy_finiteCutoffPoissonJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFirstJetParseval.continuous_firstPhysicalSliceEnergy_finiteCutoffPoissonJet

/-- info: 'SteklovLean.ProductCollarFirstJetParseval.integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFirstJetParseval.integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum

/-- info: 'SteklovLean.ProductCollarFirstJetParseval.sum_integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_le_boundaryH1Norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ProductCollarFirstJetParseval.sum_integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_le_boundaryH1Norm

end AxiomCheck
