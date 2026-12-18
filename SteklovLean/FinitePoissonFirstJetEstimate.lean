module

public import SteklovLean.ProductCollarFirstJetParseval
public import SteklovLean.FinitePoissonCircleJetIdentification

@[expose] public section

/-!
# Physical first-jet estimate for the literal finite Poisson scalars

The coefficient estimate is transferred here to the actual smooth periodic
coordinate-plane functions used by the full-chart Poisson construction.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff

namespace SteklovLean.FinitePoissonFirstJetEstimate

open BoundaryCircle
open BoundaryCircle.ActualBoundarySobolevScale
open FiniteCircleSobolevSynthesis
open FullChartPhysicalSobolevSpace
open FullChartH32PoissonApproximation
open FinitePoissonClassicalJet
open FinitePoissonCircleJetIdentification
open ProductCollarFinitePoissonField
open ProductCollarPoissonCutoff
open ProductCollarPoissonCutoffJet
open ProductCollarFiniteCutoffPhysicalEnergy
open ProductCollarFirstJetParseval
open SmoothPeriodicPlaneJet
open SmoothPeriodicCircleJet

/-- Circle integral of the value and the two classical first coordinate
derivatives of a periodic plane scalar. -/
def classicalFirstSliceEnergy (f : HalfSpaceW22Extension.CoordinatePlane → ℝ)
    (s : ℝ) : ℝ :=
  sliceL2Energy f s + sliceL2Energy (coordDeriv f 1) s +
    sliceL2Energy (coordDeriv f 0) s

/-- The three-slot actual circle jet is exactly the classical first-jet slice
energy of the underlying smooth periodic scalar. -/
theorem firstPhysicalSliceEnergy_actualJet_eq
    {f : HalfSpaceW22Extension.CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    firstPhysicalSliceEnergy (actualJet hf hp s) =
      classicalFirstSliceEnergy f s := by
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hperiodic (i : Fin 2) :
      TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  simp only [firstPhysicalSliceEnergy, actualJet, classicalFirstSliceEnergy]
  rw [integral_sq_circleLp hf hp s,
    integral_sq_circleLp (hsmooth 1) (hperiodic 1) s,
    integral_sq_circleLp (hsmooth 0) (hperiodic 0) s]

/-- The literal smooth periodic Poisson scalar has exactly the first-jet
physical energy of the synthesized finite Fourier jet. -/
theorem integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_eq_sum
    {r : ℕ} {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) :
    (∫ s in (0 : ℝ)..a,
      firstPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) =
      ∑ n ∈ frequencyWindow N,
        ProductCollarPoissonFirstJetEstimate.firstJetModeEnergy a
          (finiteCutoffPoissonCoeff ha (g i) () N) n := by
  calc
    _ = ∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact congrArg firstPhysicalSliceEnergy
        (actualJet_eq_finiteCutoffPoissonJet ha g N i s)
    _ = _ :=
      integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_eq_sum
        ha (g i) () N

/-- The sum of the genuine first-jet physical energies of all literal local
Poisson scalars is uniformly controlled by the finite-family `H¹` norm. -/
theorem sum_integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_le
    {r : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (g : Data r (3 / 2)) (N : ℕ) :
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
      firstPhysicalSliceEnergy
        (actualJet (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
      5 * a * C ^ 2 *
        ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
  have hi (i : Fin r) :
      (∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
        5 * a * C ^ 2 *
          ‖conjugateSymmetricFiniteHsInclusion
            (κ := Unit) (by norm_num : (1 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 := by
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
      sum_integral_firstPhysicalSliceEnergy_finiteCutoffPoissonJet_le_boundaryH1Norm
        (κ := Unit) ha hC hjet (g i) N
    simpa using h
  calc
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        firstPhysicalSliceEnergy
          (actualJet (unscaledFinitePoisson_smooth ha g N i)
            (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s)) ≤
        ∑ i : Fin r, 5 * a * C ^ 2 *
          ‖conjugateSymmetricFiniteHsInclusion
            (κ := Unit) (by norm_num : (1 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hi i
    _ = 5 * a * C ^ 2 * ∑ i : Fin r,
        ‖conjugateSymmetricFiniteHsInclusion
          (κ := Unit) (by norm_num : (1 : ℝ) ≤ 3 / 2) (g i)‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = 5 * a * C ^ 2 *
        ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
      rw [norm_data_sq]
      apply congrArg (fun x : ℝ ↦ 5 * a * C ^ 2 * x)
      apply Finset.sum_congr rfl
      intro i hi
      rw [inclusion_apply]

/-- The same estimate written entirely for the literal classical value and
first derivatives of the finite Poisson coordinate scalars. -/
theorem sum_integral_classicalFirstSliceEnergy_unscaledFinitePoisson_le
    {r : ℕ} {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hjet : ∀ t : ℝ, |collarCutoff ha t| ≤ C ∧
      |collarCutoffDeriv ha t| ≤ C ∧ |collarCutoffSecondDeriv ha t| ≤ C)
    (g : Data r (3 / 2)) (N : ℕ) :
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
      classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s) ≤
      5 * a * C ^ 2 *
        ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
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
  exact sum_integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_le
    ha hC hjet g N

end SteklovLean.FinitePoissonFirstJetEstimate

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonFirstJetEstimate.integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstJetEstimate.integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_eq_sum

/-- info: 'SteklovLean.FinitePoissonFirstJetEstimate.sum_integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstJetEstimate.sum_integral_firstPhysicalSliceEnergy_actualJet_unscaledFinitePoisson_le

/-- info: 'SteklovLean.FinitePoissonFirstJetEstimate.firstPhysicalSliceEnergy_actualJet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstJetEstimate.firstPhysicalSliceEnergy_actualJet_eq

/-- info: 'SteklovLean.FinitePoissonFirstJetEstimate.sum_integral_classicalFirstSliceEnergy_unscaledFinitePoisson_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstJetEstimate.sum_integral_classicalFirstSliceEnergy_unscaledFinitePoisson_le

end AxiomCheck
