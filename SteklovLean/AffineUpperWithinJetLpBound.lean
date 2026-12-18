module

public import SteklovLean.FullChartBoundaryDominantReconstruction
public import SteklovLean.HalfSpacePlateauJetMultiplier

@[expose] public section

/-!
# Affine pullback bounds from the upper-half-plane jet energy

The full one-sided seven-slot energy controls each ordered second reading.
After an arbitrary affine chart change, the same component controls its Haar
`L²` pullback on every source set whose affine image lies in the physical
half-plane.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace SteklovLean.AffineUpperWithinJetLpBound

open GenuineWeakW22 AffineHaarWeakTransport
open FullChartBoundaryDominantReconstruction
open HalfSpaceW22Extension HalfSpaceWithinGreen
open HalfSpaceWithinApprox
open HalfSpacePlateauJetMultiplier

set_option autoImplicit false

/-- Each ordered one-sided second derivative is bounded by the square root
of the complete upper-half-plane seven-slot energy. -/
theorem weakLpTerm_withinSecond_le_sqrt_upperWithinJetLpEnergy
    (q : CoordinatePlane → ℝ) (i j : Fin 2) :
    weakLpTerm (withinPartial (withinPartial q i) j)
        (volume.restrict upperHalfPlane) ≤
      Real.sqrt (upperWithinJetLpEnergy q) := by
  let s : ℝ := weakLpTerm (withinPartial (withinPartial q i) j)
    (volume.restrict upperHalfPlane)
  have hs : 0 ≤ s := by
    dsimp only [s, weakLpTerm]
    exact ENNReal.toReal_nonneg
  have hvalue : 0 ≤
      weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 := sq_nonneg _
  have hfirst : 0 ≤ ∑ k : Fin 2,
      weakLpTerm (withinPartial q k) (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner (k : Fin 2) : 0 ≤ ∑ l : Fin 2,
      weakLpTerm (withinPartial (withinPartial q k) l)
        (volume.restrict upperHalfPlane) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsInner : s ^ 2 ≤ ∑ l : Fin 2,
      weakLpTerm (withinPartial (withinPartial q i) l)
        (volume.restrict upperHalfPlane) ^ 2 := by
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg
      (weakLpTerm (withinPartial (withinPartial q i) l)
        (volume.restrict upperHalfPlane))) (Finset.mem_univ j)
  have hsSecond : s ^ 2 ≤ ∑ k : Fin 2, ∑ l : Fin 2,
      weakLpTerm (withinPartial (withinPartial q k) l)
        (volume.restrict upperHalfPlane) ^ 2 :=
    hsInner.trans (Finset.single_le_sum (fun k _ ↦ hinner k) (Finset.mem_univ i))
  have hsEnergy : s ^ 2 ≤ upperWithinJetLpEnergy q := by
    unfold upperWithinJetLpEnergy
    change s ^ 2 ≤
      weakLpTerm q (volume.restrict upperHalfPlane) ^ 2 +
        (∑ k : Fin 2,
          weakLpTerm (withinPartial q k) (volume.restrict upperHalfPlane) ^ 2) +
        ∑ k : Fin 2, ∑ l : Fin 2,
          weakLpTerm (withinPartial (withinPartial q k) l)
            (volume.restrict upperHalfPlane) ^ 2
    linarith
  have henergy : 0 ≤ upperWithinJetLpEnergy q :=
    hsEnergy.trans' (sq_nonneg s)
  change s ≤ Real.sqrt (upperWithinJetLpEnergy q)
  calc
    s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ Real.sqrt (upperWithinJetLpEnergy q) := Real.sqrt_le_sqrt hsEnergy

/-- Pulling one ordered second reading back through an affine chart costs
only the exact Haar Jacobian factor and the square root of the complete
upper-half-plane jet energy. -/
theorem weakLpTerm_affineWithinSecond_le_sqrt_upperWithinJetLpEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃L[ℝ] CoordinatePlane) (a : CoordinatePlane)
    {S : Set E} (q : CoordinatePlane → ℝ)
    (hq : ContDiffOn ℝ 2 q upperHalfPlane) (hqc : HasCompactSupport q)
    (hTS : affine L a '' S ⊆ upperHalfPlane) (i j : Fin 2) :
    weakLpTerm
        ((withinPartial (withinPartial q i) j) ∘ affine L a)
        (μ.restrict S) ≤
      (haarFactor μ volume L).toReal ^ (1 / (2 : ℝ)) *
        Real.sqrt (upperWithinJetLpEnergy q) := by
  let q2 := withinPartial (withinPartial q i) j
  let T := affine L a
  have hq2 : MemLp q2 2 (volume.restrict upperHalfPlane) :=
    memLp_withinPartial (contDiffOn_withinPartial hq i)
      (hasCompactSupport_withinPartial hqc i) j 2
  have hcomp : (q2 ∘ T) ∘ T.symm = q2 := by
    funext x
    exact congrArg q2 (T.apply_symm_apply x)
  have htarget : MemLp ((q2 ∘ T) ∘ T.symm) 2
      (volume.restrict upperHalfPlane) := by
    rw [hcomp]
    exact hq2
  have htransport := weakLpTerm_restrict_le_affine_of_target
    μ volume L a hTS (q2 ∘ T) htarget
  rw [hcomp] at htransport
  calc
    weakLpTerm (q2 ∘ T) (μ.restrict S) ≤
        (haarFactor μ volume L).toReal ^ (1 / (2 : ℝ)) *
          weakLpTerm q2 (volume.restrict upperHalfPlane) := by
      simpa only [T, q2] using htransport
    _ ≤ (haarFactor μ volume L).toReal ^ (1 / (2 : ℝ)) *
          Real.sqrt (upperWithinJetLpEnergy q) := by
      exact mul_le_mul_of_nonneg_left
        (weakLpTerm_withinSecond_le_sqrt_upperWithinJetLpEnergy q i j) (by positivity)

#print axioms weakLpTerm_withinSecond_le_sqrt_upperWithinJetLpEnergy
#print axioms weakLpTerm_affineWithinSecond_le_sqrt_upperWithinJetLpEnergy

end SteklovLean.AffineUpperWithinJetLpBound
