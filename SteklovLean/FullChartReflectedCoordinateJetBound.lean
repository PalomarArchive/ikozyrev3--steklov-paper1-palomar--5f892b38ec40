module

public import SteklovLean.FullChartPoissonCarrierCoordinateJet
public import SteklovLean.HalfSpaceW22LpExtensionOperator
public import SteklovLean.SevenSlotL2Multiplier

@[expose] public section

/-!
# Quantitative reflection of a matched boundary coordinate jet

The physical boundary-chart estimate is stated in terms of the whole-plane norms of the
reflected value, first, and ordered second coordinate slots.  This file bounds exactly that
seven-term expression by the one-sided complete-jet energy.  The only identification hypothesis
is equality almost everywhere on the physical half-plane, so the result applies directly to the
genuine Poisson carrier coordinate jet.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace SteklovLean.FullChartReflectedCoordinateJetBound

open HalfSpaceW22Extension HalfSpaceW22LpExtensionOperator
open HalfSpaceWithinGreen HalfSpacePlateauJetMultiplier
open FullChartPoissonCarrierCoordinateJet
open SevenSlotL2Multiplier

abbrev PlaneJet := PlaneL2 × (Fin 2 → PlaneL2) × (Fin 2 → Fin 2 → PlaneL2)

/-- Sum of the seven squared whole-plane norms after applying the seam-cancelling reflection
with the derivative order appropriate to each coordinate slot. -/
def reflectedCoordinateJetSqEnergy (J : PlaneJet) : ℝ :=
  ‖reflectedLp 0 J.1‖ ^ 2 +
    (∑ i : Fin 2, ‖reflectedLp (normalMultiplicity₁ i) (J.2.1 i)‖ ^ 2) +
    ∑ i : Fin 2, ∑ j : Fin 2,
      ‖reflectedLp (normalMultiplicity₂ i j) (J.2.2 i j)‖ ^ 2

/-- The seven reflected norms in the order used by the physical `W²,²` estimate: value,
ordered second slots, then first slots. -/
def reflectedCoordinateJetNormSum (J : PlaneJet) : ℝ :=
  ‖reflectedLp 0 J.1‖ +
    (∑ i : Fin 2, ∑ j : Fin 2,
      ‖reflectedLp (normalMultiplicity₂ i j) (J.2.2 i j)‖) +
    ∑ i : Fin 2, ‖reflectedLp (normalMultiplicity₁ i) (J.2.1 i)‖

/-- Sum of the squared operator constants occurring in the seven reflected slots. -/
def sevenReflectionConstantSq : ℝ :=
  3 * (reflectedJetL2Constant 0).toReal ^ 2 +
    3 * (reflectedJetL2Constant 1).toReal ^ 2 +
    (reflectedJetL2Constant 2).toReal ^ 2

/-- A coarse common bound for every reflection constant of order at most
two. -/
def reflectionOrderTwoConstant : ℝ :=
  (reflectedJetL2Constant 0).toReal +
    (reflectedJetL2Constant 1).toReal +
    (reflectedJetL2Constant 2).toReal

theorem reflectionOrderTwoConstant_nonneg : 0 ≤ reflectionOrderTwoConstant := by
  unfold reflectionOrderTwoConstant
  positivity

theorem sevenReflectionConstantSq_nonneg : 0 ≤ sevenReflectionConstantSq := by
  unfold sevenReflectionConstantSq
  positivity

/-- Almost-everywhere identification of the actual coordinate jet with a one-sided scalar jet
turns the seven reflection bounds into one bound by the complete upper-half-plane jet energy. -/
theorem reflectedCoordinateJetSqEnergy_le_upperWithinJetLpEnergy
    {J : PlaneJet} {q : CoordinatePlane → ℝ}
    (hmatch : CoordinateJetMatchesWithin J q) :
    reflectedCoordinateJetSqEnergy J ≤
      sevenReflectionConstantSq * upperWithinJetLpEnergy q := by
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] q :=
    hmatch.mono fun x hx ↦ hx.1
  have hfirst (i : Fin 2) :
      (J.2.1 i : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
        withinPartial q i :=
    hmatch.mono fun x hx ↦ hx.2.1 i
  have hsecond (i j : Fin 2) :
      (J.2.2 i j : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
        withinPartial (withinPartial q i) j :=
    hmatch.mono fun x hx ↦ hx.2.2 i j
  have hbv := norm_reflectedLp_sq_le_upper 0 J.1
  have hbfirst (i : Fin 2) :=
    norm_reflectedLp_sq_le_upper (normalMultiplicity₁ i) (J.2.1 i)
  have hbsecond (i j : Fin 2) :=
    norm_reflectedLp_sq_le_upper (normalMultiplicity₂ i j) (J.2.2 i j)
  rw [eLpNorm_congr_ae hv] at hbv
  have hf0 := hbfirst (0 : Fin 2)
  have hf1 := hbfirst (1 : Fin 2)
  have hs00 := hbsecond (0 : Fin 2) (0 : Fin 2)
  have hs01 := hbsecond (0 : Fin 2) (1 : Fin 2)
  have hs10 := hbsecond (1 : Fin 2) (0 : Fin 2)
  have hs11 := hbsecond (1 : Fin 2) (1 : Fin 2)
  rw [eLpNorm_congr_ae (hfirst 0)] at hf0
  rw [eLpNorm_congr_ae (hfirst 1)] at hf1
  rw [eLpNorm_congr_ae (hsecond 0 0)] at hs00
  rw [eLpNorm_congr_ae (hsecond 0 1)] at hs01
  rw [eLpNorm_congr_ae (hsecond 1 0)] at hs10
  rw [eLpNorm_congr_ae (hsecond 1 1)] at hs11
  simp only [reflectedCoordinateJetSqEnergy, upperWithinJetLpEnergy,
    sevenReflectionConstantSq, Fin.sum_univ_two] at ⊢
  norm_num [normalMultiplicity₁, normalMultiplicity₂] at hf0 hf1 hs00 hs01 hs10 hs11 ⊢
  have hC0 : 0 ≤ (reflectedJetL2Constant 0).toReal ^ 2 := sq_nonneg _
  have hC1 : 0 ≤ (reflectedJetL2Constant 1).toReal ^ 2 := sq_nonneg _
  have hC2 : 0 ≤ (reflectedJetL2Constant 2).toReal ^ 2 := sq_nonneg _
  have hv0 : 0 ≤ (eLpNorm q 2 (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hf00 : 0 ≤ (eLpNorm (withinPartial q 0) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hf10 : 0 ≤ (eLpNorm (withinPartial q 1) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hs000 : 0 ≤ (eLpNorm (withinPartial (withinPartial q 0) 0) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hs010 : 0 ≤ (eLpNorm (withinPartial (withinPartial q 0) 1) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hs100 : 0 ≤ (eLpNorm (withinPartial (withinPartial q 1) 0) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  have hs110 : 0 ≤ (eLpNorm (withinPartial (withinPartial q 1) 1) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2 := sq_nonneg _
  nlinarith

/-- The sum of all seven reflected norms is bounded linearly by the
one-sided seven-slot extended `L²` size of any matched jet. -/
theorem reflectedCoordinateJetNormSum_le_upperSevenSlot
    {J : PlaneJet} {q : CoordinatePlane → ℝ}
    (hmatch : CoordinateJetMatchesWithin J q) :
    reflectedCoordinateJetNormSum J ≤
      7 * reflectionOrderTwoConstant *
        (sevenSlotELpNorm q (fun i ↦ withinPartial q i)
          (fun i j ↦ withinPartial (withinPartial q i) j)
          (volume.restrict upperHalfPlane)).toReal := by
  let ν := volume.restrict upperHalfPlane
  let S := sevenSlotELpNorm q (fun i ↦ withinPartial q i)
    (fun i j ↦ withinPartial (withinPartial q i) j) ν
  let T := S.toReal
  have hv : (J.1 : CoordinatePlane → ℝ) =ᵐ[ν] q :=
    hmatch.mono fun _ hx ↦ hx.1
  have hg (i : Fin 2) : (J.2.1 i : CoordinatePlane → ℝ) =ᵐ[ν]
      withinPartial q i := hmatch.mono fun _ hx ↦ hx.2.1 i
  have hh (i j : Fin 2) : (J.2.2 i j : CoordinatePlane → ℝ) =ᵐ[ν]
      withinPartial (withinPartial q i) j := hmatch.mono fun _ hx ↦ hx.2.2 i j
  have hvtop : eLpNorm q 2 ν ≠ ⊤ := by
    rw [← eLpNorm_congr_ae hv]
    exact ((Lp.memLp J.1).restrict upperHalfPlane).eLpNorm_ne_top
  have hgtop (i : Fin 2) : eLpNorm (withinPartial q i) 2 ν ≠ ⊤ := by
    rw [← eLpNorm_congr_ae (hg i)]
    exact ((Lp.memLp (J.2.1 i)).restrict upperHalfPlane).eLpNorm_ne_top
  have hhtop (i j : Fin 2) :
      eLpNorm (withinPartial (withinPartial q i) j) 2 ν ≠ ⊤ := by
    rw [← eLpNorm_congr_ae (hh i j)]
    exact ((Lp.memLp (J.2.2 i j)).restrict upperHalfPlane).eLpNorm_ne_top
  have hStop : S ≠ ⊤ := by
    dsimp only [S, sevenSlotELpNorm]
    simp only [Fin.sum_univ_two]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2
        ⟨hvtop, ENNReal.add_ne_top.2 ⟨hgtop 0, hgtop 1⟩⟩,
        ENNReal.add_ne_top.2
          ⟨ENNReal.add_ne_top.2 ⟨hhtop 0 0, hhtop 0 1⟩,
            ENNReal.add_ne_top.2 ⟨hhtop 1 0, hhtop 1 1⟩⟩⟩
  have hvS : eLpNorm q 2 ν ≤ S := by
    dsimp only [S, sevenSlotELpNorm]
    exact le_add_right (le_add_right (le_refl _))
  have hgS (i : Fin 2) : eLpNorm (withinPartial q i) 2 ν ≤ S := by
    dsimp only [S, sevenSlotELpNorm]
    exact le_add_right (le_add_left
      (Finset.single_le_sum
        (fun k _ ↦ (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (withinPartial q k) 2 ν))
        (Finset.mem_univ i)))
  have hhS (i j : Fin 2) :
      eLpNorm (withinPartial (withinPartial q i) j) 2 ν ≤ S := by
    dsimp only [S, sevenSlotELpNorm]
    apply le_add_left
    exact (Finset.single_le_sum
      (fun l _ ↦ (bot_le : (0 : ℝ≥0∞) ≤
        eLpNorm (withinPartial (withinPartial q i) l) 2 ν))
      (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            (bot_le : (0 : ℝ≥0∞) ≤
              eLpNorm (withinPartial (withinPartial q k) l) 2 ν))
          (Finset.mem_univ i))
  have hvT : (eLpNorm q 2 ν).toReal ≤ T := ENNReal.toReal_mono hStop hvS
  have hgT (i : Fin 2) : (eLpNorm (withinPartial q i) 2 ν).toReal ≤ T :=
    ENNReal.toReal_mono hStop (hgS i)
  have hhT (i j : Fin 2) :
      (eLpNorm (withinPartial (withinPartial q i) j) 2 ν).toReal ≤ T :=
    ENNReal.toReal_mono hStop (hhS i j)
  let B := reflectionOrderTwoConstant * T
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ (reflectedJetL2Constant 0).toReal := ENNReal.toReal_nonneg
  have hC1 : 0 ≤ (reflectedJetL2Constant 1).toReal := ENNReal.toReal_nonneg
  have hC2 : 0 ≤ (reflectedJetL2Constant 2).toReal := ENNReal.toReal_nonneg
  have hC0le : (reflectedJetL2Constant 0).toReal ≤ reflectionOrderTwoConstant := by
    unfold reflectionOrderTwoConstant
    linarith
  have hC1le : (reflectedJetL2Constant 1).toReal ≤ reflectionOrderTwoConstant := by
    unfold reflectionOrderTwoConstant
    linarith
  have hC2le : (reflectedJetL2Constant 2).toReal ≤ reflectionOrderTwoConstant := by
    unfold reflectionOrderTwoConstant
    linarith
  have hbv : ‖reflectedLp 0 J.1‖ ≤ B := by
    have H := norm_reflectedLp_le_upper 0 J.1
    rw [eLpNorm_congr_ae hv] at H
    exact H.trans (mul_le_mul hC0le hvT ENNReal.toReal_nonneg
      (reflectionOrderTwoConstant_nonneg))
  have hbg (i : Fin 2) : ‖reflectedLp (normalMultiplicity₁ i) (J.2.1 i)‖ ≤ B := by
    have H := norm_reflectedLp_le_upper (normalMultiplicity₁ i) (J.2.1 i)
    rw [eLpNorm_congr_ae (hg i)] at H
    fin_cases i
    · norm_num [normalMultiplicity₁] at H ⊢
      exact H.trans (mul_le_mul hC1le (hgT 0) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
    · norm_num [normalMultiplicity₁] at H ⊢
      exact H.trans (mul_le_mul hC0le (hgT 1) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
  have hbh (i j : Fin 2) :
      ‖reflectedLp (normalMultiplicity₂ i j) (J.2.2 i j)‖ ≤ B := by
    have H := norm_reflectedLp_le_upper (normalMultiplicity₂ i j) (J.2.2 i j)
    rw [eLpNorm_congr_ae (hh i j)] at H
    fin_cases i <;> fin_cases j
    · norm_num [normalMultiplicity₂] at H ⊢
      exact H.trans (mul_le_mul hC2le (hhT 0 0) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
    · norm_num [normalMultiplicity₂] at H ⊢
      exact H.trans (mul_le_mul hC1le (hhT 0 1) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
    · norm_num [normalMultiplicity₂] at H ⊢
      exact H.trans (mul_le_mul hC1le (hhT 1 0) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
    · norm_num [normalMultiplicity₂] at H ⊢
      exact H.trans (mul_le_mul hC0le (hhT 1 1) ENNReal.toReal_nonneg
        (reflectionOrderTwoConstant_nonneg))
  simp only [reflectedCoordinateJetNormSum, Fin.sum_univ_two]
  rw [mul_assoc]
  change _ ≤ 7 * B
  linarith [hbg 0, hbg 1, hbh 0 0, hbh 0 1, hbh 1 0, hbh 1 1]

/-- Cauchy--Schwarz for the concrete seven reflected norms.  This is the exact norm sum on the
right-hand side of `FullChartBoundaryPhysicalEstimate.exists_w22_term_le`. -/
theorem reflectedCoordinateJetNormSum_sq_le_sqEnergy (J : PlaneJet) :
    reflectedCoordinateJetNormSum J ^ 2 ≤ 7 * reflectedCoordinateJetSqEnergy J := by
  simp only [reflectedCoordinateJetNormSum, reflectedCoordinateJetSqEnergy,
    Fin.sum_univ_two]
  let v := ‖reflectedLp 0 J.1‖
  let f0 := ‖reflectedLp (normalMultiplicity₁ 0) (J.2.1 0)‖
  let f1 := ‖reflectedLp (normalMultiplicity₁ 1) (J.2.1 1)‖
  let s00 := ‖reflectedLp (normalMultiplicity₂ 0 0) (J.2.2 0 0)‖
  let s01 := ‖reflectedLp (normalMultiplicity₂ 0 1) (J.2.2 0 1)‖
  let s10 := ‖reflectedLp (normalMultiplicity₂ 1 0) (J.2.2 1 0)‖
  let s11 := ‖reflectedLp (normalMultiplicity₂ 1 1) (J.2.2 1 1)‖
  change (v + (s00 + s01 + (s10 + s11)) + (f0 + f1)) ^ 2 ≤
    7 * (v ^ 2 + (f0 ^ 2 + f1 ^ 2) + (s00 ^ 2 + s01 ^ 2 + (s10 ^ 2 + s11 ^ 2)))
  nlinarith [sq_nonneg (v - f0), sq_nonneg (v - f1), sq_nonneg (v - s00),
    sq_nonneg (v - s01), sq_nonneg (v - s10), sq_nonneg (v - s11),
    sq_nonneg (f0 - f1), sq_nonneg (f0 - s00), sq_nonneg (f0 - s01),
    sq_nonneg (f0 - s10), sq_nonneg (f0 - s11), sq_nonneg (f1 - s00),
    sq_nonneg (f1 - s01), sq_nonneg (f1 - s10), sq_nonneg (f1 - s11),
    sq_nonneg (s00 - s01), sq_nonneg (s00 - s10), sq_nonneg (s00 - s11),
    sq_nonneg (s01 - s10), sq_nonneg (s01 - s11), sq_nonneg (s10 - s11)]

/-- Ready-to-use bridge from a quantitative one-sided jet bound to the square of the norm sum
appearing in the physical boundary-chart estimate. -/
theorem reflectedCoordinateJetNormSum_sq_le_of_upperWithinJetLpEnergy
    {J : PlaneJet} {q : CoordinatePlane → ℝ} {B X : ℝ}
    (hmatch : CoordinateJetMatchesWithin J q)
    (hupper : upperWithinJetLpEnergy q ≤ B * X ^ 2) :
    reflectedCoordinateJetNormSum J ^ 2 ≤
      7 * sevenReflectionConstantSq * B * X ^ 2 := by
  calc
    reflectedCoordinateJetNormSum J ^ 2 ≤ 7 * reflectedCoordinateJetSqEnergy J :=
      reflectedCoordinateJetNormSum_sq_le_sqEnergy J
    _ ≤ 7 * (sevenReflectionConstantSq * upperWithinJetLpEnergy q) := by
      gcongr
      exact reflectedCoordinateJetSqEnergy_le_upperWithinJetLpEnergy hmatch
    _ ≤ 7 * (sevenReflectionConstantSq * (B * X ^ 2)) := by
      gcongr
      exact sevenReflectionConstantSq_nonneg
    _ = 7 * sevenReflectionConstantSq * B * X ^ 2 := by ring

end SteklovLean.FullChartReflectedCoordinateJetBound

section AxiomCheck

/-- info: 'SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_le_upperSevenSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_le_upperSevenSlot

/-- info: 'SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetSqEnergy_le_upperWithinJetLpEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetSqEnergy_le_upperWithinJetLpEnergy

/-- info: 'SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_sq_le_sqEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_sq_le_sqEnergy

/-- info: 'SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_sq_le_of_upperWithinJetLpEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartReflectedCoordinateJetBound.reflectedCoordinateJetNormSum_sq_le_of_upperWithinJetLpEnergy

end AxiomCheck
