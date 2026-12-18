module

public import SteklovLean.FullChartHaarNormalization
public import SteklovLean.HalfSpaceBoundaryPrimitive
public import SteklovLean.FullChartMetricConormal

@[expose] public section

noncomputable section
open MeasureTheory Function
namespace SteklovLean.PairChartHaarNormalization
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open AffineHaarWeakTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

/-- Pair coordinates and the pre-existing coordinate frame give exactly the
same two readings, with the standard finite-function-to-pair identification. -/
theorem pair_eq_frame :
    ((fromPair e).symm : E → ℝ × ℝ) = (@MeasurableEquiv.finTwoArrow ℝ _) ∘ coordinateFrame e := by
  funext x
  change BasisPairJacobian.toPair (halfSpaceBasis e) x =
    (coordinateFrame e x 0, coordinateFrame e x 1)
  rw [BasisPairJacobian.toPair_apply]
  congr 1

/-- The original basis Haar measure becomes ordinary pair volume. -/
theorem map_pair_basisHaar :
    Measure.map (fromPair e).symm (halfSpaceBasis e).addHaar =
      (volume : Measure (ℝ × ℝ)) := by
  rw [pair_eq_frame, ← Measure.map_map (@MeasurableEquiv.finTwoArrow ℝ _).measurable
    (coordinateFrame e).continuous.measurable,
    FullChartHaarNormalization.map_coordinateFrame_basisHaar]
  exact (volume_preserving_finTwoArrow ℝ).map_eq

/-- Thus no hidden constant is introduced by switching to pair coordinates. -/
theorem haarFactor_basisHaar :
    haarFactor (halfSpaceBasis e).addHaar volume (fromPair e).symm = 1 := by
  simp only [haarFactor, map_pair_basisHaar]
  simp

end SteklovLean.PairChartHaarNormalization

/-- info: 'SteklovLean.PairChartHaarNormalization.pair_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartHaarNormalization.pair_eq_frame

/-- info: 'SteklovLean.PairChartHaarNormalization.map_pair_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartHaarNormalization.map_pair_basisHaar

/-- info: 'SteklovLean.PairChartHaarNormalization.haarFactor_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairChartHaarNormalization.haarFactor_basisHaar
