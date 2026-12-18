module

public import SteklovLean.FullChartAffineWeakJet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Canonical Haar normalization of the actual boundary coordinates
The original half-space basis is sent to the standard coordinate basis.
Its own Haar measure therefore becomes ordinary coordinate-plane volume.
The normalization is derived from these original objects, not assumed.
-/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal Manifold
namespace SteklovLean.FullChartHaarNormalization
open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The real original coordinate frame carries its original basis to the
standard basis of the coordinate plane. -/
theorem map_halfSpaceBasis :
    (halfSpaceBasis e).map (coordinateFrame e).toLinearEquiv = Pi.basisFun ℝ (Fin 2) := by
  ext i j
  rw [Module.Basis.map_apply]
  change coordinateFrame e (halfSpaceBasis e i) j = _
  rw [coordinateFrame_basis]
  simp [coordinateAxis_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- The canonical basis Haar measure has the actual coordinate-plane volume
as its pushforward; no normalization premise is needed. -/
theorem map_coordinateFrame_basisHaar :
    Measure.map (coordinateFrame e) (halfSpaceBasis e).addHaar =
      (volume : Measure CoordinatePlane) := by
  rw [Module.Basis.map_addHaar, map_halfSpaceBasis,
    Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]

/-- The already used affine Haar factor is exactly one for canonical data. -/
theorem haarFactor_basisHaar :
    haarFactor (halfSpaceBasis e).addHaar volume (coordinateFrame e) = 1 := by
  simp only [haarFactor, map_coordinateFrame_basisHaar]
  simp

/-- Translation to any original chart center preserves the proved normalization. -/
theorem measurePreserving_affine_basisHaar (z : E) :
    MeasurePreserving (affine (coordinateFrame e) (-coordinateFrame e z))
      (halfSpaceBasis e).addHaar volume := by
  refine ⟨(affine (coordinateFrame e) (-coordinateFrame e z)).continuous.measurable, ?_⟩
  rw [map_affine (halfSpaceBasis e).addHaar volume, haarFactor_basisHaar, one_smul]

end SteklovLean.FullChartHaarNormalization

/-- info: 'SteklovLean.FullChartHaarNormalization.map_halfSpaceBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartHaarNormalization.map_halfSpaceBasis

/-- info: 'SteklovLean.FullChartHaarNormalization.map_coordinateFrame_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartHaarNormalization.map_coordinateFrame_basisHaar

/-- info: 'SteklovLean.FullChartHaarNormalization.haarFactor_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartHaarNormalization.haarFactor_basisHaar

/-- info: 'SteklovLean.FullChartHaarNormalization.measurePreserving_affine_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartHaarNormalization.measurePreserving_affine_basisHaar
