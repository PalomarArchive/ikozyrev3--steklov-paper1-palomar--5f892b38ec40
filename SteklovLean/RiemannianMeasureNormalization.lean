module

public import SteklovLean.WeakCotangentRiemannian
public import SteklovLean.FullChartHaarNormalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Exact normalization of the original Riemannian measure
Changing the model basis multiplies the Gram density by its determinant;
the corresponding basis Haar measure changes by the inverse determinant.
Their product is invariant. The original arbitrary Haar measure therefore
contributes exactly the factor already present in physical weak Green.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ENNReal
namespace SteklovLean.RiemannianMeasureNormalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The original Gram density transforms by the actual change-of-basis determinant. -/
theorem chartDensity_map_basis (b : Module.Basis ι ℝ E) (L : E ≃L[ℝ] E) (x : M) :
    riemannianChartDensity I (b.map L.toLinearEquiv) x =
      ENNReal.ofReal |LinearMap.det L.toLinearMap| • riemannianChartDensity I b x := by
  classical
  funext y
  by_cases hy : y ∈ (extChartAt I x).target
  · simp only [riemannianChartDensity, hy, ite_true, Pi.smul_apply, smul_eq_mul]
    have hG : chartGram I (b.map L.toLinearEquiv) x ((extChartAt I x).symm y) =
        LinearMap.BilinForm.toMatrix b
          ((chartMetric I x ((extChartAt I x).symm y)).comp L.toLinearMap L.toLinearMap) := by
      ext i j
      rfl
    rw [hG, sqrt_det_toMatrix_bilin_comp, ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  · simp only [riemannianChartDensity, hy, ite_false, Pi.smul_apply, smul_eq_mul, mul_zero]

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- The inverse Haar determinant cancels the Gram determinant exactly. -/
theorem weightedChart_map_basis (b : Module.Basis ι ℝ E) (L : E ≃L[ℝ] E) (x : M) :
    (b.map L.toLinearEquiv).addHaar.withDensity
        (riemannianChartDensity I (b.map L.toLinearEquiv) x) =
      b.addHaar.withDensity (riemannianChartDensity I b x) := by
  have hm : (b.map L.toLinearEquiv).addHaar =
      ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹| • b.addHaar := by
    rw [← Module.Basis.map_addHaar b L]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar
      L.toLinearEquiv.isUnit_det'.ne_zero
  have hc : ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹| *
      ENNReal.ofReal |LinearMap.det L.toLinearMap| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      inv_mul_cancel₀ L.toLinearEquiv.isUnit_det'.ne_zero, abs_one, ENNReal.ofReal_one]
  rw [hm, withDensity_smul_measure, chartDensity_map_basis,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul, hc, one_smul]

/-- The canonical original physical measure is independent of its model basis. -/
theorem canonical_basis_independence (b c : Module.Basis ι ℝ E) :
    Pointwise.riemannianMeasure (M := M) I b.addHaar b =
      Pointwise.riemannianMeasure (M := M) I c.addHaar c := by
  let L : E ≃L[ℝ] E := (b.equiv c (Equiv.refl ι)).toContinuousLinearEquiv
  have hb : b.map L.toLinearEquiv = c := by
    ext i
    exact Module.Basis.equiv_apply b i c (Equiv.refl ι)
  have hw (x : M) : c.addHaar.withDensity (riemannianChartDensity I c x) =
      b.addHaar.withDensity (riemannianChartDensity I b x) := by
    rw [← hb]
    exact weightedChart_map_basis I b L x
  apply Pointwise.eq_riemannianMeasure I c.addHaar c
  intro x
  rw [Pointwise.riemannianMeasure_restrict, hw]

/-- Scaling the actual model measure scales the named physical measure by
exactly the same factor, with the basis and metric fixed. -/
theorem measure_of_base_smul (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) {c : ℝ≥0∞} (hμ : μ = c • ν) :
    Pointwise.riemannianMeasure (M := M) I μ b =
      c • Pointwise.riemannianMeasure (M := M) I ν b := by
  symm
  apply Pointwise.eq_riemannianMeasure I μ b
  intro x
  rw [Measure.restrict_smul, Pointwise.riemannianMeasure_restrict, hμ,
    withDensity_smul_measure, Measure.restrict_smul,
    Measure.map_smul _ ((continuousOn_extChartAt_symm x).aemeasurable
      (measurableSet_extChartAt_target x)), Measure.restrict_smul]

end SteklovLean.RiemannianMeasureNormalization

namespace SteklovLean.RiemannianMeasureNormalization
open FullChartAffineWeakJet FullChartHaarNormalization AffineHaarWeakTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The actual old affine Haar factor is exactly the scale of the original
model measure relative to its own original half-space basis Haar measure. -/
theorem baseMeasure_eq_haarFactor_smul_basisHaar :
    μ = haarFactor μ volume (coordinateFrame e) • (halfSpaceBasis e).addHaar := by
  apply (show MeasurableEmbedding (coordinateFrame e) from
    (coordinateFrame e).toHomeomorph.measurableEmbedding).map_injective
  rw [Measure.map_smul _ (coordinateFrame e).continuous.measurable.aemeasurable,
    map_coordinateFrame_basisHaar]
  have h := map_affine μ volume (coordinateFrame e) 0
  have ha : (affine (coordinateFrame e) 0 : E → (Fin 2 → ℝ)) = coordinateFrame e := by
    funext x
    simp only [affine_apply, add_zero]
  rwa [ha] at h

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- Arbitrary original Haar and half-space basis data agree with any canonical
basis realization up to precisely the same factor as physical Green. -/
theorem measure_eq_haarFactor_smul_canonical (c : Module.Basis (Fin 2) ℝ E) :
    Pointwise.riemannianMeasure (M := M) I μ (halfSpaceBasis e) =
      haarFactor μ volume (coordinateFrame e) •
        Pointwise.riemannianMeasure (M := M) I c.addHaar c := by
  rw [measure_of_base_smul I μ (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    (baseMeasure_eq_haarFactor_smul_basisHaar e μ),
    canonical_basis_independence I (halfSpaceBasis e) c]

end SteklovLean.RiemannianMeasureNormalization

/-- info: 'SteklovLean.RiemannianMeasureNormalization.chartDensity_map_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.chartDensity_map_basis

/-- info: 'SteklovLean.RiemannianMeasureNormalization.weightedChart_map_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.weightedChart_map_basis

/-- info: 'SteklovLean.RiemannianMeasureNormalization.canonical_basis_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.canonical_basis_independence

/-- info: 'SteklovLean.RiemannianMeasureNormalization.measure_of_base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.measure_of_base_smul

/-- info: 'SteklovLean.RiemannianMeasureNormalization.baseMeasure_eq_haarFactor_smul_basisHaar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.baseMeasure_eq_haarFactor_smul_basisHaar

/-- info: 'SteklovLean.RiemannianMeasureNormalization.measure_eq_haarFactor_smul_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMeasureNormalization.measure_eq_haarFactor_smul_canonical
