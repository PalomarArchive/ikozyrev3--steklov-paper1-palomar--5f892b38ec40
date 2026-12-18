module

public import SteklovLean.ConformalSmoothNormalTrace

@[expose] public section

/-! # Explicit metric and frame formula for the physical normal derivative

This formula makes transport across aligned charts possible without identifying
Riemannian bundle instances on two different manifolds.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.ConformalNormalDerivativeFormula
open FullChartAffineWeakJet RiemannianChartConormal

abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (e : Model2 ≃L[ℝ] Model2)
  (g : ContMDiffRiemannianMetric I ∞ Model2 (fun q : M ↦ TangentSpace I q))

/-- The physical outward derivative in terms of the supplied metric tensor,
actual chart frame and scalar differential. No analytic identity is assumed. -/
theorem normalDerivativeRaw_eq (f : M → ℝ) (q : M) :
    let V := fun i ↦ chartFrameFib I q q (halfSpaceBasis e i)
    let G := fun i j ↦ g.inner q (V i) (V j)
    ConformalSmoothNormalTrace.normalDerivativeRaw I e g f q =
      (Real.sqrt (G 0 0 - G 0 1 ^ 2 / G 1 1))⁻¹ *
        (-(mvfderiv I f q (V 0)) + G 0 1 / G 1 1 * mvfderiv I f q (V 1)) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have haxis (i : Fin 2) : ImmersionChartConormal.axis (I := I) (halfSpaceBasis e) q i q =
      chartFrameFib I q q (halfSpaceBasis e i) := by
    simp only [ImmersionChartConormal.axis, chartFrameFib,
      chartFrame_eq_symmL I (mem_chart_source _ q)]
    rfl
  have hgram (i j : Fin 2) :
      chartGram I (halfSpaceBasis e) q q i j =
        g.inner q (chartFrameFib I q q (halfSpaceBasis e i))
          (chartFrameFib I q q (halfSpaceBasis e j)) := by
    rw [gram_inner I (halfSpaceBasis e) q q (mem_chart_source _ q), haxis, haxis]
    rfl
  simp only [ConformalSmoothNormalTrace.normalDerivativeRaw, conormal, normalScale,
    normalEnergy, rawConormal, correction, hgram, haxis, map_smul, map_add, map_neg,
    smul_eq_mul]

end SteklovLean.ConformalNormalDerivativeFormula

/-- info: 'SteklovLean.ConformalNormalDerivativeFormula.normalDerivativeRaw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalDerivativeFormula.normalDerivativeRaw_eq
