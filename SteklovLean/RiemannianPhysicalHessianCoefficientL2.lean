module

public import SteklovLean.RiemannianPhysicalHessianCompactL2
public import SteklovLean.InvariantWeakCoefficientBounds

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianPhysicalHessianCoefficientL2
open ImmersionCoordinates ImmersionPullbackMetric InducedCorrectedHessianBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- Every signed physical chart-frame coefficient of a model L2 tensor is
L2, hence AE strongly measurable, on the full inverse compact. -/
theorem physical (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (c : M) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hB : MemLp B 2 (μ.restrict K)) (v w : E) :
    let A := fun p ↦ GenuineWeakW22.chartCovariant2 I c p (B (extChartAt I c p))
    MemLp (fun p ↦ A p (chartFrameFib I c p v) (chartFrameFib I c p w)) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro A
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  have hread : MemLp (fun y ↦ B y v w) 2 (μ.restrict K) := by
    have hc : Continuous (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) := by fun_prop
    apply hB.norm.of_le_mul (hc.comp_aestronglyMeasurable hB.aestronglyMeasurable)
      (c := ‖v‖ * ‖w‖)
    filter_upwards [] with y
    have h := (B y).le_opNorm₂ v w
    simpa only [norm_norm, mul_assoc, mul_comm, mul_left_comm] using h
  apply RiemannianCompactChartPhysicalL2.transfer_signed I μ b c _ hK hKT
  apply hread.ae_eq
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro y hy
  dsimp only [A]
  rw [(extChartAt I c).right_inv (hKT hy)]
  have hp := (extChartAt I c).map_target (hKT hy)
  unfold GenuineWeakW22.chartCovariant2
  symm
  have hmodel (z : E) :
      (tangentModelEquiv (I := I) ((extChartAt I c).symm y)).toContinuousLinearMap
          (chartFrameFib I c ((extChartAt I c).symm y) z) =
        (tangentCoordChange I c ((extChartAt I c).symm y)
          ((extChartAt I c).symm y)) z := rfl
  change B y
    (((tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y)).comp
      (tangentModelEquiv (I := I) ((extChartAt I c).symm y)).toContinuousLinearMap)
        (chartFrameFib I c ((extChartAt I c).symm y) v))
    (((tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y)).comp
      (tangentModelEquiv (I := I) ((extChartAt I c).symm y)).toContinuousLinearMap)
        (chartFrameFib I c ((extChartAt I c).symm y) w)) = B y v w
  simp only [ContinuousLinearMap.comp_apply]
  rw [hmodel, hmodel]
  have hcancel (z : E) :
      (tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y))
          ((tangentCoordChange I c ((extChartAt I c).symm y)
            ((extChartAt I c).symm y)) z) = z := by
    rw [tangentCoordChange_comp (I := I)
      (h := ⟨⟨hp, mem_extChartAt_source ((extChartAt I c).symm y)⟩, hp⟩)]
    exact tangentCoordChange_self (I := I) hp
  rw [hcancel, hcancel]

end SteklovLean.RiemannianPhysicalHessianCoefficientL2

/-- info: 'SteklovLean.RiemannianPhysicalHessianCoefficientL2.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHessianCoefficientL2.physical
