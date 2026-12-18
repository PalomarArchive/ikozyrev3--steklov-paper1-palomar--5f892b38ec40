module

public import SteklovLean.BoundaryWeakPoissonTransport
public import SteklovLean.EnergyTestLocalL2
public import SteklovLean.OriginalChartPhysicalIntegration
public import SteklovLean.ImmersionCovectorEnergy

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.OriginalBoundaryWeakEquation
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open DirichletEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E) (c : M)

/-- The original compact-L2 load and actual physical weak solution imply the full
boundary-chart coefficient equation; load integrability is derived. -/
theorem of_physical_solution (F : C2Immersion (M := M) I) (K : Set M) (hK : IsCompact K) (ρ : M → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I μ b
    MemLp ρ 2 (ν.restrict K) →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (w : E → ℝ), ContDiffOn ℝ 2 w (range I) →
        IsCompact (tsupport w ∩ range I) →
        tsupport w ∩ range I ⊆ (extChartAt I c).target →
        (∀ y ∈ frontier (range I), w y = 0) →
        let q := (extChartAt I c).symm
        let A := fun y ↦ area F b c (q y) *
          ∑ i, ∑ j, (gram F b c (q y))⁻¹ i j *
            G (q y) (chartFrameFib I c (q y) (b j)) * fderivWithin ℝ w (range I) y (b i)
        let B := fun y ↦ area F b c (q y) * (K.indicator ρ) (q y) * w y
        Integrable A (μ.restrict (extChartAt I c).target) ∧
        Integrable B (μ.restrict (extChartAt I c).target) ∧
        (∫ y in (extChartAt I c).target, A y ∂μ) =
          ∫ y in (extChartAt I c).target, B y ∂μ := by
  intro g instMetric instContinuous ν hρ G hphys
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_riemannianMeasure I μ b
  have hw (v : Test I ν) :
      Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
      Integrable (fun p ↦ (K.indicator ρ) p * fn I ν v p) ν ∧
      (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) =
        ∫ p, (K.indicator ρ) p * fn I ν v p ∂ν := by
    have he : (fun p ↦ (K.indicator ρ) p * fn I ν v p) =
        K.indicator (fun p ↦ ρ p * fn I ν v p) := by
      funext p
      by_cases hp : p ∈ K <;> simp [hp]
    have hi := hρ.integrable_mul (EnergyTestLocalL2.memLp I ν hK v)
    refine ⟨(hphys v).1, ?_, ?_⟩
    · rw [he]
      exact (integrable_indicator_iff hK.measurableSet).mpr hi
    · rw [he, integral_indicator hK.measurableSet]
      exact (hphys v).2
  exact BoundaryWeakPoissonTransport.coordinate_equation I μ b c F (K.indicator ρ) G hw

end SteklovLean.OriginalBoundaryWeakEquation

/-- info: 'SteklovLean.OriginalBoundaryWeakEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalBoundaryWeakEquation.of_physical_solution
