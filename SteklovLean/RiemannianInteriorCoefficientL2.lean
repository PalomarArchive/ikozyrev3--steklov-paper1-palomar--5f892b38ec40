module

public import SteklovLean.RiemannianPhysicalHessianCoefficientL2
public import SteklovLean.RiemannianCorrectedHessianLocalL2
public import SteklovLean.RiemannianHessianBoundaryAgreement

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianInteriorCoefficientL2
open ImmersionCoordinates ImmersionPullbackMetric WeakCorrectedHessianGluing
open InvariantFieldChartLimits WeakCotangentTransition WeakCorrectedHessianTransition
open CovariantHessianTransition InducedLeviChristoffelTransition InducedCorrectedHessianBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- On a compact inside an original weak chart domain, the SAME intrinsic
Hessian has physical L2 chart-frame coefficients, without assuming their
physical measurability. -/
theorem on_compact (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (c : M) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (J : Fin 2 → Fin 2 → E → ℝ) {S K : Set E} (hS : IsOpen S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hKT : K ⊆ (extChartAt I c).target)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
      (J i j) (b i) (b j) S) :
    RiemannianInteriorHessian.Represents I b μ f G A →
    ∀ i j, MemLp (fun p ↦ A p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) 2
      ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro hA i j
  let B := fun y ↦ correctedChartHessian
    (basisCovector b (fun k ↦ gradientFieldChartReading I b c G k y))
    (basisBilinear b (fun k l ↦ J k l y))
    (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c ((extChartAt I c).symm y))
  have hB := RiemannianCorrectedHessianLocalL2.tensor I μ b c f
    (gradientFieldChartReading I b c G) J hK hKS hKT hw
  have hc := RiemannianPhysicalHessianCoefficientL2.physical I μ b c B hK hKT hB (b i) (b j)
  have he := RiemannianHessianBoundaryAgreement.ae_eq I b μ f G A hA c J hS hw hK hKT
    (inter_subset_left.trans hKS)
  have hP := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  apply hc.ae_eq
  filter_upwards [he, ae_restrict_mem hP.measurableSet] with p hp hpK
  obtain ⟨y, hy, rfl⟩ := hpK
  rw [hp]
  dsimp only [B,
    RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart]
  rw [(extChartAt I c).left_inv ((extChartAt I c).map_target (hKT hy))]

/-- Every original interior point has a compatible compact weak neighborhood
with physical L2 of each coefficient of the SAME glued Hessian. -/
theorem neighborhood [LocallyCompactSpace H]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    RiemannianInteriorHessian.Represents I b μ f G A →
    ∀ p ∈ I.interior M, ∃ (c : M) (K S : Set E) (J : Fin 2 → Fin 2 → E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ 𝓝 p ∧
      IsOpen S ∧ K ∩ interior (range I) ⊆ S ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (J i j) (b i) (b j) S) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i)) (chartFrameFib I c q (b j))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K)) := by
  intro hA p hp
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨c, r, hr, J, hU, hpU, hUi, hdom, hw, hread⟩ := hA p hp
  obtain ⟨P, hPN, hPU, hP⟩ := local_compact_nhds (hU.mem_nhds hpU)
  have hPs : P ⊆ (extChartAt I c).source := fun x hx ↦ (hPU hx).1
  let K := (extChartAt I c) '' P
  have hK : IsCompact K := hP.image_of_continuousOn ((continuousOn_extChartAt c).mono hPs)
  have hKT : K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I c).map_source (hPs hx)
  have he : (extChartAt I c).symm '' K = P := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [(extChartAt I c).left_inv (hPs hz)] using hz
    · intro hx
      exact ⟨extChartAt I c x, ⟨x, hx, rfl⟩, (extChartAt I c).left_inv (hPs hx)⟩
  have hKS : K ⊆ Metric.ball (extChartAt I c c) r := by
    rintro y ⟨x, hx, rfl⟩
    exact (hdom x (hPU hx)).2.1
  refine ⟨c, K, Metric.ball (extChartAt I c c) r, J, hK, hKT, ?_, Metric.isOpen_ball,
    inter_subset_left.trans hKS, hw, ?_⟩
  · rwa [he]
  · exact on_compact I μ b c f G A J Metric.isOpen_ball hK hKS hKT hw hA

end SteklovLean.RiemannianInteriorCoefficientL2

/-- info: 'SteklovLean.RiemannianInteriorCoefficientL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorCoefficientL2.on_compact

/-- info: 'SteklovLean.RiemannianInteriorCoefficientL2.neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorCoefficientL2.neighborhood
