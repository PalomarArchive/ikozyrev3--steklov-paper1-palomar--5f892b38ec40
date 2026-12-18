module

public import SteklovLean.CompatibleConformalWeakFirst
public import SteklovLean.LocalWeakChainLp

@[expose] public section

/-! # Full target local L2 slots on the original constructed conformal chart

The same original representative retains the completed weak divergence and
has its scalar and true inverse-covector readings in the actual target local
L2 weak graph. The chart is chosen before the completed input.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix
namespace SteklovLean.CompatibleConformalWeakL2
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport
open LocalWeakChainRule CompatibleInteriorCanonicalReadings WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- The original geometry constructs one conformal chart carrying the actual
completed divergence and the full compact-local L2 scalar weak derivative graph
for the same representative of every original completed element. -/
theorem exists_local_divergence_and_weakL2 (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ w, e w = (chartRep I c (F.immersionCoordinate a) w, v w)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ w ∈ e.source,
        (e w).1 = F.immersionCoordinate a ((extChartAt I c).symm w) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) w) w ∧
        (∀ j : Fin 2, fderiv ℝ e w (b j) =
          (derivativeMatrix F b c a v w 0 j, derivativeMatrix F b c a v w 1 j)) ∧
        0 < (derivativeMatrix F b c a v w).det ∧
        (derivativeMatrix F b c a v w).det⁻¹ •
          (derivativeMatrix F b c a v w * fluxMatrix F b c ((extChartAt I c).symm w) *
            (derivativeMatrix F b c a v w).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
        ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
          let V : E → E := fun w ↦ ∑ i, flux I μ b F rho δ hE C c u i w • b i
          let f : E → ℝ := fun w ↦ area F b c ((extChartAt I c).symm w) *
            ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
              CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x)
                : M → ℝ) ((extChartAt I c).symm w)
          (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
            Integrable (fun y ↦ fderiv ℝ φ y (transportFlux (BasisPairJacobian.toPair b) e V y)) ∧
            Integrable (fun y ↦ transportSource (BasisPairJacobian.toPair b) e f y * φ y) ∧
            (∫ y, fderiv ℝ φ y (transportFlux (BasisPairJacobian.toPair b) e V y)) =
              -(∫ y, transportSource (BasisPairJacobian.toPair b) e f y * φ y)) ∧
          let s := chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn
          let d := first I μ b F rho δ hE C c u
          ∀ w : ℝ × ℝ, HasWeakLineDerivAtOnLocallyL2 volume
            (s ∘ e.symm) (inverseFirst b e d w) w e.target := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp, H⟩ :=
    CompatibleConformalWeakFirst.exists_local_divergence_and_first
      I μ b F rho δ hE C c hrho hpos hminimal hz
  have hj (w : E) (hw : w ∈ e.source) :
      0 < LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e w := by
    rw [MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e w (hp w hw).2.2.1]
    exact (hp w hw).2.2.2.1
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x
  obtain ⟨u, hu, hdiv, _⟩ := H x
  refine ⟨u, hu, hdiv, ?_⟩
  dsimp only
  intro w
  apply LocalWeakChainLp.weak_derivative_locallyL2 μ volume b (BasisPairJacobian.toPair b) e hce hci hj
  intro i
  have ht := CompatibleInteriorTargetWeak.weak_second_on_chart
    I μ b F rho δ hE C c u hrho.measurable hpos i 0
  have hf : HasWeakLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (first I μ b F rho δ hE C c u i) (b i) (chartU I c) :=
    ⟨ht.1.1, fun K hK hKU ↦ ⟨(ht.2 K hK hKU).1, (ht.2 K hK hKU).2.1⟩⟩
  exact hf.restrict hsub

end SteklovLean.CompatibleConformalWeakL2

/-- info: 'SteklovLean.CompatibleConformalWeakL2.exists_local_divergence_and_weakL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleConformalWeakL2.exists_local_divergence_and_weakL2
