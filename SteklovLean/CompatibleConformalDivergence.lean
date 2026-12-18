module

public import SteklovLean.CompatibleWeakDivergence
public import SteklovLean.LocalWeakDivergenceTransport
public import SteklovLean.MinimalConformalMeasure

@[expose] public section

/-! # Original completed weak divergence in constructed conformal coordinates

The map is chosen from the original minimal geometry before any weak element.
For every element of the original full completion, its genuine representative
and completed Laplacian satisfy the transported weak divergence identity. The
target flux is explicit; its identification as the weak gradient of the inverse
scalar reading is not assumed and remains separate work.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators ENNReal Matrix
namespace SteklovLean.CompatibleConformalDivergence
open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open ImmersionPullbackMetric ImmersionChartFlux ClosableManifold CompatibleWeakFlux
open MinimalCoordinateChartFlux MinimalConjugateMetric LocalWeakDivergenceTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I) (c : M)

/-- The original geometry constructs one actual conformal map on which every
element of the full compatible completion has its original weak divergence
transported, including integrability and the true completed Laplacian source. -/
theorem exists_local_weak_divergence (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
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
          ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
            Integrable (fun y ↦ fderiv ℝ φ y (transportFlux (BasisPairJacobian.toPair b) e V y)) ∧
            Integrable (fun y ↦ transportSource (BasisPairJacobian.toPair b) e f y * φ y) ∧
            (∫ y, fderiv ℝ φ y (transportFlux (BasisPairJacobian.toPair b) e V y)) =
              -(∫ y, transportSource (BasisPairJacobian.toPair b) e f y * φ y) := by
  intro g instMetric instContinuous
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp⟩ :=
    MinimalConformalChart.exists_local_conformal_change F b c hE hminimal hz
  have hj (w : E) (hw : w ∈ e.source) :
      LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e w ≠ 0 := by
    rw [MinimalConformalMeasure.jacobian_eq_derivativeMatrix F b c a v e w (hp w hw).2.2.1]
    exact (hp w hw).2.2.2.1.ne'
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_⟩
  intro x
  obtain ⟨u, hu, H⟩ := CompatibleWeakDivergence.completed_divergence
    I μ b F rho δ hE C hrho hpos x
  refine ⟨u, hu, ?_⟩
  dsimp only
  apply LocalWeakDivergenceTransport.weak_divergence (BasisPairJacobian.toPair b) e μ volume
    (hce.of_le (by norm_num)) hj
  intro ψ hψ hψc hψU
  have h := H c ψ hψ hψc (hψU.trans hsub)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

end SteklovLean.CompatibleConformalDivergence

/-- info: 'SteklovLean.CompatibleConformalDivergence.exists_local_weak_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleConformalDivergence.exists_local_weak_divergence
