module

public import SteklovLean.InteriorPhysicalGreen
public import SteklovLean.PhysicalCompactTestPartition

@[expose] public section

/-! # Interior Green for every compact physical C1 test
The old countable atlas and compactness construct a finite localization.
Every local identity uses the same original weak representative; exact
finite gradient addition gives the full physical identity away from the boundary.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.InteriorCompactPhysicalGreen
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : CountableChartCover (M := M) I)

set_option maxHeartbeats 500000 in
/-- Compactness and the original geometry discharge the interior support
cover. Every representative works, with the old completed Laplacian and measure. -/
theorem representative_green (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
      (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x →
      let rm := Pointwise.riemannianMeasure I μ b
      let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f → tsupport f ⊆ I.interior M →
        Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) rm ∧
        Integrable (fun p ↦ lap p * f p) rm ∧
        (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p) ∂rm) =
          -(∫ p, lap p * f p ∂rm) := by
  intro g instMetric instContinuous x u hu rm lap f hf hfc hfI
  classical
  obtain ⟨s, ψ, hψ, hsum⟩ := PhysicalCompactTestPartition.exists_interior_localization I C hf hfc hfI
  have hi (i : s) := InteriorPhysicalGreen.representative_green I μ b F rho δ hE C hrho hpos
    x u hu (C.centres i) (ψ i) (hψ i).1 (hψ i).2.1 (hψ i).2.2
  let en : s → M → ℝ := fun i p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
    (ContGrad.grad I (ψ i) p)
  let lp : s → M → ℝ := fun i p ↦ lap p * ψ i p
  have hfun : (∑ i, ψ i) = f := by
    funext p
    simpa only [Finset.sum_apply] using hsum p
  have hgrad (p : M) : ContGrad.grad I f p = ∑ i, ContGrad.grad I (ψ i) p := by
    rw [← hfun]
    exact FullChartFinitePhysicalTests.grad_sum I Finset.univ ψ
      (fun i ↦ (hψ i).1.mdifferentiable one_ne_zero) p
  have hEn : (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p (ContGrad.grad I f p)) =
      (fun p ↦ ∑ i, en i p) := by
    funext p
    rw [hgrad p, map_sum]
  have hLp : (fun p ↦ lap p * f p) = (fun p ↦ ∑ i, lp i p) := by
    funext p
    rw [← hsum p, Finset.mul_sum]
  have hEi : Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
      (ContGrad.grad I f p)) rm := by
    rw [hEn]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).1)
  have hLi : Integrable (fun p ↦ lap p * f p) rm := by
    rw [hLp]
    exact integrable_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)
  have hLint : (∫ p, lap p * f p ∂rm) = ∑ i, ∫ p, lp i p ∂rm := by
    rw [hLp, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).2.1)]
  refine ⟨hEi, hLi, ?_⟩
  calc
    _ = ∑ i, ∫ p, en i p ∂rm := by
      rw [hEn, integral_finsetSum Finset.univ (fun i _ ↦ (hi i).1)]
    _ = ∑ i, -(∫ p, lp i p ∂rm) := Finset.sum_congr rfl (fun i _ ↦ (hi i).2.2)
    _ = -(∑ i, ∫ p, lp i p ∂rm) := by rw [Finset.sum_neg_distrib]
    _ = _ := congrArg Neg.neg hLint.symm

end SteklovLean.InteriorCompactPhysicalGreen

/-- info: 'SteklovLean.InteriorCompactPhysicalGreen.representative_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorCompactPhysicalGreen.representative_green
