module

public import SteklovLean.ConformalCutoffPrincipalPoisson
public import SteklovLean.RiemannianFixedZeroTraceBoundarySmooth
public import SteklovLean.RiemannianFixedSmoothSourceBoundarySmooth

@[expose] public section

/-! # Boundary smoothness of the actual compact zero-Dirichlet Poisson solution

Every continuous representative of the retained weak solution is smooth at
boundary points for arbitrary smooth loads, as well as for loads vanishing
on a neighborhood. The solver's
fixed-Hessian and trace witnesses supply all bootstrap inputs internally.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalPoissonBoundarySmooth

open FullChartAffineWeakJet ConformalCutoffPrincipalPoisson

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Boundary regularity for the compact Poisson solver's continuous physical
representative, with only a local zero germ of the actual load. -/
theorem contMDiffAt_of_zero_load_germ
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : (𝓡∂ 2).transContinuousLinearEquiv e = I)
    [IsManifold I ∞ X]
    (metric : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p))
    (load : X → ℝ) (p : X) (hp : p ∈ I.boundary X)
    (hzero : load =ᶠ[𝓝 p] 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (f : X → ℝ) (G : ∀ p : X, TangentSpace I p →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I e load f G →
      MemLp load 2 (Pointwise.riemannianMeasure I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)) →
      ∀ u : X → ℝ, Continuous u →
        f =ᵐ[Pointwise.riemannianMeasure I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] u →
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u p := by
  subst I
  dsimp only
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let b := halfSpaceBasis e
  let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
  intro f G hsol hload u hu hfu
  let z := extChartAt I p p
  have hpSource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hzT : z ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpSource
  have hpChart : p ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    simpa only [extChartAt_source] using hpSource
  have hzb : z ∈ frontier (range I) :=
    FullChartBoundaryTransition.coordinates_mem_model_boundary
      (c := p) (p := p) e hpChart hp
  have hinv : (extChartAt I p).symm z = p :=
    (extChartAt I p).left_inv hpSource
  have hzero' : load =ᶠ[𝓝 ((extChartAt I p).symm z)] 0 := by
    rwa [hinv]
  have hload' : MemLp load 2
      ((Pointwise.riemannianMeasure I b.addHaar b).restrict univ) := by
    simpa only [Measure.restrict_univ] using hload
  have hresult := RiemannianFixedZeroTraceBoundarySmooth.contMDiffAt_continuous_representative
    e p z metric hzT hzb univ isCompact_univ load hzero' f G hload'
    (fun v ↦ ⟨(hsol.2.2.1 v).1, by
      simpa only [Measure.restrict_univ] using (hsol.2.2.1 v).2⟩)
    (hsol.2.2.2 p z hzb hzT) u hu hfu
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u ((extChartAt I p).symm z) at hresult
  rwa [hinv] at hresult

/-- The compact zero-Dirichlet solver is smooth up to the boundary for every
smooth load. Its retained H² and zero-trace witnesses discharge the sourced
bootstrap inputs; no vanishing of the load at the boundary is required. -/
theorem contMDiffAt_of_smooth_load
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : (𝓡∂ 2).transContinuousLinearEquiv e = I)
    [IsManifold I ∞ X]
    (metric : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p))
    (load : X → ℝ) (p : X) (hp : p ∈ I.boundary X)
    (hloadSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ load) :
    let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (f : X → ℝ) (G : ∀ p : X, TangentSpace I p →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I e load f G →
      MemLp load 2 (Pointwise.riemannianMeasure I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)) →
      ∀ u : X → ℝ, Continuous u →
        f =ᵐ[Pointwise.riemannianMeasure I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] u →
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u p := by
  subst I
  dsimp only
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let b := halfSpaceBasis e
  let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
  intro f G hsol hload u hu hfu
  let z := extChartAt I p p
  have hpSource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hzT : z ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpSource
  have hpChart : p ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    simpa only [extChartAt_source] using hpSource
  have hzb : z ∈ frontier (range I) :=
    FullChartBoundaryTransition.coordinates_mem_model_boundary
      (c := p) (p := p) e hpChart hp
  have hinv : (extChartAt I p).symm z = p :=
    (extChartAt I p).left_inv hpSource
  have hload' : MemLp load 2
      ((Pointwise.riemannianMeasure I b.addHaar b).restrict univ) := by
    simpa only [Measure.restrict_univ] using hload
  have hresult := RiemannianFixedSmoothSourceBoundarySmooth.contMDiffAt_continuous_representative
    e p z metric hzT hzb univ isCompact_univ load hloadSmooth (subset_univ _) f G hload'
    (fun v ↦ ⟨(hsol.2.2.1 v).1, by
      simpa only [Measure.restrict_univ] using (hsol.2.2.1 v).2⟩)
    (hsol.2.2.2 p z hzb hzT) u hu hfu
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u ((extChartAt I p).symm z) at hresult
  rwa [hinv] at hresult

end SteklovLean.ConformalPoissonBoundarySmooth

/-- info: 'SteklovLean.ConformalPoissonBoundarySmooth.contMDiffAt_of_zero_load_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPoissonBoundarySmooth.contMDiffAt_of_zero_load_germ

/-- info: 'SteklovLean.ConformalPoissonBoundarySmooth.contMDiffAt_of_smooth_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPoissonBoundarySmooth.contMDiffAt_of_smooth_load
