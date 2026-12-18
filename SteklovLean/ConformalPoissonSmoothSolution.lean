module

public import SteklovLean.ConformalPoissonBoundarySmooth
public import SteklovLean.RiemannianPairLocalSmoothAssembly

@[expose] public section

/-! # One globally smooth representative of the compact Poisson solution

The actual compatible carrier constructs the global continuous zero-boundary
representative. Interior smooth-load regularity and the physical sourced
boundary theorem are applied to that same representative.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 6000000

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalPoissonSmoothSolution

open FullChartAffineWeakJet ConformalCutoffPrincipalPoisson BoundaryInteriorAtlas

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A smooth physical load gives a single globally smooth, pointwise
zero-boundary representative of the actual weak Poisson solution. No
continuous or smooth representative is supplied as a premise. -/
theorem exists_smooth_representative
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : (𝓡∂ 2).transContinuousLinearEquiv e = I)
    [IsManifold I ∞ X]
    (metric : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p))
    (load : X → ℝ) (hloadSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ load) :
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
      ∃ u : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
        f =ᵐ[Pointwise.riemannianMeasure I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] u ∧
        ∀ p ∈ I.boundary X, u p = 0 := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) := ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro f G hsol
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := X) I b.addHaar b
  have hload : MemLp load 2 dA :=
    hloadSmooth.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_univ (by simp))
  obtain ⟨u, hu, hfu, hzero⟩ := hsol.exists_global_continuous_zero_boundary I e hI
  obtain ⟨D, v, hvf, _hvG, Hweak⟩ := hsol.exists_compatible_equation_carrier I e hload
  refine ⟨u, ?_, hfu, hzero⟩
  intro p
  by_cases hp : p ∈ I.boundary X
  · exact ConformalPoissonBoundarySmooth.contMDiffAt_of_smooth_load
      I e hI metric load p hp hloadSmooth f G hsol hload u hu hfu
  · have hpI : I.IsInteriorPoint p := by
      change p ∈ I.interior X
      rw [← I.compl_boundary]
      exact hp
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simpa using Module.finrank_eq_card_basis b
    obtain ⟨n, U, r, hU, hpU, hpSource, hUchart, hr, hfr⟩ :=
      RiemannianPairLocalSmoothAssembly.exists_smooth_representative
        I b.addHaar b D (fun _ ↦ (1 : ℝ)) 0 hE load hloadSmooth
        continuous_const (fun _ ↦ zero_lt_one) v Hweak p hpI
    rw [hvf] at hfr
    have heq := RiemannianPairLocalClassicalAssembly.eqOn_smooth_of_continuous_physical
      I b.addHaar b (D.centres n) hU hUchart hu.continuousOn hfu hr hfr
    exact RiemannianPairLocalClassicalAssembly.contMDiffAt_of_pair_contDiffOn
      I b u (D.centres n) p hpSource hU hpU (hr.congr heq)

/-- The compact energy solver produces the retained weak solution for every
L² load when every connected component meets the boundary. The atlas and
compact source carrier are chosen internally. -/
theorem exists_weak_solution [Nonempty X]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)
    (load : X → ℝ) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
        (fun p : X ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    MemLp load 2 (Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)) →
    ∃ (f : X → ℝ) (G : ∀ p : X, TangentSpace I p →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I e load f G := by
  dsimp only
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) :=
    ⟨metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro hload
  let D : CountableChartCover (M := X) I :=
    Classical.choice (exists_countableChartCover (M := X) I)
  have hb : IsCompact (I.boundary X) :=
    isCompact_univ.of_isClosed_subset
      (I.isClosed_boundary (n := ∞) (by simp)) (subset_univ _)
  obtain ⟨f, G, _Hess, _C, _u, _hcarrier, v, hfn, hgrad, _hhess,
      hweak, hpde, hboundary⟩ :=
    RiemannianEnergyCompactCompatiblePoisson.exists_compatible e metric D D hb
      hcomponent ⟨univ, isCompact_univ⟩ load
      (by simpa only [Measure.restrict_univ] using hload) inferInstance
  refine ⟨f, G, hweak, ⟨D, v, hfn, hgrad⟩, ?_, hboundary⟩
  intro test
  exact ⟨(hpde test).1, by simpa only [Measure.restrict_univ] using (hpde test).2⟩

/-- Existence of an actual globally smooth zero-boundary Poisson
representative on an arbitrary compact smooth surface with boundary. The
weak solution, its H² carrier and its continuous representative are all
constructed from the metric and the smooth physical load. -/
theorem exists_smooth_solution [Nonempty X]
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (metric : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
    (hcomponent : ∀ p : X, ∃ q ∈ connectedComponent p,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)
    (load : X → ℝ)
    (hload : ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ load) :
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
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
    ∃ (f u : X → ℝ) (G : ∀ p : X, TangentSpace I p →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I e load f G ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
      f =ᵐ[Pointwise.riemannianMeasure I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] u ∧
      ∀ p ∈ I.boundary X, u p = 0 := by
  dsimp only
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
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
  let dA := Pointwise.riemannianMeasure (M := X) I
    (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  have hloadLp : MemLp load 2 dA :=
    hload.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_univ (by simp))
  obtain ⟨f, G, hsol⟩ := exists_weak_solution e metricOne hcomponent load hloadLp
  obtain ⟨u, hu, hfu, hzero⟩ :=
    exists_smooth_representative I e rfl metric load hload f G hsol
  exact ⟨f, u, G, hsol, hu, hfu, hzero⟩

end SteklovLean.ConformalPoissonSmoothSolution

/-- info: 'SteklovLean.ConformalPoissonSmoothSolution.exists_smooth_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPoissonSmoothSolution.exists_smooth_representative

/-- info: 'SteklovLean.ConformalPoissonSmoothSolution.exists_weak_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPoissonSmoothSolution.exists_weak_solution

/-- info: 'SteklovLean.ConformalPoissonSmoothSolution.exists_smooth_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPoissonSmoothSolution.exists_smooth_solution
