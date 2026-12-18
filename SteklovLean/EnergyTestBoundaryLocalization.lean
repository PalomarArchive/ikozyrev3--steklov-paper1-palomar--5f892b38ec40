module

public import SteklovLean.WeakW12LocalTraceClassical
public import SteklovLean.DirichletEnergySeminorm
public import SteklovLean.HalfSpaceZeroTraceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyTestBoundaryLocalization
open FullChartAffineWeakJet FullChartBoundaryParameter WeakW12LocalTraceClassical
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A localized original zero-boundary scalar vanishes on the whole boundary
line, including outside the valid chart where the cutoff vanishes. -/
theorem scalar_boundary_zero (c : M) (ψ : E → ℝ) (z : E)
    {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K)
    (hz : z ∈ frontier (range I)) {f : M → ℝ}
    (hf : ∀ p ∈ (I).boundary M, f p = 0) (t : ℝ) :
    scalar e c ψ z f (boundaryPoint t) = 0 := by
  dsimp only [scalar]
  rw [← linePoint_eq_inverse_affine]
  by_cases hψ : ψ (linePoint e z t) = 0
  · rw [hψ, zero_mul]
  · have ht : t ∈ parameterDomain e z c :=
      hKT (hsupport ⟨subset_tsupport ψ hψ, linePoint_mem_range e z hz t⟩)
    have hp := physicalPoint_isBoundaryPoint e z c hz ht
    have he := hf (physicalPoint e z c t) hp
    change ψ (linePoint e z t) * f (physicalPoint e z c t) = 0
    rw [he, mul_zero]

/-- The literal localized boundary values of every original energy test are zero.
No trace operator or boundary equality for a completed input is assumed. -/
theorem test_boundary_zero [MeasurableSpace M] (μ : Measure M)
    (c : M) (ψ : E → ℝ) (z : E)
    {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K)
    (hz : z ∈ frontier (range I)) (u : DirichletEnergySeminorm.Test I μ) (t : ℝ) :
    scalar e c ψ z (DirichletEnergySeminorm.fn I μ u) (boundaryPoint t) = 0 :=
  scalar_boundary_zero e c ψ z hKT hsupport hz
    (show ↥(DirichletEnergyTests.tests I) from u).property.2.2 t

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- Original energy tests provide the actual compact C1 half-plane functions
with zero literal boundary required by the first-order trace limit theorem. -/
theorem test_classical (μ : Measure M)
    (c : M) (ψ : E → ℝ) (z : E)
    {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hz : z ∈ frontier (range I)) (u : DirichletEnergySeminorm.Test I μ) :
    ContDiffOn ℝ 1 (scalar e c ψ z (DirichletEnergySeminorm.fn I μ u)) upperHalfPlane ∧
    HasCompactSupport (scalar e c ψ z (DirichletEnergySeminorm.fn I μ u)) ∧
    ∀ t, scalar e c ψ z (DirichletEnergySeminorm.fn I μ u) (boundaryPoint t) = 0 := by
  let : FiniteDimensional ℝ E := (halfSpaceBasis e).finiteDimensional_of_finite
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 1 (DirichletEnergySeminorm.fn I μ u) :=
    (show ↥(DirichletEnergyTests.tests I) from u).property.1.of_le (by norm_num)
  exact ⟨scalar_contDiffOn e c hKT ψ hψ z hsupport hz hf,
    scalar_hasCompactSupport e c ψ z hψc _, test_boundary_zero e μ c ψ z hKT hsupport hz u⟩

/-- The genuine first-order trace of a limit of localized original tests is zero.
The two interior convergence hypotheses remain explicit for the energy-to-chart bridge. -/
theorem zero_trace_of_tendsto (μ : Measure M)
    (c : M) (ψ : E → ℝ) (z : E)
    {K : Set E} (hKT : K ⊆ (extChartAt I c).target)
    (hsupport : tsupport ψ ∩ range I ⊆ K)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hz : z ∈ frontier (range I)) (u : ℕ → DirichletEnergySeminorm.Test I μ)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f))
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦
      scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n)) x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0))
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦
      HalfSpaceWithinGreen.withinPartial (scalar e c ψ z (DirichletEnergySeminorm.fn I μ (u n))) 0 x - g 0 x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    HalfSpaceWeakFirstTrace.weakTrace hf hg H hfc = 0 := by
  have htest := fun n ↦ test_classical e μ c ψ z hKT hsupport hψ hψc hz (u n)
  exact HalfSpaceZeroTraceLimit.weakTrace_zero hf hg H hfc
    (fun n ↦ (htest n).1) (fun n ↦ (htest n).2.1) hv hd (fun n ↦ (htest n).2.2)

end SteklovLean.EnergyTestBoundaryLocalization

/-- info: 'SteklovLean.EnergyTestBoundaryLocalization.scalar_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBoundaryLocalization.scalar_boundary_zero

/-- info: 'SteklovLean.EnergyTestBoundaryLocalization.test_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBoundaryLocalization.test_boundary_zero

/-- info: 'SteklovLean.EnergyTestBoundaryLocalization.test_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBoundaryLocalization.test_classical

/-- info: 'SteklovLean.EnergyTestBoundaryLocalization.zero_trace_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyTestBoundaryLocalization.zero_trace_of_tendsto
