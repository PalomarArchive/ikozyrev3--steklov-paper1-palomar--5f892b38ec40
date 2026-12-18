module

public import SteklovLean.BoundaryLeibnizConvergence
public import SteklovLean.AffineCutoffWithinDerivative
public import SteklovLean.DirichletEnergySeminorm

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function Manifold
open scoped Topology ContDiff ENNReal Manifold
namespace SteklovLean.BoundaryWithinDerivativeConvergence
open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The actual within derivative of localized approximants converges to the
full localized first-order limit, with finite half-plane L2 norms. -/
theorem tendsto {K : Set E} (hK : IsCompact K) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 2) (hsupport : tsupport ψ ∩ range I ⊆ K) (hz : z ∈ frontier (range I))
    {f : ℕ → E → ℝ} {g h : E → ℝ}
    (hreg : ∀ n y, y ∈ tsupport ψ ∩ range I → DifferentiableWithinAt ℝ (f n) (range I) y)
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (hd : ∀ n, MemLp (fun x ↦ fderivWithin ℝ (f n) (range I) x (halfSpaceBasis e i)) 2 (μ.restrict K))
    (hh : MemLp h 2 (μ.restrict K))
    (htf : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderivWithin ℝ (f n) (range I) x (halfSpaceBasis e i) - h x)
      2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
    let J := fun y ↦ ψ (q y) * h (q y) + fderiv ℝ ψ (q y) (halfSpaceBasis e i) * g (q y)
    MemLp J 2 (volume.restrict upperHalfPlane) ∧
    (∀ n, MemLp (withinPartial (fun y ↦ ψ (q y) * f n (q y)) i) 2 (volume.restrict upperHalfPlane)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦ withinPartial (fun x ↦ ψ (q x) * f n (q x)) i y - J y)
      2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  intro q J
  obtain ⟨hJ, hn, ht⟩ := BoundaryLeibnizConvergence.halfPlane μ e z hK ψ hψ i hsupport hz hf hg hd hh htf htd
  have he (n : ℕ) :
      (fun y ↦ ψ (q y) * fderivWithin ℝ (f n) (range I) (q y) (halfSpaceBasis e i) +
        fderiv ℝ ψ (q y) (halfSpaceBasis e i) * f n (q y)) =ᵐ[volume.restrict upperHalfPlane]
        withinPartial (fun y ↦ ψ (q y) * f n (q y)) i := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with y hy
    exact (AffineCutoffWithinDerivative.within e z ψ (f n) (hψ.of_le (by norm_num)) hz (hreg n) i hy).symm
  refine ⟨hJ, fun n ↦ (hn n).ae_eq (he n), ht.congr fun n ↦ ?_⟩
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_ae ((he n).sub (Filter.EventuallyEq.rfl (f := J)))

/-- Original energy tests supply the within-chart regularity needed by the
localized derivative identity; no regularity across the artificial chart edge
is required because the cutoff support stays in the actual target. -/
theorem chart_test_regular {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
    (ν : Measure M) (c : M) (ψ : E → ℝ) {K : Set E}
    (hKT : K ⊆ (extChartAt I c).target) (hsupport : tsupport ψ ∩ range I ⊆ K)
    (u : DirichletEnergySeminorm.Test I ν) :
    ∀ y ∈ tsupport ψ ∩ range I,
      DifferentiableWithinAt ℝ (DirichletEnergySeminorm.fn I ν u ∘ (extChartAt I c).symm) (range I) y := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 1 (DirichletEnergySeminorm.fn I ν u) :=
    (show ↥(DirichletEnergyTests.tests I) from u).property.1.of_le (by norm_num)
  intro y hy
  have h := hf.contMDiffAt.comp_contMDiffWithinAt y
    (contMDiffWithinAt_extChartAt_symm_range (n := 1) c (hKT (hsupport hy)))
  exact h.contDiffWithinAt.differentiableWithinAt one_ne_zero

end SteklovLean.BoundaryWithinDerivativeConvergence

/-- info: 'SteklovLean.BoundaryWithinDerivativeConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWithinDerivativeConvergence.tendsto

/-- info: 'SteklovLean.BoundaryWithinDerivativeConvergence.chart_test_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryWithinDerivativeConvergence.chart_test_regular
