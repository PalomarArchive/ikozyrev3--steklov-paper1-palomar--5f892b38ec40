module

public import SteklovLean.MinimalConjugateMetric
public import SteklovLean.DetOneQuadratic
public import SteklovLean.ImmersionFluxPositive

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxElliptic
open ImmersionCoordinates ImmersionChartFlux ImmersionChartConormal
open ImmersionFluxDerivatives ImmersionChartFluxCalculus MinimalConjugateMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The original variable flux matrix has a uniform positive ellipticity
bound on each compact subset of its physical chart source, including boundary points. -/
theorem on_compact {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ ξ : Fin 2 → ℝ,
      ξ 0 ^ 2 + ξ 1 ^ 2 ≤ C *
        (∑ i, ∑ j, ξ i * fluxCoeff F b c i j p * ξ j) := by
  have ht : ContinuousOn (fun p ↦ fluxCoeff F b c 0 0 p + fluxCoeff F b c 1 1 p) K := by
    intro p hp
    exact ((contMDiffAt_fluxCoeff F b c p (hKS hp) 0 0).continuousAt.add
      (contMDiffAt_fluxCoeff F b c p (hKS hp) 1 1).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ht
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp ξ
  have hq : 0 ≤ ∑ i, ∑ j, ξ i * fluxCoeff F b c i j p * ξ j := by
    by_cases hx : ξ = 0
    · simp [hx]
    · exact (ImmersionFluxPositive.quadratic_pos F b c p (hKS hp) ξ hx).le
  have htrace : fluxCoeff F b c 0 0 p + fluxCoeff F b c 1 1 p ≤ max C 1 :=
    (le_abs_self _).trans ((hC p hp).trans (le_max_left _ _))
  have h := DetOneQuadratic.lower (fluxMatrix F b c p)
    (fluxCoeff_symm F b c p (hKS hp) 1 0) (det_fluxMatrix F b c p (hKS hp)) ξ
  exact h.trans (mul_le_mul_of_nonneg_right htrace hq)

end SteklovLean.ImmersionFluxElliptic

/-- info: 'SteklovLean.ImmersionFluxElliptic.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxElliptic.on_compact
