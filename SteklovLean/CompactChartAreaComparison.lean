module

public import SteklovLean.CompactChartEnergyComparison

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompactChartAreaComparison
open ImmersionCoordinates ImmersionChartFlux
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- Compactness and positivity of the actual induced area control coordinate
mass by physical mass. The lower area estimate is derived before any scalar. -/
theorem exists_inverse_bound {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ K, 1 ≤ D * area F b c p := by
  have ha : ContinuousOn (area F b c) K := fun p hp ↦
    (contMDiffAt_area F b c p (hKS hp)).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun p ↦ (area F b c p)⁻¹) K :=
    ha.inv₀ (fun p hp ↦ (area_pos F b c p (hKS hp)).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hi
  refine ⟨1 + |B|, by positivity, ?_⟩
  intro p hp
  have hb : (area F b c p)⁻¹ ≤ 1 + |B| :=
    (le_abs_self _).trans ((hB p hp).trans (by linarith [le_abs_self B]))
  apply (div_le_iff₀ (area_pos F b c p (hKS hp))).mp
  simpa only [one_div] using hb

end SteklovLean.CompactChartAreaComparison

/-- info: 'SteklovLean.CompactChartAreaComparison.exists_inverse_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartAreaComparison.exists_inverse_bound
