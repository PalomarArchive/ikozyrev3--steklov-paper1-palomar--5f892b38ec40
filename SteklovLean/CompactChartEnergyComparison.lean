module

public import SteklovLean.ImmersionChartFlux
public import SteklovLean.ContGrad

@[expose] public section

/-! # Compact chart bounds from the original immersion
The area and coordinate-axis energy constants are derived from compactness
and the actual positive induced Gram determinant. They are independent of
any test scalar. Integration and global Poincare remain separate steps.
-/
noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.CompactChartEnergyComparison
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open ImmersionChartConormal ImmersionChartFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- A compact part of a genuine chart supplies uniform upper bounds for area
and for each axis energy divided by area; neither is a supplied estimate. -/
theorem exists_geometry_bound {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, area F b c p ≤ C ∧
      ∀ i : Fin 2, metricCoeff F b c i i p ≤ C * area F b c p := by
  have ha : ContinuousOn (area F b c) K := fun p hp ↦
    (contMDiffAt_area F b c p (hKS hp)).continuousAt.continuousWithinAt
  have hr (i : Fin 2) : ContinuousOn
      (fun p ↦ metricCoeff F b c i i p / area F b c p) K := by
    have hm : ContinuousOn (metricCoeff F b c i i) K := fun p hp ↦
      (contMDiffAt_metricCoeff F b c p (hKS hp) i i).continuousAt.continuousWithinAt
    exact hm.div ha (fun p hp ↦ (area_pos F b c p (hKS hp)).ne')
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ha
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hr 0)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hr 1)
  let C := 1 + |A| + |B| + |D|
  have hCA : A ≤ C := by dsimp [C]; linarith [le_abs_self A, abs_nonneg B, abs_nonneg D]
  have hCB : B ≤ C := by dsimp [C]; linarith [le_abs_self B, abs_nonneg A, abs_nonneg D]
  have hCD : D ≤ C := by dsimp [C]; linarith [le_abs_self D, abs_nonneg A, abs_nonneg B]
  refine ⟨C, by dsimp [C]; positivity, fun p hp ↦ ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hA p hp).trans hCA)
  · intro i
    apply (div_le_iff₀ (area_pos F b c p (hKS hp))).mp
    fin_cases i
    · exact (le_abs_self _).trans ((hB p hp).trans hCB)
    · exact (le_abs_self _).trans ((hD p hp).trans hCD)

/-- The original metric pairing with a chart axis is bounded by the actual
area-weighted physical energy, uniformly on a compact chart region. In an
application v is the physical gradient of the scalar. -/
theorem exists_energy_bound {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, area F b c p ≤ C ∧
      ∀ (v : TangentSpace I p) (i : Fin 2),
        (firstFundamentalForm F p v (axis b c i p))^2 ≤
          C * (area F b c p * firstFundamentalForm F p v v) := by
  obtain ⟨C, hC, hb⟩ := exists_geometry_bound F b c hK hKS
  refine ⟨C, hC, fun p hp ↦ ⟨(hb p hp).1, fun v i ↦ ?_⟩⟩
  have hcs := real_inner_mul_inner_self_le
    (ambientDifferential F p v) (ambientDifferential F p (axis b c i p))
  change firstFundamentalForm F p v (axis b c i p) *
      firstFundamentalForm F p v (axis b c i p) ≤
    firstFundamentalForm F p v v * metricCoeff F b c i i p at hcs
  have hv : 0 ≤ firstFundamentalForm F p v v := real_inner_self_nonneg
  have hb' := mul_le_mul_of_nonneg_left ((hb p hp).2 i) hv
  nlinarith only [hcs, hb']

/-- The estimate applies to the literal manifold differential and gradient
under the metric induced by F, with one constant for every scalar function. -/
theorem exists_gradient_bound [FiniteDimensional ℝ E]
    {K : Set M} (hK : IsCompact K) (hKS : K ⊆ (chartAt H c).source) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, area F b c p ≤ C ∧
      ∀ (f : M → ℝ) (i : Fin 2),
        (mvfderiv I f p (axis b c i p))^2 ≤
          C * (area F b c p * ‖ContGrad.grad I f p‖^2) := by
  intro g instMetric instContinuous
  obtain ⟨C, hC, hb⟩ := exists_energy_bound F b c hK hKS
  refine ⟨C, hC, fun p hp ↦ ⟨(hb p hp).1, fun f i ↦ ?_⟩⟩
  have h := (hb p hp).2 (ContGrad.grad I f p) i
  rw [ContGrad.mvfderiv_eq_inner_grad]
  change (inner ℝ (ContGrad.grad I f p) (axis b c i p))^2 ≤
    C * (area F b c p * inner ℝ (ContGrad.grad I f p) (ContGrad.grad I f p)) at h
  simpa only [real_inner_self_eq_norm_sq] using h

end SteklovLean.CompactChartEnergyComparison

/-- info: 'SteklovLean.CompactChartEnergyComparison.exists_geometry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartEnergyComparison.exists_geometry_bound

/-- info: 'SteklovLean.CompactChartEnergyComparison.exists_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartEnergyComparison.exists_energy_bound

/-- info: 'SteklovLean.CompactChartEnergyComparison.exists_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartEnergyComparison.exists_gradient_bound
