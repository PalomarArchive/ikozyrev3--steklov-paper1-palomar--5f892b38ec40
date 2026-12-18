module

public import SteklovLean.ImmersionChartFlux
public import SteklovLean.ContGrad

@[expose] public section

/-!
# Intrinsic chart area and uniform energy comparisons

Use the existing Riemannian volume Gram matrix for any continuous metric.
The positive area density and all compact comparison constants are proved
from that metric. No ambient immersion or scalar-dependent bound is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianChartArea

open ImmersionChartConormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- The density of the existing intrinsic Riemannian volume in a chart. -/
def area (p : M) : ℝ := Real.sqrt (chartGram I b c p).det

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
theorem area_pos (p : M) (hp : p ∈ (chartAt H c).source) : 0 < area I b c p :=
  Real.sqrt_pos.mpr (det_chartGram_pos I b (by simpa only [extChartAt_source] using hp))

theorem continuousOn_area : ContinuousOn (area I b c) (chartAt H c).source := by
  have h := (continuousOn_sqrt_det_chartGram I b c).comp
    (continuousOn_extChartAt c) (extChartAt I c).mapsTo
  rw [← extChartAt_source (I := I) (x := c)]
  apply h.congr
  intro p hp
  dsimp only [Function.comp_def]
  rw [(extChartAt I c).left_inv hp]
  rfl

theorem continuousAt_area (p : M) (hp : p ∈ (chartAt H c).source) :
    ContinuousAt (area I b c) p :=
  (continuousOn_area I b c).continuousAt ((chartAt H c).open_source.mem_nhds hp)

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- This is exactly the density already used by the global volume measure. -/
theorem chartDensity_eq {y : E} (hy : y ∈ (extChartAt I c).target) :
    riemannianChartDensity I b c y =
      ENNReal.ofReal (area I b c ((extChartAt I c).symm y)) :=
  riemannianChartDensity_of_mem I b c hy

/-- A chart-axis norm bound relative to the actual volume density, with
one constant for every vector or differential on the compact region. -/
theorem exists_geometry_bound {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, area I b c p ≤ C ∧
      ∀ i : Fin 2, ‖axis (I := I) b c i p‖^2 ≤ C * area I b c p := by
  have ha := (continuousOn_area I b c).mono hKS
  have hr (i : Fin 2) : ContinuousOn
      (fun p ↦ ‖axis (I := I) b c i p‖^2 / area I b c p) K := by
    have hn : ContinuousOn (fun p ↦ ‖axis (I := I) b c i p‖) K :=
      (RiemannianGradient.continuousOn_norm_frame
        (trivializationAt E (TangentSpace I) c) b i).mono hKS
    exact (hn.pow 2).div ha (fun p hp ↦ (area_pos I b c p (hKS hp)).ne')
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
    apply (div_le_iff₀ (area_pos I b c p (hKS hp))).mp
    fin_cases i
    · exact (le_abs_self _).trans ((hB p hp).trans hCB)
    · exact (le_abs_self _).trans ((hD p hp).trans hCD)

/-- The same uniform bound controls the literal manifold differential by
the physical gradient energy for every scalar, without regularity input. -/
theorem exists_gradient_bound [FiniteDimensional ℝ E]
    {K : Set M} (hK : IsCompact K) (hKS : K ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, area I b c p ≤ C ∧
      ∀ (f : M → ℝ) (i : Fin 2),
        (mvfderiv I f p (axis b c i p))^2 ≤
          C * (area I b c p * ‖ContGrad.grad I f p‖^2) := by
  obtain ⟨C, hC, hb⟩ := exists_geometry_bound I b c hK hKS
  refine ⟨C, hC, fun p hp ↦ ⟨(hb p hp).1, fun f i ↦ ?_⟩⟩
  rw [ContGrad.mvfderiv_eq_inner_grad]
  have hcs := real_inner_mul_inner_self_le (ContGrad.grad I f p) (axis b c i p)
  simp only [real_inner_self_eq_norm_sq] at hcs
  have h := mul_le_mul_of_nonneg_left ((hb p hp).2 i) (sq_nonneg ‖ContGrad.grad I f p‖)
  nlinarith only [hcs, h]

/-- The reciprocal density is uniformly bounded on each compact chart
region, so coordinate mass is controlled by physical mass. -/
theorem exists_inverse_bound {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ (chartAt H c).source) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ K, 1 ≤ D * area I b c p := by
  have hi := ((continuousOn_area I b c).mono hKS).inv₀
    (fun p hp ↦ (area_pos I b c p (hKS hp)).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hi
  refine ⟨1 + |B|, by positivity, ?_⟩
  intro p hp
  have hb : (area I b c p)⁻¹ ≤ 1 + |B| :=
    (le_abs_self _).trans ((hB p hp).trans (by linarith [le_abs_self B]))
  apply (div_le_iff₀ (area_pos I b c p (hKS hp))).mp
  simpa only [one_div] using hb

end SteklovLean.RiemannianChartArea

/-- info: 'SteklovLean.RiemannianChartArea.exists_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartArea.exists_gradient_bound

/-- info: 'SteklovLean.RiemannianChartArea.exists_inverse_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartArea.exists_inverse_bound
