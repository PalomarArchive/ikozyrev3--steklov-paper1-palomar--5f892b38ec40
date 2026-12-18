module

public import SteklovLean.InteriorChartSecondWeakTransport
public import SteklovLean.LocalWeakTensorChain

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function Module
open scoped Topology ContDiff Manifold
namespace SteklovLean.InteriorChartTensorWeakTransport
open WeakDeriv InteriorCoordinateTransition LocalWeakChainRule LocalWeakSecondChain
open WeakCotangentTransition WeakCorrectedHessianTransition CovariantHessianTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual interior inverse differential is the original transition coefficient. -/
theorem first_derivative (a c : M) (y : E) :
    fderiv ℝ (transition I a c).symm y = extCoordChangeFirst (I := I) a c y := rfl

/-- The actual second Frechet derivative agrees with the ordered applied
transition derivative, on its genuine open interior target. -/
theorem second_derivative (a c : M) {y : E} (hy : y ∈ (transition I a c).target) (v w : E) :
    fderiv ℝ (fderiv ℝ (transition I a c).symm) y v w =
      extCoordChangeSecond (I := I) a c y v w := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (transition I a c).symm) y :=
    (((regularity I a c).2.contDiffAt ((transition I a c).open_target.mem_nhds hy)).fderiv_right (by norm_num))
  change _ = fderiv ℝ (fun z ↦ fderiv ℝ (transition I a c).symm z w) y v
  rw [fderiv_clm_apply (hd.differentiableAt (by norm_num)) (differentiableAt_const w)]
  simp

/-- Exact tensor identification in the original atlas conventions. -/
theorem second_reading (b : Basis (Fin 2) ℝ E) (a c : M)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {y : E} (hy : y ∈ (transition I a c).target) (v w : E) :
    inverseSecond b (transition I a c) g h v w y =
      rawSecondChain (extCoordChangeFirst (I := I) a c y) (extCoordChangeSecond (I := I) a c y)
        (basisCovector b (fun i ↦ g i ((transition I a c).symm y)))
        (basisBilinear b (fun i k ↦ h i k ((transition I a c).symm y))) v w := by
  rw [LocalWeakTensorChain.second_eq b (transition I a c) (regularity I a c).2 g h hy v w]
  have hB : (fun v w ↦ fderiv ℝ (fderiv ℝ (transition I a c).symm) y v w) =
      extCoordChangeSecond (I := I) a c y := by
    funext v w
    exact second_derivative I a c hy v w
  rw [hB, first_derivative]

/-- Derive the local target tensor weak graph for actual manifold charts,
with the same scalar and original transition coefficients. -/
theorem exists_target_region (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (a c : M) (f : M → ℝ)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {S : Set E} (hS : IsOpen S)
    (H : ∀ i k, HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I a f)
      (g i) (h i k) (b i) (b k) S)
    {x : E} (hx : x ∈ (transition I a c).source) (hxS : x ∈ S) :
    ∃ V : Set E, IsOpen V ∧ transition I a c x ∈ V ∧ V ⊆ (transition I a c).target ∧
      ∀ v w : E, HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
        (fun y ↦ basisCovector b (fun i ↦ g i ((transition I a c).symm y))
          (extCoordChangeFirst (I := I) a c y v))
        (fun y ↦ rawSecondChain (extCoordChangeFirst (I := I) a c y)
          (extCoordChangeSecond (I := I) a c y)
          (basisCovector b (fun i ↦ g i ((transition I a c).symm y)))
          (basisBilinear b (fun i k ↦ h i k ((transition I a c).symm y))) v w) v w V := by
  obtain ⟨V, hV, hxV, hVt, hg⟩ := InteriorChartSecondWeakTransport.exists_target_region
    I μ b a c f g h hS H hx hxS
  refine ⟨V, hV, hxV, hVt, ?_⟩
  intro v w
  exact (hg v w).congr_on (fun _ _ ↦ rfl)
    (fun y _ ↦ LocalWeakTensorChain.first_eq b (transition I a c) g y v)
    (fun y hy ↦ second_reading I b a c g h (hVt hy) v w)

end SteklovLean.InteriorChartTensorWeakTransport

/-- info: 'SteklovLean.InteriorChartTensorWeakTransport.first_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartTensorWeakTransport.first_derivative

/-- info: 'SteklovLean.InteriorChartTensorWeakTransport.second_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartTensorWeakTransport.second_derivative

/-- info: 'SteklovLean.InteriorChartTensorWeakTransport.second_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartTensorWeakTransport.second_reading

/-- info: 'SteklovLean.InteriorChartTensorWeakTransport.exists_target_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartTensorWeakTransport.exists_target_region
