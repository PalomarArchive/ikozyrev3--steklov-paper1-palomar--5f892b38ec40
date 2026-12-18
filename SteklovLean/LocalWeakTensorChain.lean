module

public import SteklovLean.LocalWeakSecondChain
public import SteklovLean.WeakCorrectedHessianTransition

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LocalWeakTensorChain
open WeakDeriv WeakCotangentTransition WeakCorrectedHessianTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (b : Basis (Fin 2) ℝ E) (e : OpenPartialHomeomorph E E)

/-- The inverse first reading is the original reconstructed covector
applied to the actual inverse differential. -/
theorem first_eq (g : Fin 2 → E → ℝ) (y v : E) :
    LocalWeakChainRule.inverseFirst b e g v y =
      basisCovector b (fun i ↦ g i (e.symm y)) (fderiv ℝ e.symm y v) := by
  simp only [LocalWeakChainRule.inverseFirst, basisCovector_apply, mul_comm]

/-- The second weak chain reading is exactly the raw tensor chain.
Only the smooth inverse map's second derivative is symmetrized; symmetry
of the original weak second coefficients is not assumed. -/
theorem second_eq (hi : ContDiffOn ℝ 2 e.symm e.target)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {y : E} (hy : y ∈ e.target) (v w : E) :
    LocalWeakSecondChain.inverseSecond b e g h v w y =
      rawSecondChain (fderiv ℝ e.symm y) (fun v w ↦ fderiv ℝ (fderiv ℝ e.symm) y v w)
        (basisCovector b (fun i ↦ g i (e.symm y)))
        (basisBilinear b (fun i k ↦ h i k (e.symm y))) v w := by
  rw [LocalWeakSecondChain.expansion b e hi g h hy v w]
  have hs := (hi.contDiffAt (e.open_target.mem_nhds hy)).isSymmSndFDerivAt (by norm_num) w v
  rw [hs]
  simp [rawSecondChain, basisBilinear, basisCovector_apply, Fin.sum_univ_two]
  <;> ring

/-- The actual local nonlinear weak graph in the tensor notation consumed
by corrected-Hessian compatibility. No transported graph is a premise. -/
theorem second_graph (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure E) [ν.IsAddHaarMeasure] (L : E ≃L[ℝ] E)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hj : ∀ x ∈ e.source, 0 < LocalHaarJacobian.jacobian L e x)
    (f : E → ℝ) (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    (H : ∀ i k, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i k) (b i) (b k) e.source)
    (v w : E) :
    HasWeakSecondLineDerivAtOnLocallyL2 ν (f ∘ e.symm)
      (fun y ↦ basisCovector b (fun i ↦ g i (e.symm y)) (fderiv ℝ e.symm y v))
      (fun y ↦ rawSecondChain (fderiv ℝ e.symm y)
        (fun v w ↦ fderiv ℝ (fderiv ℝ e.symm) y v w)
        (basisCovector b (fun i ↦ g i (e.symm y)))
        (basisBilinear b (fun i k ↦ h i k (e.symm y))) v w) v w e.target := by
  have ht := LocalWeakSecondChain.second μ ν b L e he hi hj f g h H v w
  exact ht.congr_on (fun _ _ ↦ rfl) (fun y _ ↦ first_eq b e g y v)
    (fun y hy ↦ second_eq b e hi g h hy v w)

end SteklovLean.LocalWeakTensorChain

/-- info: 'SteklovLean.LocalWeakTensorChain.first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakTensorChain.first_eq

/-- info: 'SteklovLean.LocalWeakTensorChain.second_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakTensorChain.second_eq

/-- info: 'SteklovLean.LocalWeakTensorChain.second_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakTensorChain.second_graph
