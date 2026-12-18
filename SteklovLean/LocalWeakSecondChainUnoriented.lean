module

public import SteklovLean.LocalJacobianOrientation
public import SteklovLean.LocalWeakSecondChain

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LocalWeakSecondChainUnoriented
open WeakDeriv LocalWeakChainRule LocalWeakSecondChain
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (b : Basis (Fin 2) ℝ E) (e : OpenPartialHomeomorph E F)

/-- Every source point has a neighbourhood on which the actual second weak
chain rule holds, with no orientation or Jacobian-sign premise. The reference
linear equivalence and positive normalized determinant are constructed inside. -/
theorem exists_neighbourhood (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    (f : E → ℝ) (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    (H : ∀ i k, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i k) (b i) (b k) e.source)
    {x : E} (hx : x ∈ e.source) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ∀ v w : F, HasWeakSecondLineDerivAtOnLocallyL2 ν (f ∘ e.symm)
        (inverseFirst b e g v) (inverseSecond b e g h v w) v w (e.target ∩ e.symm ⁻¹' U) := by
  obtain ⟨L, U, hU, hxU, hUs, _, _, hj⟩ := LocalJacobianOrientation.exists_positive e he hi hx
  refine ⟨U, hU, hxU, hUs, ?_⟩
  intro v w
  let t := e.restrOpen U hU
  have ht : ContDiffOn ℝ 2 t t.source := he.mono inter_subset_left
  have hti : ContDiffOn ℝ 2 t.symm t.target := hi.mono inter_subset_left
  have hH (i k : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i k)
      (b i) (b k) t.source := (H i k).restrict inter_subset_left
  exact LocalWeakSecondChain.second μ ν b L t ht hti
    (fun y hy ↦ hj y hy.2) f g h hH v w

end SteklovLean.LocalWeakSecondChainUnoriented

/-- info: 'SteklovLean.LocalWeakSecondChainUnoriented.exists_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondChainUnoriented.exists_neighbourhood
