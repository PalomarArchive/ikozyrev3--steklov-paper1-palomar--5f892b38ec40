module

public import SteklovLean.LocalWeakChainLp

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.LocalWeakSecondChain
open WeakDeriv LocalWeakChainRule

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (b : Basis (Fin 2) ℝ E) (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

/-- The ordered second inverse-chain reading, using the actual derivative
of each inverse-Jacobian coefficient and both original weak orders. -/
def inverseSecond (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    (v w : F) (y : F) : ℝ :=
  ∑ i, (b.coord i (fderiv ℝ e.symm y v) * inverseFirst b e (h i) w y +
    g i (e.symm y) * fderiv ℝ (fun z ↦ b.coord i (fderiv ℝ e.symm z v)) y w)

private theorem add_graph {f₁ f₂ g₁ g₂ : F → ℝ} {w : F} {U : Set F}
    (H₁ : HasWeakLineDerivAtOnLocallyL2 ν f₁ g₁ w U)
    (H₂ : HasWeakLineDerivAtOnLocallyL2 ν f₂ g₂ w U) :
    HasWeakLineDerivAtOnLocallyL2 ν (fun y ↦ f₁ y+f₂ y) (fun y ↦ g₁ y+g₂ y) w U := by
  refine ⟨H₁.1.add H₂.1 ?_ ?_ ?_ ?_, ?_⟩
  · intro φ hφ hc hs
    exact WeakC1Tests.integrable_mul_fderiv_test w (H₁.2 _ hc hs).1
      (hφ.of_le (by norm_num)) hc Subset.rfl
  · intro φ hφ hc hs
    exact WeakC1Tests.integrable_mul_fderiv_test w (H₂.2 _ hc hs).1
      (hφ.of_le (by norm_num)) hc Subset.rfl
  · intro φ hφ hc hs
    exact WeakDeriv.integrable_mul_test_of_memLp_restrict
      (H₁.2 _ hc hs).2 hφ.continuous hc Subset.rfl
  · intro φ hφ hc hs
    exact WeakDeriv.integrable_mul_test_of_memLp_restrict
      (H₂.2 _ hc hs).2 hφ.continuous hc Subset.rfl
  · intro K hK hKU
    exact ⟨((H₁.2 K hK hKU).1).add (H₂.2 K hK hKU).1,
      ((H₁.2 K hK hKU).2).add (H₂.2 K hK hKU).2⟩

/-- A genuine local nonlinear second chain rule. Smoothness belongs only
to the coordinate map. Both weak identities and all compact-local L2 slots
are derived from the original local second family, with no global raw data. -/
theorem second (he : ContDiffOn ℝ 2 e e.source)
    (hi : ContDiffOn ℝ 2 e.symm e.target)
    (hj : ∀ x ∈ e.source, 0 < LocalHaarJacobian.jacobian L e x)
    (f : E → ℝ) (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    (H : ∀ i k, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (h i k) (b i) (b k) e.source)
    (v w : F) :
    HasWeakSecondLineDerivAtOnLocallyL2 ν (f ∘ e.symm) (inverseFirst b e g v)
      (inverseSecond b e g h v w) v w e.target := by
  have Hf (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ f (g i) (b i) e.source :=
    ⟨(H i i).1.1, fun K hK hs ↦ ⟨((H i i).2 K hK hs).1, ((H i i).2 K hK hs).2.1⟩⟩
  have Hg (i k : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ (g i) (h i k) (b k) e.source :=
    ⟨(H i k).1.2, fun K hK hs ↦ ((H i k).2 K hK hs).2⟩
  have Hfirst := LocalWeakChainLp.weak_derivative_locallyL2 μ ν b L e he hi hj f g Hf v
  have Hcomp (i : Fin 2) := LocalWeakChainLp.weak_derivative_locallyL2 μ ν b L e he hi hj
    (g i) (h i) (Hg i) w
  have hc (i : Fin 2) : ContDiffOn ℝ 1 (fun y ↦ b.coord i (fderiv ℝ e.symm y v)) e.target := by
    intro y hy
    have hd : ContDiffAt ℝ 1 (fderiv ℝ e.symm) y :=
      (hi.contDiffAt (e.open_target.mem_nhds hy)).fderiv_right (by norm_num)
    exact ((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp y
      (hd.clm_apply contDiffAt_const)).contDiffWithinAt
  have Hprod (i : Fin 2) := WeakC1Multiplier.mul_contDiffOn (Hcomp i) e.open_target (hc i)
  have Hsum := add_graph ν (Hprod 0) (Hprod 1)
  apply Hfirst.second
  convert Hsum using 1 <;> ext y <;>
    simp only [inverseFirst, inverseSecond, Fin.sum_univ_two, Function.comp_def]

/-- The coefficient derivative in the weak rule is the true second
Frechet derivative of the inverse coordinate map. -/
theorem coefficient_derivative (hi : ContDiffOn ℝ 2 e.symm e.target)
    {y : F} (hy : y ∈ e.target) (i : Fin 2) (v w : F) :
    fderiv ℝ (fun z ↦ b.coord i (fderiv ℝ e.symm z v)) y w =
      b.coord i (fderiv ℝ (fderiv ℝ e.symm) y w v) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ e.symm) y :=
    (hi.contDiffAt (e.open_target.mem_nhds hy)).fderiv_right (by norm_num)
  have hD := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp y
    ((hd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v y))
  simpa [Function.comp_def] using congrArg (fun A ↦ A w) hD.fderiv

/-- The local second reading has the actual Hessian chain-rule expansion,
including the inverse-map acceleration term multiplying the original first reading. -/
theorem expansion (hi : ContDiffOn ℝ 2 e.symm e.target)
    (g : Fin 2 → E → ℝ) (h : Fin 2 → Fin 2 → E → ℝ)
    {y : F} (hy : y ∈ e.target) (v w : F) :
    inverseSecond b e g h v w y =
      (∑ i, ∑ k, b.coord i (fderiv ℝ e.symm y v) *
        (b.coord k (fderiv ℝ e.symm y w) * h i k (e.symm y))) +
      ∑ i, g i (e.symm y) * b.coord i (fderiv ℝ (fderiv ℝ e.symm) y w v) := by
  simp only [inverseSecond, inverseFirst, coefficient_derivative b e hi hy,
    Finset.mul_sum, Finset.sum_add_distrib]

end SteklovLean.LocalWeakSecondChain

/-- info: 'SteklovLean.LocalWeakSecondChain.inverseSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondChain.inverseSecond

/-- info: 'SteklovLean.LocalWeakSecondChain.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondChain.second

/-- info: 'SteklovLean.LocalWeakSecondChain.coefficient_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondChain.coefficient_derivative

/-- info: 'SteklovLean.LocalWeakSecondChain.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondChain.expansion
