module

public import SteklovLean.WeakMixedDerivativeRecovery
public import SteklovLean.WeakCorrectedHessianTransition
public import SteklovLean.InducedCorrectedHessianBundle

@[expose] public section

noncomputable section
open MeasureTheory Set Manifold
open scoped ContDiff BigOperators
namespace SteklovLean.WeakSecondSymmetry
open WeakDeriv WeakCorrectedHessianTransition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Opposite ordered second weak derivatives of the same scalar agree AE
on their common open test domain. -/
theorem mixed (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g k h l : E → ℝ} {v w : E} {S : Set E} (hS : IsOpen S)
    (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f g h v w S)
    (K : HasWeakSecondLineDerivAtOnLocallyL2 μ f k l w v S) :
    ∀ᵐ x ∂μ, x ∈ S → h x = l x := by
  have hfg : HasWeakLineDerivAtOnLocallyL2 μ f g v S :=
    ⟨H.1.1, fun C hC hCS ↦ ⟨(H.2 C hC hCS).1, (H.2 C hC hCS).2.1⟩⟩
  have hfk : HasWeakLineDerivAtOnLocallyL2 μ f k w S :=
    ⟨K.1.1, fun C hC hCS ↦ ⟨(K.2 C hC hCS).1, (K.2 C hC hCS).2.1⟩⟩
  have hgh : HasWeakLineDerivAtOnLocallyL2 μ g h w S :=
    ⟨H.1.2, fun C hC hCS ↦ ⟨(H.2 C hC hCS).2.1, (H.2 C hC hCS).2.2⟩⟩
  have hkl : HasWeakLineDerivAtOnLocallyL2 μ k l v S :=
    ⟨K.1.2, fun C hC hCS ↦ ⟨(K.2 C hC hCS).2.1, (K.2 C hC hCS).2.2⟩⟩
  exact (WeakMixedDerivativeRecovery.recover μ hfg hfk hgh).unique_on hS hkl

/-- A finite family has a single full-measure set on which all matrix entries
are symmetric. -/
theorem family {ι : Type*} [Fintype ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : ι → E) {f : E → ℝ} {g : ι → E → ℝ} {J : ι → ι → E → ℝ}
    {S : Set E} (hS : IsOpen S)
    (H : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (J i j) (b i) (b j) S) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ i j, J i j x = J j i x := by
  have h : ∀ i j, ∀ᵐ x ∂μ, x ∈ S → J i j x = J j i x :=
    fun i j ↦ mixed μ hS (H i j) (H j i)
  have hh := (ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (h i)))
  filter_upwards [hh] with x hx hxS i j
  exact hx i j hxS

/-- Symmetric basis coefficients reconstruct a symmetric continuous bilinear form. -/
theorem basisBilinear_symm {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (J : ι → ι → ℝ) (hJ : ∀ i j, J i j = J j i)
    (v w : E) : basisBilinear b J v w = basisBilinear b J w v := by
  classical
  simp only [basisBilinear, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    WeakCotangentTransition.basisCovector_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hJ j i]
  change (b.coord j v) * (J i j * b.coord i w) =
    (b.coord i w) * (J i j * b.coord j v)
  ring

/-- Correcting a weak second family by the actual torsion-free induced
connection preserves symmetry on the full model-chart target inside the
open weak-test domain. -/
theorem corrected_family {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (c : M) {f : E → ℝ} {g : Fin 2 → E → ℝ} {J : Fin 2 → Fin 2 → E → ℝ}
    {S : Set E} (hS : IsOpen S)
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (J i j) (b i) (b j) S) :
    ∀ᵐ y ∂μ, y ∈ S → y ∈ (extChartAt I c).target → ∀ v w : E,
      CovariantHessianTransition.correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (basisBilinear b (fun i j ↦ J i j y))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F c ((extChartAt I c).symm y)) v w =
      CovariantHessianTransition.correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (basisBilinear b (fun i j ↦ J i j y))
        (InducedLeviChristoffelTransition.inducedLeviChristoffel F c ((extChartAt I c).symm y)) w v := by
  filter_upwards [family μ b hS hweak] with y hy hyS hyT v w
  simp only [CovariantHessianTransition.correctedChartHessian_apply]
  rw [basisBilinear_symm b _ (hy hyS) v w,
    InducedCorrectedHessianBundle.inducedLeviChristoffel_symm F c _
      (by simpa only [extChartAt_source] using (extChartAt I c).map_target hyT) v w]

end SteklovLean.WeakSecondSymmetry

/-- info: 'SteklovLean.WeakSecondSymmetry.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSecondSymmetry.mixed

/-- info: 'SteklovLean.WeakSecondSymmetry.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSecondSymmetry.family

/-- info: 'SteklovLean.WeakSecondSymmetry.basisBilinear_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSecondSymmetry.basisBilinear_symm

/-- info: 'SteklovLean.WeakSecondSymmetry.corrected_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakSecondSymmetry.corrected_family
