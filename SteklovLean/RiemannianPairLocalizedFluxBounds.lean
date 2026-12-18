module

public import SteklovLean.RiemannianPairFluxBounds
public import SteklovLean.RiemannianPairSmoothFluxExtension
public import SteklovLean.VariableEllipticCutoffSource

@[expose] public section

/-!
# Geometric bounds for the twice-localized pair coefficient

The global weak equation uses a smooth outer extension of the genuine metric
coefficient.  A second cutoff localizes that equation.  On the inner energy
ball and all of its allowed translates both cutoffs are one, so the coefficient
and its difference quotient are literally the geometric ones.  This module
packages that fact in the precise form consumed by the weak `H² → H³` theorem.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairLocalizedFluxBounds

open PlaneDifferenceIntegration

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- All coefficient hypotheses of the local weak `H³` gain follow from the
intrinsic metric once the two cutoffs are flat on the relevant endpoints. -/
theorem on_ball (x : E) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall x (4*r) ⊆ ClosableManifold.chartU I c)
    (ψ ζ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hζ : ContDiff ℝ ∞ ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I c)
    (hψone : ∀ y ∈ L '' Metric.closedBall x (3*r), ψ y = 1)
    (hζone : ∀ y ∈ L '' Metric.closedBall x (4*r), ζ y = 1)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hshift : ∀ y ∈ L '' Metric.closedBall x (2*r),
      ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ₀ →
        y + h • v ∈ L '' Metric.closedBall x (3*r)) :
    let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
    let A := VariableEllipticCutoffSource.coefficient ψ a
    let K := L '' Metric.closedBall x (2*r)
    ∃ κ C B δ : ℝ, 0 < κ ∧ 0 < C ∧ 0 < B ∧ 0 < δ ∧
      ∀ (q : Fin 2) (h : ℝ), ‖h • w q‖ < δ →
        (∀ i j, ContinuousOn (fun y ↦ A i j (y + h • w q)) K) ∧
        (∀ i j, ContinuousOn (quotient (A i j) (w q) h) K) ∧
        (∀ y ∈ K, ∀ ξ : Fin 2 → ℝ,
          κ * (∑ i : Fin 2, (ξ i)^2) ≤
            ∑ i : Fin 2, ∑ j : Fin 2, ξ i * A i j (y + h • w q) * ξ j) ∧
        (∀ y ∈ K, (∑ i : Fin 2, ∑ j : Fin 2,
          (A i j (y + h • w q))^2) ≤ C) ∧
        ∀ y ∈ K, (∑ i : Fin 2, ∑ j : Fin 2,
          (quotient (A i j) (w q) h y)^2) ≤ B := by
  dsimp only
  let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
  let A := VariableEllipticCutoffSource.coefficient ψ a
  let K := L '' Metric.closedBall x (2*r)
  have ha : ∀ i j, ContDiff ℝ ∞ (a i j) := fun i j ↦
    RiemannianPairSmoothFluxExtension.contDiff_coefficient I b c hζ hζs i j
  have hA : ∀ i j, ContDiff ℝ ∞ (A i j) :=
    VariableEllipticCutoffSource.coefficient_contDiff a hψ ha
  obtain ⟨κ, C, B, δ₁, hκ, hC, hB, hδ₁, hb⟩ :=
    RiemannianPairFluxBounds.on_ball (I := I) b c x r hr houter
  let δ := min δ₀ δ₁
  refine ⟨κ, C, B, δ, hκ, hC, hB, lt_min hδ₀ hδ₁, ?_⟩
  intro q h hh
  have hh₀ : ‖h • w q‖ < δ₀ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₁ : ‖h • L (b q)‖ < δ₁ := by
    simpa only [BasisPairJacobian.toPair_basis] using
      (lt_of_lt_of_le hh (min_le_right _ _))
  have hraw := hb q h hh₁
  have hcontShift (i j : Fin 2) :
      ContinuousOn (fun y ↦ A i j (y + h • w q)) K :=
    ((hA i j).continuous.comp (continuous_id.add continuous_const)).continuousOn
  have hcontQuot (i j : Fin 2) :
      ContinuousOn (quotient (A i j) (w q) h) K :=
    ((((hA i j).continuous.comp (continuous_id.add continuous_const)).sub
      (hA i j).continuous).div_const h).continuousOn
  refine ⟨hcontShift, hcontQuot, ?_, ?_, ?_⟩
  · intro y hy ξ
    have hy3 := hshift y hy (w q) h hh₀
    have hy4 : y ∈ L '' Metric.closedBall x (4*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy
    have hys4 : y + h • w q ∈ L '' Metric.closedBall x (4*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy3
    have he := (hraw.2.2 y hy).1 ξ
    simpa only [A, a, VariableEllipticCutoffSource.coefficient,
      RiemannianPairSmoothFluxExtension.coefficient,
      RiemannianPairFluxBounds.coeff, hψone _ hy3, hζone _ hys4, one_mul,
      BasisPairJacobian.toPair_basis] using he
  · intro y hy
    have hy3 := hshift y hy (w q) h hh₀
    have hys4 : y + h • w q ∈ L '' Metric.closedBall x (4*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy3
    have he := (hraw.2.2 y hy).2.1
    simpa only [A, a, VariableEllipticCutoffSource.coefficient,
      RiemannianPairSmoothFluxExtension.coefficient,
      RiemannianPairFluxBounds.coeff, hψone _ hy3, hζone _ hys4, one_mul,
      BasisPairJacobian.toPair_basis] using he
  · intro y hy
    have hy3 := hshift y hy (w q) h hh₀
    have hy3base : y ∈ L '' Metric.closedBall x (3*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy
    have hy4 : y ∈ L '' Metric.closedBall x (4*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy
    have hys4 : y + h • w q ∈ L '' Metric.closedBall x (4*r) :=
      image_mono (Metric.closedBall_subset_closedBall (by linarith)) hy3
    have he := (hraw.2.2 y hy).2.2
    simpa only [quotient, A, a, VariableEllipticCutoffSource.coefficient,
      RiemannianPairSmoothFluxExtension.coefficient,
      RiemannianPairFluxBounds.coeff, hψone _ hy3base,
      hψone _ hy3, hζone _ hy4, hζone _ hys4, one_mul,
      BasisPairJacobian.toPair_basis] using he

end SteklovLean.RiemannianPairLocalizedFluxBounds

/-- info: 'SteklovLean.RiemannianPairLocalizedFluxBounds.on_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalizedFluxBounds.on_ball
