module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.ChartConformalLaplacian
public import SteklovLean.RegularEndPoleNormalForm

@[expose] public section

/-! # Arbitrary-function harmonicity for the original induced Levi--Civita connection

The frame metric of an original end is extended to every tangent vector using its actual
tangent equivalence. The general chart theorem then uses the original induced connection
and metric, and applies to every C² scalar function on the chart source.
-/

noncomputable section
open Set Manifold Bundle InnerProductSpace
open scoped ContDiff Manifold Laplacian

namespace SteklovLean.RegularEndPhysicalLaplacian
open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open RegularEndCompactCore RegularEndSmoothParametrization RegularEndTangentFrame
open RegularEndClosedTail

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

theorem scaled_laplacian_of_frame_metric (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (p : OpenPartialHomeomorph M ℂ)
    (hs : p.source = D.endSet ∩ (frameBase D) ⁻¹' e.source)
    (hp : ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target)
    (a : WithLp 2 (ℝ × ℝ) → ℝ)
    (hm :
      let g := pullbackContMDiffRiemannianMetric F
      let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
        0 < a x.1 ∧ ∀ v w : WithLp 2 (ℝ × ℝ),
        inner ℝ (mvfderiv I p (D.chart x : M) (tangentFrame D x v))
          (mvfderiv I p (D.chart x : M) (tangentFrame D x w)) =
        a x.1 * inner ℝ (tangentFrame D x v) (tangentFrame D x w)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    ∀ (f : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) 2 f p.source → ∀ q ∈ p.source,
      (a (frameBase D q))⁻¹ * CovariantHessian.laplacian I (inducedLeviConnection F) f q =
        (Δ (f ∘ p.symm)) (p q) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 (WithLp 2 (ℝ × ℝ)) (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at hm ⊢
  have hall (q : M) (hq : q ∈ p.source) :
      0 < a (frameBase D q) ∧ ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I p q v) (mvfderiv I p q w) = a (frameBase D q) * inner ℝ v w := by
    have hq' : q ∈ D.endSet ∧ frameBase D q ∈ e.source := by rwa [hs] at hq
    let x := D.chart.symm ⟨q, hq'.1⟩
    have hx : (D.chart x : M) = q := by simp [x]
    have hbase : frameBase D q = x.1 := by rw [← hx, frameBase_chart]
    have hxm := hm x (hbase ▸ hq'.2)
    rw [← hx, frameBase_chart]
    refine ⟨hxm.1, ?_⟩
    intro v w
    obtain ⟨v', rfl⟩ := (tangentFrame D x).surjective v
    obtain ⟨w', rfl⟩ := (tangentFrame D x).surjective w
    exact hxm.2 v' w'
  intro f hf q hq
  exact ChartConformalLaplacian.scaled_laplacian I (inducedLeviConnection F)
    (inducedLeviConnection_metric F) (inducedLeviConnection_torsion_eq_zero F)
    p hp hi (a ∘ frameBase D) (fun q hq ↦ ne_of_gt (hall q hq).1)
    (fun q hq ↦ (hall q hq).2) Complex.orthonormalBasisOneI f hf hq

end SteklovLean.RegularEndPhysicalLaplacian

/-- info: 'SteklovLean.RegularEndPhysicalLaplacian.scaled_laplacian_of_frame_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalLaplacian.scaled_laplacian_of_frame_metric
