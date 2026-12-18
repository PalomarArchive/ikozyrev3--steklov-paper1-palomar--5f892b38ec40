module

public import SteklovLean.InteriorPairScalarReading
public import SteklovLean.LocalRectangleOverlapPoincare

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorChartOverlapPoincare
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The translated overlap estimate is supplied by the original C1 scalar
on a genuine interior chart; no regularity of its reading or energy estimate
is assumed separately. Both derivatives are the original manifold differential. -/
theorem mass_le (k : M) (p : ℝ × ℝ) (R S a b c d : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ S)
    (hK : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ interior (extChartAt I k).target)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
    let D := fun z i ↦ mvfderiv I f (q z)
      (ImmersionChartConormal.axis (halfSpaceBasis e) k i (q z))
    (∫ t in 0..S, ∫ x in 0..R, (f (q (x,t)))^2) ≤
      8*R^2 * (∫ t in 0..S, ∫ x in 0..R, (D (x,t) 0)^2) +
      (2*R/(b-a)) *
        (8*S^2 * (∫ x in a..b, ∫ t in 0..S, (D (x,t) 1)^2) +
          (2*S/(d-c)) * ∫ x in a..b, ∫ t in c..d, (f (q (x,t)))^2) := by
  intro q D
  let u := fun z : ℝ × ℝ ↦ f ((extChartAt I k).symm (fromPair e z))
  have hR : 0 ≤ R := le_trans ha (le_trans hab.le hb)
  have hS : 0 ≤ S := le_trans hc (le_trans hcd.le hd)
  have H := LocalRectangleOverlapPoincare.translated_mass_le p R S a b c d ha hab hb hc hcd hd
    (isOpen_interior.preimage (fromPair e).continuous) hK u
    (InteriorPairScalarReading.contDiffOn_reading e k hf)
  have h0 : (∫ t in 0..S, ∫ x in 0..R, (fderiv ℝ u (p+(x,t)) (1,0))^2) =
      ∫ t in 0..S, ∫ x in 0..R, (D (x,t) 0)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hS] at ht
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    have h := InteriorPairScalarReading.derivative_axis e k hf (hK (x,t) ⟨hx,ht⟩) 0
    simpa only [Basis.finTwoProd_zero] using congrArg (fun z : ℝ ↦ z^2) h
  have h1 : (∫ x in a..b, ∫ t in 0..S, (fderiv ℝ u (p+(x,t)) (0,1))^2) =
      ∫ x in a..b, ∫ t in 0..S, (D (x,t) 1)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hS] at ht
    have h := InteriorPairScalarReading.derivative_axis e k hf
      (hK (x,t) ⟨⟨le_trans ha hx.1, le_trans hx.2 hb⟩,ht⟩) 1
    simpa only [Basis.finTwoProd_one] using congrArg (fun z : ℝ ↦ z^2) h
  rw [h0, h1] at H
  exact H

end SteklovLean.InteriorChartOverlapPoincare

/-- info: 'SteklovLean.InteriorChartOverlapPoincare.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartOverlapPoincare.mass_le
