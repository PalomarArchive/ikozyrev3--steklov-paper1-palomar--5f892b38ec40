module

public import SteklovLean.ConformalFermiArbitraryJointC1

@[expose] public section

/-!
# Quadratic normal moment for the full planar second differential

A full second Fréchet differential is bilinear in two plane directions.
Reflecting the normal component in both directions produces a polynomial
of degree two in the reflection node. The Lagrange moments through order
two therefore recover all normal, mixed and tangential second slots.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SteklovLean.ConformalFermiSecondMoment

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ProductHalfPlaneC1Splice

theorem reflected_full_second_moment (n : ℕ) (hn : 2 ≤ n)
    (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) (v w : Plane) :
    (∑ i : Fin (n + 1), weight n i *
      B (sampleMap n i v) (sampleMap n i w)) = B v w := by
  let vn : Plane := (v.1, 0)
  let vt : Plane := (0, v.2)
  let wn : Plane := (w.1, 0)
  let wt : Plane := (0, w.2)
  have hv (i : Fin (n + 1)) :
      sampleMap n i v = node n i • vn + vt := by
    ext <;> simp [vn, vt, sampleMap_apply, smul_eq_mul]
  have hw (i : Fin (n + 1)) :
      sampleMap n i w = node n i • wn + wt := by
    ext <;> simp [wn, wt, sampleMap_apply, smul_eq_mul]
  have hB (i : Fin (n + 1)) :
      B (sampleMap n i v) (sampleMap n i w) =
        (node n i)^2 * B vn wn +
        node n i * (B vn wt + B vt wn) + B vt wt := by
    rw [hv i, hw i]
    simp only [map_add, map_smul, smul_eq_mul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  calc
    (∑ i : Fin (n + 1), weight n i *
        B (sampleMap n i v) (sampleMap n i w)) =
      (∑ i : Fin (n + 1), weight n i * (node n i)^2) * B vn wn +
      (∑ i : Fin (n + 1), weight n i * node n i) *
        (B vn wt + B vt wn) +
      (∑ i : Fin (n + 1), weight n i) * B vt wt := by
          simp_rw [hB]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul]
    _ = B v w := by
      rw [show (∑ i : Fin (n + 1), weight n i * (node n i)^2) = 1 by
        simpa using moment n 2 hn,
        show (∑ i : Fin (n + 1), weight n i * node n i) = 1 by
          simpa using moment n 1 (by omega : 1 ≤ n), sum_weight]
      simp only [one_mul]
      have hv' : v = vn + vt := by ext <;> simp [vn, vt]
      have hw' : w = wn + wt := by ext <;> simp [wn, wt]
      rw [hv', hw', map_add, map_add]
      simp only [add_apply]
      ring

end SteklovLean.ConformalFermiSecondMoment

/-- info: 'SteklovLean.ConformalFermiSecondMoment.reflected_full_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiSecondMoment.reflected_full_second_moment
