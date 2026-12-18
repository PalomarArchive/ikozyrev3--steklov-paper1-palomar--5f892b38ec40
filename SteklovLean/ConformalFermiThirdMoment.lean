module

public import SteklovLean.ConformalFermiSecondChain

@[expose] public section

/-!
# Cubic reflection moment for the full third planar differential

The third Fréchet differential is trilinear in the three plane directions.
The reflected normal coordinate gives a polynomial of degree at most three
in the reflection node, so Lagrange moments through order three recover all
eight normal/tangential slots.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SteklovLean.ConformalFermiThirdMoment

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ProductHalfPlaneC1Splice

theorem reflected_full_third_moment (n : ℕ) (hn : 3 ≤ n)
    (C : Plane →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (u v w : Plane) :
    (∑ i : Fin (n + 1), weight n i *
      C (sampleMap n i u) (sampleMap n i v) (sampleMap n i w)) =
      C u v w := by
  let un : Plane := (u.1, 0)
  let ut : Plane := (0, u.2)
  let vn : Plane := (v.1, 0)
  let vt : Plane := (0, v.2)
  let wn : Plane := (w.1, 0)
  let wt : Plane := (0, w.2)
  have hs (i : Fin (n + 1)) (p : Plane) :
      sampleMap n i p = node n i • (p.1, 0) + (0, p.2) := by
    ext <;> simp [sampleMap_apply, smul_eq_mul]
  have hC (i : Fin (n + 1)) :
      C (sampleMap n i u) (sampleMap n i v) (sampleMap n i w) =
        (node n i)^3 * C un vn wn +
        (node n i)^2 *
          (C un vn wt + C un vt wn + C ut vn wn) +
        node n i *
          (C un vt wt + C ut vn wt + C ut vt wn) +
        C ut vt wt := by
    rw [show sampleMap n i u = node n i • un + ut by simpa [un, ut] using hs i u,
      show sampleMap n i v = node n i • vn + vt by simpa [vn, vt] using hs i v,
      show sampleMap n i w = node n i • wn + wt by simpa [wn, wt] using hs i w]
    simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
    ring
  calc
    (∑ i : Fin (n + 1), weight n i *
        C (sampleMap n i u) (sampleMap n i v) (sampleMap n i w)) =
      (∑ i : Fin (n + 1), weight n i * (node n i)^3) * C un vn wn +
      (∑ i : Fin (n + 1), weight n i * (node n i)^2) *
        (C un vn wt + C un vt wn + C ut vn wn) +
      (∑ i : Fin (n + 1), weight n i * node n i) *
        (C un vt wt + C ut vn wt + C ut vt wn) +
      (∑ i : Fin (n + 1), weight n i) * C ut vt wt := by
          simp_rw [hC]
          simp_rw [mul_add]
          simp only [Finset.sum_add_distrib]
          simp_rw [← mul_assoc]
          simp_rw [← Finset.sum_mul]
    _ = C u v w := by
      rw [show (∑ i : Fin (n + 1), weight n i * (node n i)^3) = 1 by
        simpa using moment n 3 hn,
        show (∑ i : Fin (n + 1), weight n i * (node n i)^2) = 1 by
          simpa using moment n 2 (by omega : 2 ≤ n),
        show (∑ i : Fin (n + 1), weight n i * node n i) = 1 by
          simpa using moment n 1 (by omega : 1 ≤ n), sum_weight]
      simp only [one_mul]
      have hu' : u = un + ut := by ext <;> simp [un, ut]
      have hv' : v = vn + vt := by ext <;> simp [vn, vt]
      have hw' : w = wn + wt := by ext <;> simp [wn, wt]
      rw [hu', hv', hw', map_add, map_add]
      simp only [add_apply, map_add]
      ring

end SteklovLean.ConformalFermiThirdMoment

/-- info: 'SteklovLean.ConformalFermiThirdMoment.reflected_full_third_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiThirdMoment.reflected_full_third_moment
