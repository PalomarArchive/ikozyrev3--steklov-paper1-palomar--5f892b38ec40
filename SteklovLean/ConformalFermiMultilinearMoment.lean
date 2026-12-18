module

public import SteklovLean.ConformalFermiPolynomialMoments
public import SteklovLean.ConformalFermiArbitraryJointC1

@[expose] public section

/-!
# Reflection moments for arbitrary full multilinear plane differentials

Each direction splits into normal and tangential parts. Multilinearity
expands the reflected tuple over all subsets of normal slots, with one
normal-node power per chosen slot. The original Lagrange moments recover
every term for any finite derivative order no greater than the reflection
order.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped BigOperators

namespace SteklovLean.ConformalFermiMultilinearMoment

open SmoothHalfLineReflectionMoments
open ConformalFermiArbitraryJointC1
open ProductHalfPlaneC1Splice

variable {k : ℕ}

/-- Each negative normal sampling map identifies the old closed side with
the preimage of the new closed side. -/
theorem sampleMap_preimage_left (n : ℕ) (i : Fin (n + 1)) :
    sampleMap n i ⁻¹' left = right := by
  ext p
  simp only [Set.mem_preimage, left, right, Set.mem_prod, Set.mem_Iic,
    Set.mem_Ici, Set.mem_univ, and_true, sampleMap_apply]
  constructor
  · intro h
    by_contra hp
    have hpneg : p.1 < 0 := lt_of_not_ge hp
    exact (not_le_of_gt (mul_pos_of_neg_of_neg (node_neg n i) hpneg)) h
  · intro hp
    exact mul_nonpos_of_nonpos_of_nonneg (node_neg n i).le hp

/-- One theorem for all mixed normal/tangential slots of a full multilinear
Fréchet differential at any finite order. -/
theorem reflected_full_multilinear_moment (n k : ℕ) (hk : k ≤ n)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ)
    (v : Fin k → Plane) :
    (∑ i : Fin (n + 1), weight n i *
      C (fun j => sampleMap n i (v j))) = C v := by
  let vn : Fin k → Plane := fun j => ((v j).1, 0)
  let vt : Fin k → Plane := fun j => (0, (v j).2)
  have hv : v = vn + vt := by
    funext j
    ext <;> simp [vn, vt, Pi.add_apply]
  have hsamp (i : Fin (n + 1)) :
      (fun j => sampleMap n i (v j)) =
        (fun j => node n i • vn j) + vt := by
    funext j
    ext <;> simp [vn, vt, sampleMap_apply, Pi.add_apply, smul_eq_mul]
  have hpiece (i : Fin (n + 1)) (s : Finset (Fin k)) :
      C (s.piecewise (fun j => node n i • vn j) vt) =
        (node n i) ^ s.card * C (s.piecewise vn vt) := by
    have h := C.map_piecewise_smul
      (fun _ : Fin k => node n i) (s.piecewise vn vt) s
    have heq : s.piecewise
        (fun j => node n i • (s.piecewise vn vt j))
        (s.piecewise vn vt) =
        s.piecewise (fun j => node n i • vn j) vt := by
      funext j
      by_cases hj : j ∈ s <;> simp [hj]
    rw [heq] at h
    simpa [Finset.prod_const, smul_eq_mul] using h
  have hexpand (i : Fin (n + 1)) :
      C (fun j => sampleMap n i (v j)) =
        ∑ s : Finset (Fin k), (node n i) ^ s.card *
          C (s.piecewise vn vt) := by
    rw [hsamp i, C.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact hpiece i s
  calc
    (∑ i : Fin (n + 1), weight n i *
        C (fun j => sampleMap n i (v j))) =
      ∑ i : Fin (n + 1), weight n i *
        (∑ s : Finset (Fin k), (node n i) ^ s.card *
          C (s.piecewise vn vt)) := by
            simp_rw [hexpand]
    _ = ∑ s : Finset (Fin k),
        (∑ i : Fin (n + 1), weight n i * (node n i) ^ s.card) *
          C (s.piecewise vn vt) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s _
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul]
    _ = C v := by
      have hmom (s : Finset (Fin k)) :
          ∑ i : Fin (n + 1), weight n i * (node n i) ^ s.card = 1 :=
        moment n s.card ((Finset.card_le_card (Finset.subset_univ s)).trans (by
          simpa using hk))
      simp_rw [hmom]
      simp only [one_mul]
      rw [hv, C.map_add_univ]

/-- The same arbitrary-order moment as an equality in the normed space of
full continuous multilinear differentials. -/
theorem reflected_full_multilinear_moment_map (n k : ℕ) (hk : k ≤ n)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ) :
    (∑ i : Fin (n + 1), (weight n i) •
      C.compContinuousLinearMap (fun _ => sampleMap n i)) = C := by
  ext v
  simpa [_root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    reflected_full_multilinear_moment n k hk C v

end SteklovLean.ConformalFermiMultilinearMoment

/-- info: 'SteklovLean.ConformalFermiMultilinearMoment.reflected_full_multilinear_moment_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMultilinearMoment.reflected_full_multilinear_moment_map
