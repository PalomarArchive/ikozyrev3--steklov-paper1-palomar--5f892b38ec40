module

public import SteklovLean.ImmersionChartConormal

@[expose] public section

/-!
# Uniqueness of the outward unit metric conormal

In a genuine two-dimensional chart, metric orthogonality to the tangent
axis and a negative normal coordinate select one of the two unit normals.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.ImmersionChartConormalUnique

open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c p : M)
  (hp : p ∈ (chartAt H c).source)

include hp

private theorem expansion (v : TangentSpace I p) :
    v = b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 0 •
        axis b c 0 p +
      b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 1 •
        axis b c 1 p := by
  have h := congrArg ((trivializationAt E (TangentSpace I) c).symmL ℝ p)
    (b.sum_repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v))
  simpa only [Fin.sum_univ_two, map_add, map_smul, axis,
    (trivializationAt E (TangentSpace I) c).symmL_continuousLinearMapAt (R := ℝ) hp] using h.symm

private theorem zero_of_orthogonal_of_normal_zero (v : TangentSpace I p)
    (hv : firstFundamentalForm F p v (axis b c 1 p) = 0)
    (hn : b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 0 = 0) :
    v = 0 := by
  have he := expansion b c p hp v
  rw [hn, zero_smul, zero_add] at he
  rw [he] at hv
  simp only [firstFundamentalForm, map_smul, real_inner_smul_left] at hv
  have hcoeff := (mul_eq_zero.mp hv).resolve_right (metricCoeff_diag_pos F b c p hp 1).ne'
  rw [he, hcoeff, zero_smul]

/-- Unit length, tangential orthogonality and outward sign uniquely
determine the actual metric conormal of the original immersion. -/
theorem eq_conormal_of_unit_orthogonal_outward (v : TangentSpace I p)
    (hunit : firstFundamentalForm F p v v = 1)
    (hortho : firstFundamentalForm F p v (axis b c 1 p) = 0)
    (hout : b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 0 < 0) :
    v = conormal F b c p := by
  let nc : TangentSpace I p →ₗ[ℝ] ℝ :=
    (b.coord 0).comp ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p).toLinearMap
  have hvn : nc v < 0 := hout
  have hνn : nc (conormal F b c p) < 0 := conormal_outward F b c p hp
  let a : ℝ := nc v / nc (conormal F b c p)
  have ha : 0 < a := div_pos_of_neg_of_neg hvn hνn
  have hz : v - a • conormal F b c p = 0 := by
    apply zero_of_orthogonal_of_normal_zero F b c p hp
    · simp only [firstFundamentalForm, map_sub, map_smul, inner_sub_left,
        real_inner_smul_left]
      change firstFundamentalForm F p v (axis b c 1 p) -
        a * firstFundamentalForm F p (conormal F b c p) (axis b c 1 p) = 0
      rw [hortho, conormal_orthogonal F b c p hp, mul_zero, sub_self]
    · change nc (v - a • conormal F b c p) = 0
      rw [map_sub, map_smul]
      change nc v - a * nc (conormal F b c p) = 0
      simp [a, ne_of_lt hνn]
  have he : v = a • conormal F b c p := sub_eq_zero.mp hz
  rw [he] at hunit
  simp only [firstFundamentalForm, map_smul, real_inner_smul_left,
    real_inner_smul_right] at hunit
  change a * (a * firstFundamentalForm F p (conormal F b c p) (conormal F b c p)) = 1 at hunit
  rw [conormal_unit F b c p hp, mul_one] at hunit
  have ha1 : a = 1 := by nlinarith
  simpa only [ha1, one_smul] using he

end SteklovLean.ImmersionChartConormalUnique

section AxiomCheck

/-- info: 'SteklovLean.ImmersionChartConormalUnique.eq_conormal_of_unit_orthogonal_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionChartConormalUnique.eq_conormal_of_unit_orthogonal_outward

end AxiomCheck
