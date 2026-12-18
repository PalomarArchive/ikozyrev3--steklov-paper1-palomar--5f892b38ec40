module

public import SteklovLean.RiemannianChartConormal

@[expose] public section

/-!
# Uniqueness of the outward unit metric conormal

In a genuine two-dimensional chart, metric orthogonality to the tangent
axis and a negative normal coordinate select one of the two unit normals.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianChartConormalUnique

open ImmersionChartConormal (axis)
open RiemannianChartConormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c p : M)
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
    (hv : inner ℝ v (axis b c 1 p) = 0)
    (hn : b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 0 = 0) :
    v = 0 := by
  have he := expansion b c p hp v
  rw [hn, zero_smul, zero_add] at he
  rw [he] at hv
  simp only [real_inner_smul_left] at hv
  have hcoeff := (mul_eq_zero.mp hv).resolve_right (by
    have hpos := gram_diag_pos I b c p hp 1
    rw [gram_inner I b c p hp 1 1] at hpos
    exact hpos.ne')
  rw [he, hcoeff, zero_smul]

/-- Unit length, tangential orthogonality and outward sign uniquely
determine the actual metric conormal for an arbitrary Riemannian metric. -/
theorem eq_conormal_of_unit_orthogonal_outward (v : TangentSpace I p)
    (hunit : inner ℝ v v = 1)
    (hortho : inner ℝ v (axis b c 1 p) = 0)
    (hout : b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p v) 0 < 0) :
    v = conormal I b c p := by
  let nc : TangentSpace I p →ₗ[ℝ] ℝ :=
    (b.coord 0).comp ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p).toLinearMap
  have hvn : nc v < 0 := hout
  have hνn : nc (conormal I b c p) < 0 := conormal_outward I b c p hp
  let a : ℝ := nc v / nc (conormal I b c p)
  have ha : 0 < a := div_pos_of_neg_of_neg hvn hνn
  have hz : v - a • conormal I b c p = 0 := by
    apply zero_of_orthogonal_of_normal_zero b c p hp
    · simp only [inner_sub_left,
        real_inner_smul_left]
      change inner ℝ v (axis b c 1 p) -
        a * inner ℝ (conormal I b c p) (axis b c 1 p) = 0
      rw [hortho, conormal_orthogonal I b c p hp, mul_zero, sub_self]
    · change nc (v - a • conormal I b c p) = 0
      rw [map_sub, map_smul]
      change nc v - a * nc (conormal I b c p) = 0
      simp [a, ne_of_lt hνn]
  have he : v = a • conormal I b c p := sub_eq_zero.mp hz
  rw [he] at hunit
  simp only [real_inner_smul_left,
    real_inner_smul_right] at hunit
  change a * (a * inner ℝ (conormal I b c p) (conormal I b c p)) = 1 at hunit
  rw [conormal_unit I b c p hp, mul_one] at hunit
  have ha1 : a = 1 := by nlinarith
  simpa only [ha1, one_smul] using he

end SteklovLean.RiemannianChartConormalUnique

section AxiomCheck

/-- info: 'SteklovLean.RiemannianChartConormalUnique.eq_conormal_of_unit_orthogonal_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianChartConormalUnique.eq_conormal_of_unit_orthogonal_outward

end AxiomCheck
