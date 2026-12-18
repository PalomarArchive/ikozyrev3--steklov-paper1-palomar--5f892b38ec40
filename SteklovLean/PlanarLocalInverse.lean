module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # A C2 local inverse from the actual two-dimensional Jacobian

The forward map retains two given scalar functions. A positive determinant at
the point selects a smaller open source where the determinant stays positive;
both the forward map and its constructed inverse are C2 on their full domains.
-/

noncomputable section
open Set Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.PlanarLocalInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)

omit [FiniteDimensional ℝ E] in
private theorem pair_injective (l m : E →L[ℝ] ℝ)
    (hd : l (b 0) * m (b 1) - l (b 1) * m (b 0) ≠ 0) :
    Function.Injective (l.prod m) := by
  intro x y hxy
  have ex (L : E →L[ℝ] ℝ) (w : E) :
      L w = b.repr w 0 * L (b 0) + b.repr w 1 * L (b 1) := by
    calc
      _ = L (∑ i, b.repr w i • b i) := congrArg L (b.sum_repr w).symm
      _ = _ := by rw [map_sum]; simp only [map_smul, smul_eq_mul, Fin.sum_univ_two]
  have hl := congrArg Prod.fst hxy
  have hm := congrArg Prod.snd hxy
  change l x = l y at hl
  change m x = m y at hm
  rw [ex l x, ex l y] at hl
  rw [ex m x, ex m y] at hm
  have h0 : (l (b 0) * m (b 1) - l (b 1) * m (b 0)) *
      (b.repr x 0 - b.repr y 0) = 0 := by
    linear_combination m (b 1) * hl - l (b 1) * hm
  have h1 : (l (b 0) * m (b 1) - l (b 1) * m (b 0)) *
      (b.repr x 1 - b.repr y 1) = 0 := by
    linear_combination l (b 0) * hm - m (b 0) * hl
  apply b.repr.injective
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd)

/-- The actual pair of covectors is a continuous linear equivalence when its
determinant in the original basis is nonzero. -/
def pairEquiv (l m : E →L[ℝ] ℝ)
    (hd : l (b 0) * m (b 1) - l (b 1) * m (b 0) ≠ 0) : E ≃L[ℝ] ℝ × ℝ :=
  ((l.prod m).toLinearMap.linearEquivOfInjective (by exact pair_injective b l m hd) (by
    rw [Module.finrank_eq_card_basis b, Module.finrank_prod]
    simp)).toContinuousLinearEquiv

/-- The constructed equivalence has precisely the two supplied covectors. -/
theorem pairEquiv_apply (l m : E →L[ℝ] ℝ)
    (hd : l (b 0) * m (b 1) - l (b 1) * m (b 0) ≠ 0) (x : E) :
    pairEquiv b l m hd x = (l x, m x) := rfl

/-- The signed determinant of the ordinary derivative pair. -/
def jacobian (u v : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ u z (b 0) * fderiv ℝ v z (b 1) -
    fderiv ℝ u z (b 1) * fderiv ℝ v z (b 0)

omit [FiniteDimensional ℝ E] in
/-- C2 scalars give a C1 determinant on their common open domain. -/
theorem contDiffOn_jacobian {u v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (jacobian b u v) U := by
  have hdu := hu.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hdv := hv.fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact ((hdu.clm_apply contDiffOn_const).mul (hdv.clm_apply contDiffOn_const)).sub
    ((hdu.clm_apply contDiffOn_const).mul (hdv.clm_apply contDiffOn_const))

/-- A positive actual Jacobian constructs a local C2 inverse. The original
forward pair is unchanged and the chosen source remains inside its given domain. -/
theorem exists_local_inverse {u v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {z : E} (hz : z ∈ U) (hj : 0 < jacobian b u v z) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = (u x, v x)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ∀ x ∈ e.source, 0 < jacobian b u v x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let W := U ∩ (jacobian b u v) ⁻¹' Ioi 0
  have hW : IsOpen W := (contDiffOn_jacobian b hU hu hv).continuousOn.isOpen_inter_preimage
    hU isOpen_Ioi
  have hzW : z ∈ W := ⟨hz, hj⟩
  have hp (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 (fun t ↦ (u t, v t)) x :=
    (hu.contDiffAt (hU.mem_nhds hx)).prodMk (hv.contDiffAt (hU.mem_nhds hx))
  have hd (x : E) (hx : x ∈ W) : HasFDerivAt (fun t ↦ (u t, v t))
      (pairEquiv b (fderiv ℝ u x) (fderiv ℝ v x) (ne_of_gt hx.2) : E →L[ℝ] ℝ × ℝ) x := by
    exact ((hu.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by norm_num)).hasFDerivAt.prodMk
      ((hv.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by norm_num)).hasFDerivAt
  let e0 := (hp z hz).toOpenPartialHomeomorph (fun t ↦ (u t, v t)) (hd z hzW) (by norm_num)
  let e := e0.restrOpen W hW
  have he : (e : E → ℝ × ℝ) = fun t ↦ (u t, v t) := rfl
  refine ⟨e, ?_, ?_, fun x ↦ congrFun he x, ?_, ?_, ?_⟩
  · exact ⟨(hp z hz).mem_toOpenPartialHomeomorph_source (hd z hzW) (by norm_num), hzW⟩
  · exact fun x hx ↦ hx.2.1
  · rw [he]
    exact (hu.prodMk hv).mono (fun x hx ↦ hx.2.1)
  · intro y hy
    have hx := e.map_target hy
    have hder := hd _ hx.2
    have hsm := hp _ hx.2.1
    rw [← he] at hder hsm
    exact (e.contDiffAt_symm hy hder hsm).contDiffWithinAt
  · exact fun x hx ↦ hx.2.2

end SteklovLean.PlanarLocalInverse

/-- info: 'SteklovLean.PlanarLocalInverse.pairEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLocalInverse.pairEquiv

/-- info: 'SteklovLean.PlanarLocalInverse.pairEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLocalInverse.pairEquiv_apply

/-- info: 'SteklovLean.PlanarLocalInverse.jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLocalInverse.jacobian

/-- info: 'SteklovLean.PlanarLocalInverse.contDiffOn_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLocalInverse.contDiffOn_jacobian

/-- info: 'SteklovLean.PlanarLocalInverse.exists_local_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLocalInverse.exists_local_inverse
