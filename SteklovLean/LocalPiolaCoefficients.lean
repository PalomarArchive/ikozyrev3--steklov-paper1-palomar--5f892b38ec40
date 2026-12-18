module

public import SteklovLean.PiolaIdentity
public import SteklovLean.LocalHaarJacobian

@[expose] public section

/-! # Actual Piola coefficients for the local map between different spaces

The signed cofactors of the comparison derivative are explicit C1 coefficients.
Their divergence vanishes by symmetry of the true second derivative. They are
identified with the actual inverse derivative, rather than a supplied inverse.
-/

noncomputable section
open Set Function Filter Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.LocalPiolaCoefficients
open PiolaIdentity LocalHaarJacobian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (b : Basis (Fin 2) ℝ E) (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

/-- The two cofactor coordinates are computed from the actual comparison map. -/
def coeff (w : F) (i : Fin 2) : E → ℝ :=
  if i = 0 then signedCofactorComponentZero b (L.symm ∘ e) (L.symm w)
  else signedCofactorComponentOne b (L.symm ∘ e) (L.symm w)

omit [FiniteDimensional ℝ E] in
private theorem comparison_fderiv (he : DifferentiableOn ℝ e e.source)
    {x : E} (hx : x ∈ e.source) :
    fderiv ℝ (L.symm ∘ e) x = (L.symm : F →L[ℝ] E).comp (fderiv ℝ e x) :=
  (L.symm.hasFDerivAt.comp x
    ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt).fderiv

/-- C2 of the actual local map supplies C1 of every cofactor coefficient. -/
theorem contDiffOn_coeff (he : ContDiffOn ℝ 2 e e.source) (w : F) (i : Fin 2) :
    ContDiffOn ℝ 1 (coeff b L e w i) e.source := by
  have hG : ContDiffOn ℝ 2 (L.symm ∘ e) e.source := L.symm.contDiff.comp_contDiffOn he
  have hd := hG.fderiv_of_isOpen e.open_source (m := 1) (by norm_num)
  have hentry (i j : Fin 2) : ContDiffOn ℝ 1 (jacEntry b (L.symm ∘ e) i j) e.source :=
    (b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn (hd.clm_apply contDiffOn_const)
  fin_cases i
  · change ContDiffOn ℝ 1 (fun x ↦ jacEntry b (L.symm ∘ e) 1 1 x * b.coord 0 (L.symm w) -
      jacEntry b (L.symm ∘ e) 0 1 x * b.coord 1 (L.symm w)) e.source
    exact ((hentry 1 1).mul contDiffOn_const).sub ((hentry 0 1).mul contDiffOn_const)
  · change ContDiffOn ℝ 1 (fun x ↦ -jacEntry b (L.symm ∘ e) 1 0 x * b.coord 0 (L.symm w) +
      jacEntry b (L.symm ∘ e) 0 0 x * b.coord 1 (L.symm w)) e.source
    exact ((hentry 1 0).neg.mul contDiffOn_const).add ((hentry 0 0).mul contDiffOn_const)

/-- The actual cofactor field has zero divergence on the source. -/
theorem sum_fderiv_coeff (he : ContDiffOn ℝ 2 e e.source) (w : F)
    {x : E} (hx : x ∈ e.source) :
    (∑ i, fderiv ℝ (coeff b L e w i) x (b i)) = 0 := by
  have hG : ContDiffAt ℝ 2 (L.symm ∘ e) x :=
    L.symm.contDiff.contDiffAt.comp x (he.contDiffAt (e.open_source.mem_nhds hx))
  simpa [Fin.sum_univ_two, coeff] using
    signedCofactor_divergence_eq_zero hG b (L.symm w)

/-- Applying the true derivative to the cofactor vector gives exactly the
comparison determinant times the chosen target direction. -/
theorem fderiv_vector (he : DifferentiableOn ℝ e e.source) (w : F)
    {x : E} (hx : x ∈ e.source) :
    fderiv ℝ e x (∑ i, coeff b L e w i x • b i) = jacobian L e x • w := by
  have hD := comparison_fderiv L e he hx
  apply L.symm.injective
  change ((L.symm : F →L[ℝ] E).comp (fderiv ℝ e x)) _ = _
  rw [← hD]
  have hj : jacobian L e x = (fderiv ℝ (L.symm ∘ e) x).det := by
    rw [hD]
    rfl
  rw [hj, map_smul]
  apply b.repr.injective
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_two, coeff, signedCofactorComponentZero,
      signedCofactorComponentOne, jacEntry, det_eq_fin_two b, Basis.coord_apply] <;> ring

/-- Each cofactor coordinate equals the Jacobian times the corresponding
coordinate of the actual inverse derivative on the original basis. -/
theorem coeff_eq_inverse_derivative (he : DifferentiableOn ℝ e e.source)
    (hi : DifferentiableOn ℝ e.symm e.target) (w : F) (i : Fin 2)
    {x : E} (hx : x ∈ e.source) :
    coeff b L e w i x = jacobian L e x * b.coord i (fderiv ℝ e.symm (e x) w) := by
  have hcomp := ((hi (e x) (e.map_source hx)).differentiableAt
    (e.open_target.mem_nhds (e.map_source hx))).hasFDerivAt.comp x
      ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  have hloc : (id : E → E) =ᶠ[𝓝 x] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  have hleft := (hcomp.congr_of_eventuallyEq hloc).fderiv
  rw [fderiv_id] at hleft
  have h := congrArg (fun q ↦ fderiv ℝ e.symm (e x) q) (fderiv_vector b L e he w hx)
  have hfun : ∀ q : E, fderiv ℝ e.symm (e x) (fderiv ℝ e x q) = q := by
    intro q
    exact (congrArg (fun A : E →L[ℝ] E ↦ A q) hleft).symm
  rw [hfun, map_smul] at h
  have hc := congrArg (b.coord i) h
  simpa only [map_sum, map_smul, Basis.coord_apply,
    smul_eq_mul, Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hc

end SteklovLean.LocalPiolaCoefficients

/-- info: 'SteklovLean.LocalPiolaCoefficients.coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPiolaCoefficients.coeff

/-- info: 'SteklovLean.LocalPiolaCoefficients.contDiffOn_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPiolaCoefficients.contDiffOn_coeff

/-- info: 'SteklovLean.LocalPiolaCoefficients.sum_fderiv_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPiolaCoefficients.sum_fderiv_coeff

/-- info: 'SteklovLean.LocalPiolaCoefficients.fderiv_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPiolaCoefficients.fderiv_vector

/-- info: 'SteklovLean.LocalPiolaCoefficients.coeff_eq_inverse_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalPiolaCoefficients.coeff_eq_inverse_derivative
