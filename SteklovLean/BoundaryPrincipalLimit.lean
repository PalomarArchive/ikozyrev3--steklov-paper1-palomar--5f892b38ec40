module

public import SteklovLean.BoundaryZeroHessian

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.BoundaryPrincipalLimit
open PlanarFluxReflection PlanarFluxOneSided

private theorem zero_on_closed_side {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContinuousOn f (positive ∩ U))
    (hzero : ∀ z ∈ U, 0 < z.1 → f z = 0) : EqOn f 0 (positive ∩ U) := by
  let S : Set Plane := U ∩ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  have hST : S ⊆ positive ∩ U := fun z hz ↦ ⟨(show 0 ≤ z.1 from hz.2.1.le), hz.1⟩
  have hTS : positive ∩ U ⊆ closure S := by
    intro z hz
    apply hU.inter_closure
    refine ⟨hz.2, ?_⟩
    rw [closure_prod_eq, closure_Ioi, closure_univ]
    exact ⟨hz.1, mem_univ _⟩
  have h0 : EqOn f 0 S := fun z hz ↦ hzero z hz.1 hz.2.1
  exact h0.of_subset_closure hf continuousOn_const hST hTS

/-- The interior second-order equation has its true principal boundary value
when the first jet vanishes; all coefficients need only relative continuity. -/
theorem principal_zero {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Plane → ℝ)
    (hA : ∀ i j, ContinuousOn (fun z ↦ A z i j) (positive ∩ U))
    (hB : ∀ i, ContinuousOn (B i) (positive ∩ U))
    (hPDE : ∀ z ∈ U, 0 < z.1 →
      (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z
        (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) +
      (∑ i, B i z * fderiv ℝ f z (Module.Basis.finTwoProd ℝ i)) = 0)
    {z : Plane} (hz : z ∈ U) (hz0 : z.1 = 0) (hdf : fderiv ℝ f z = 0) :
    (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z
      (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) = 0 := by
  let P := fun z ↦ (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z
    (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) +
    (∑ i, B i z * fderiv ℝ f z (Module.Basis.finTwoProd ℝ i))
  have hd := hf.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hdd := hd.fderiv_of_isOpen hU (m := 0) (by norm_num)
  have hpc : ContinuousOn P (positive ∩ U) := by
    apply ContinuousOn.add
    · apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      exact (hA i j).mul (((hdd.continuousOn.mono inter_subset_right).clm_apply
        continuousOn_const).clm_apply continuousOn_const)
    · apply continuousOn_finsetSum
      intro i _
      exact (hB i).mul ((hd.continuousOn.mono inter_subset_right).clm_apply continuousOn_const)
  have h := zero_on_closed_side hU hpc hPDE ⟨by change 0 ≤ z.1; simp [hz0], hz⟩
  change P z = 0 at h
  simpa only [P, hdf, zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h

/-- The interior elliptic equation and zero Cauchy data yield C2 extension by
zero, without supplying an equation at the boundary or a zero Hessian. -/
theorem contDiffOn_zero_extension {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hzero : ∀ z ∈ U, z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Plane → ℝ)
    (hA : ∀ i j, ContinuousOn (fun z ↦ A z i j) (positive ∩ U))
    (hB : ∀ i, ContinuousOn (B i) (positive ∩ U))
    (hA00 : ∀ z ∈ U, z.1 = 0 → A z 0 0 ≠ 0)
    (hPDE : ∀ z ∈ U, 0 < z.1 →
      (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z
        (Module.Basis.finTwoProd ℝ i) (Module.Basis.finTwoProd ℝ j)) +
      (∑ i, B i z * fderiv ℝ f z (Module.Basis.finTwoProd ℝ i)) = 0) :
    ContDiffOn ℝ 2 (FlatZeroExtension.extend f) U := by
  exact BoundaryZeroHessian.contDiffOn_zero_extension hU hf hzero A hA00
    (fun z hz hz0 ↦ principal_zero hU hf A B hA hB hPDE hz hz0 (hzero z hz hz0).2)

/-- The lower-order coefficients are the actual within-derivatives of the
principal coefficients; their required continuity follows from one-sided C1. -/
theorem coefficient_drift_continuous {U : Set Plane} (hU : IsOpen U)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) (positive ∩ U)) (j : Fin 2) :
    ContinuousOn (fun z ↦ ∑ i, fderivWithin ℝ (fun y ↦ A y i j) (positive ∩ U) z
      (Module.Basis.finTwoProd ℝ i)) (positive ∩ U) := by
  have hu : UniqueDiffOn ℝ (positive ∩ U) := by
    have he : positive = (Ici (0 : ℝ)).prod (univ : Set ℝ) := by
      ext z
      change (0 ≤ z.1) ↔ (0 ≤ z.1 ∧ True)
      simp
    rw [he]
    exact ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ).inter hU
  apply continuousOn_finsetSum
  intro i _
  exact ((hA i j).continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const

end SteklovLean.BoundaryPrincipalLimit

/-- info: 'SteklovLean.BoundaryPrincipalLimit.principal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPrincipalLimit.principal_zero

/-- info: 'SteklovLean.BoundaryPrincipalLimit.contDiffOn_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPrincipalLimit.contDiffOn_zero_extension

/-- info: 'SteklovLean.BoundaryPrincipalLimit.coefficient_drift_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryPrincipalLimit.coefficient_drift_continuous
