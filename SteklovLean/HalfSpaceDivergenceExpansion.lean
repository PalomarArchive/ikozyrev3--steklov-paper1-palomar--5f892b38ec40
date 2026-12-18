module

public import SteklovLean.BoundaryPrincipalLimit

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.HalfSpaceDivergenceExpansion
open PlanarFluxReflection PlanarFluxOneSided
local notation "b" => Module.Basis.finTwoProd ℝ

def flux (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (f : Plane → ℝ) (i : Fin 2) (z : Plane) : ℝ :=
  ∑ j, A z i j * fderiv ℝ f z (b j)

def drift (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (U : Set Plane) (j : Fin 2) (z : Plane) : ℝ :=
  ∑ i, fderivWithin ℝ (fun y ↦ A y i j) (positive ∩ U) z (b i)

/-- The actual divergence expands into principal and drift terms. All
coefficient derivatives are taken within the original positive domain. -/
theorem divergence_eq {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) (positive ∩ U))
    {z : Plane} (hz : z ∈ U) (hz0 : 0 < z.1) :
    (∑ i, fderiv ℝ (flux A f i) z (b i)) =
      (∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ f) z (b i) (b j)) +
      (∑ j, drift A U j z * fderiv ℝ f z (b j)) := by
  have hn : positive ∩ U ∈ 𝓝 z := inter_mem
    (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz0)
      (fun y hy ↦ (show 0 ≤ y.1 from hy.le))) (hU.mem_nhds hz)
  have ha (i j : Fin 2) := ((hA i j).contDiffAt hn).differentiableAt (by norm_num)
  have hd := ((hf.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have hdf (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (b j)) z :=
    hd.clm_apply (differentiableAt_const _)
  have hsec (i j : Fin 2) : fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) z (b i) =
      fderiv ℝ (fderiv ℝ f) z (b i) (b j) := by
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) z)).fderiv
    simpa using DFunLike.congr_fun h (b i)
  have hrow (i : Fin 2) : fderiv ℝ (flux A f i) z (b i) =
      ∑ j, (fderiv ℝ (fun y ↦ A y i j) z (b i) * fderiv ℝ f z (b j) +
        A z i j * fderiv ℝ (fderiv ℝ f) z (b i) (b j)) := by
    unfold flux
    have hs := fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ (ha i j).mul (hdf j))
    dsimp only [Pi.mul_apply] at hs
    rw [hs]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_mul (ha i j) (hdf j)]
    simp only [add_apply, smul_apply, smul_eq_mul, hsec]
    ring
  simp_rw [hrow, drift, fderivWithin_of_mem_nhds hn]
  simp only [Fin.sum_univ_two]
  ring

/-- Zero divergence with one-sided C1 coefficients and zero Cauchy data
suffices for C2 zero extension; no expanded or boundary PDE is assumed. -/
theorem contDiffOn_zero_extension {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hzero : ∀ z ∈ U, z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) (positive ∩ U))
    (hA00 : ∀ z ∈ U, z.1 = 0 → A z 0 0 ≠ 0)
    (hdiv : ∀ z ∈ U, 0 < z.1 → (∑ i, fderiv ℝ (flux A f i) z (b i)) = 0) :
    ContDiffOn ℝ 2 (FlatZeroExtension.extend f) U := by
  apply BoundaryPrincipalLimit.contDiffOn_zero_extension hU hf hzero A (drift A U)
    (fun i j ↦ (hA i j).continuousOn)
    (fun j ↦ BoundaryPrincipalLimit.coefficient_drift_continuous hU A hA j) hA00
  intro z hz hz0
  exact (divergence_eq hU hf A hA hz hz0).symm.trans (hdiv z hz hz0)

end SteklovLean.HalfSpaceDivergenceExpansion

/-- info: 'SteklovLean.HalfSpaceDivergenceExpansion.divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDivergenceExpansion.divergence_eq

/-- info: 'SteklovLean.HalfSpaceDivergenceExpansion.contDiffOn_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDivergenceExpansion.contDiffOn_zero_extension
