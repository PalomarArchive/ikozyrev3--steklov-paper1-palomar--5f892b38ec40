module

public import SteklovLean.HalfSpaceDivergenceExpansion

@[expose] public section

/-! # The divergence equation across a zero-extension seam

For C1 coefficients and a C2 scalar, divergence is continuous. A solution
on the positive side which vanishes on the negative side therefore solves
the same equation on the full neighborhood, including the seam.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators

namespace SteklovLean.PlanarZeroExtensionEquation

open PlanarFluxReflection PlanarFluxOneSided HalfSpaceDivergenceExpansion

/-- The classical divergence for the literal coefficient-gradient flux. -/
def divergence (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (w : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ i, fderiv ℝ (flux A w i) z (Module.Basis.finTwoProd ℝ i)

theorem continuousOn_divergence {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) U)
    (hw : ContDiffOn ℝ 2 w U) : ContinuousOn (divergence A w) U := by
  have hfirst (j : Fin 2) : ContDiffOn ℝ 1
      (fun z ↦ fderiv ℝ w z (Module.Basis.finTwoProd ℝ j)) U :=
    (hw.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hflux (i : Fin 2) : ContDiffOn ℝ 1 (flux A w i) U :=
    ContDiffOn.sum fun j _ ↦ (hA i j).mul (hfirst j)
  exact continuousOn_finsetSum _ fun i _ ↦
    ((hflux i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const

/-- The differential equation is local in the coefficient matrix. -/
theorem divergence_congr_coeff {A B : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (w : Plane → ℝ) {z : Plane} (hAB : A =ᶠ[𝓝 z] B) :
    divergence A w z = divergence B w z := by
  apply Finset.sum_congr rfl
  intro i _
  have hflux : flux A w i =ᶠ[𝓝 z] flux B w i := by
    filter_upwards [hAB] with y hy
    simp only [flux, hy]
  exact congrArg (fun L : Plane →L[ℝ] ℝ ↦ L (Module.Basis.finTwoProd ℝ i)) hflux.fderiv_eq

/-- A zero germ of the scalar forces zero flux divergence, for any matrix. -/
theorem divergence_eq_zero_of_zero_germ
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) {w : Plane → ℝ} {z : Plane}
    (hw : w =ᶠ[𝓝 z] 0) : divergence A w z = 0 := by
  have hflux (i : Fin 2) : flux A w i =ᶠ[𝓝 z] 0 := by
    filter_upwards [hw.eventuallyEq_nhds] with y hy
    have hd : fderiv ℝ w y = 0 := by rw [hy.fderiv_eq]; simp
    simp [flux, hd]
  unfold divergence
  apply Finset.sum_eq_zero
  intro i _
  rw [(hflux i).fderiv_eq]
  simp

/-- The positive-side equation and actual negative-side vanishing imply the
full classical equation, including the interface. -/
theorem divergence_eq_zero_on_full {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) U)
    (hw : ContDiffOn ℝ 2 w U)
    (hpos : ∀ z ∈ U, 0 < z.1 → divergence A w z = 0)
    (hneg : ∀ z ∈ U, z.1 < 0 → w z = 0) : EqOn (divergence A w) 0 U := by
  have hc := continuousOn_divergence hU hA hw
  have hupper : EqOn (divergence A w) 0 (U ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
    fun z hz ↦ hpos z hz.1 hz.2.1
  have hclosed : EqOn (divergence A w) 0 (positive ∩ U) := by
    apply hupper.of_subset_closure (hc.mono inter_subset_right) continuousOn_const
    · intro z hz
      exact ⟨(show 0 ≤ z.1 from hz.2.1.le), hz.1⟩
    · intro z hz
      apply hU.inter_closure
      rw [closure_prod_eq, closure_Ioi, closure_univ]
      exact ⟨hz.2, hz.1, mem_univ _⟩
  intro z hz
  by_cases hn : z.1 < 0
  · apply divergence_eq_zero_of_zero_germ A
    filter_upwards [hU.mem_nhds hz,
      (isOpen_lt continuous_fst continuous_const).mem_nhds hn] with y hyU hyN
    exact hneg y hyU hyN
  · exact hclosed ⟨le_of_not_gt hn, hz⟩

end SteklovLean.PlanarZeroExtensionEquation

/-- info: 'SteklovLean.PlanarZeroExtensionEquation.divergence_eq_zero_on_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarZeroExtensionEquation.divergence_eq_zero_on_full
