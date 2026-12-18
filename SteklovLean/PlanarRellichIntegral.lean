module

public import SteklovLean.PlanarRellichStress
public import SteklovLean.HalfSpaceRellichIntegral

@[expose] public section

/-! # Full-space Rellich identity with local variable coefficients

The scalar has compact support inside the coefficient domain. The stress
therefore glues to a global compact C1 field, even though the coefficients and
multiplier are only locally C1. No boundary term or integral hypothesis is used.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarRellichIntegral

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open HalfSpaceRellichStress (rderiv)
open HalfSpaceRellichIntegral (contDiff_rderiv)
open PlanarZeroExtensionEquation (divergence continuousOn_divergence)
open PlanarDivergenceProduct (energy contDiffOn_flux)
open PlanarCarlemanPotential (contDiffOn_energy)
open PlanarTransportIntegration (direction divField continuousOn_divField continuousOn_direction)
open PlanarRellichStress
local notation "b" => Module.Basis.finTwoProd ℝ

/-- A convenient support bound for expressions annihilated with the scalar jet. -/
theorem tsupport_subset_of_zero {f v : Plane → ℝ}
    (hzero : ∀ x ∉ tsupport v, f x = 0) : tsupport f ⊆ tsupport v := by
  apply closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hv
  exact hx (hzero x hv)

theorem tsupport_stress_subset (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → Plane → ℝ) (v : Plane → ℝ) (i : Fin 2) :
    tsupport (stress A V v i) ⊆ tsupport v := by
  apply tsupport_subset_of_zero
  intro x hx
  have hd := fderiv_of_notMem_tsupport ℝ hx
  simp [stress, direction, energy, flux, hd]

theorem contDiffOn_stress {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hv : ContDiffOn ℝ 2 v U) (i : Fin 2) :
    ContDiffOn ℝ 1 (stress A V v i) U := by
  have hd : ContDiffOn ℝ 1 (direction V v) U :=
    ContDiffOn.sum fun k _ ↦ (hV k).mul
      ((hv.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)
  exact (contDiffOn_const.mul (hd.mul (contDiffOn_flux hU hA hv i))).sub
    ((hV i).mul (contDiffOn_energy hU hA hv hv))

theorem continuousOn_deformation {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hv : ContDiffOn ℝ 2 v U) :
    ContinuousOn (deformation A V v) U :=
  continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦
    ((contDiffOn_flux hU hA hv i).continuousOn.mul
      (((hV k).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)).mul
        ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)

theorem continuousOn_coefficientDrift {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hv : ContDiffOn ℝ 2 v U) :
    ContinuousOn (coefficientDrift A V v) U :=
  continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦
      (((hV k).continuousOn.mul
        (((hA i j).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)).mul
        ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)).mul
        ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const)

/-- The full stress divergence integrates to zero for a compact C2 scalar.
All regularity of A and V is local to U. -/
theorem integral_divField_stress_eq_zero {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    (∫ x, divField (stress A V v) x) = 0 := by
  have hs (i : Fin 2) : ContDiff ℝ 1 (stress A V v i) :=
    EuclideanC1Integration.contDiff_of_tsupport_subset hU
      (contDiffOn_stress hU hA hV hv.contDiffOn i) ((tsupport_stress_subset A V v i).trans hvU)
  have hc (i : Fin 2) : HasCompactSupport (stress A V v i) :=
    hvc.of_isClosed_subset (isClosed_tsupport _) (tsupport_stress_subset A V v i)
  have hi (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ (stress A V v i) x (b i)) :=
    (EuclideanC1Integration.continuous_fderiv_apply (hs i) (b i)).integrable_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply (hc i) (b i))
  simp only [divField, Fin.sum_univ_two]
  rw [integral_add (hi 0) (hi 1), EuclideanC1Integration.integral_fderiv_eq_zero (hs 0) (hc 0),
    EuclideanC1Integration.integral_fderiv_eq_zero (hs 1) (hc 1), add_zero]

/-- The exact integrated Rellich identity removes all Hessians of v from the
right-hand side. Coefficient derivatives and multiplier deformation remain. -/
theorem integral_rellich {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {V : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hV : ∀ i, ContDiffOn ℝ 1 (V i) U) (hs : ∀ x ∈ U, (A x).IsSymm)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    (∫ x, 2 * direction V v x * divergence A v x) =
      ∫ x, divField V x * energy A v v x + coefficientDrift A V v x - 2 * deformation A V v x := by
  let F : Plane → ℝ := fun x ↦ 2 * direction V v x * divergence A v x
  let G : Plane → ℝ := fun x ↦ divField V x * energy A v v x +
    coefficientDrift A V v x - 2 * deformation A V v x
  have hF : ContinuousOn F U :=
    (continuousOn_const.mul (continuousOn_direction hU (fun i ↦ (hV i).continuousOn)
      (hv.of_le (by norm_num)).contDiffOn)).mul (continuousOn_divergence hU hA hv.contDiffOn)
  have hG : ContinuousOn G U :=
    (((continuousOn_divField hU hV).mul (contDiffOn_energy hU hA hv.contDiffOn hv.contDiffOn).continuousOn).add
      (continuousOn_coefficientDrift hU hA hV hv.contDiffOn)).sub
        (continuousOn_const.mul (continuousOn_deformation hU hA hV hv.contDiffOn))
  have hFs : tsupport F ⊆ tsupport v := by
    apply tsupport_subset_of_zero
    intro x hx
    simp [F, direction, fderiv_of_notMem_tsupport ℝ hx]
  have hGs : tsupport G ⊆ tsupport v := by
    apply tsupport_subset_of_zero
    intro x hx
    simp [G, energy, flux, deformation, coefficientDrift, rderiv, fderiv_of_notMem_tsupport ℝ hx]
  have hiF : Integrable F := EuclideanC1Integration.integrable_of_continuousOn_compactSupport hU hF
    (hvc.of_isClosed_subset (isClosed_tsupport F) hFs) (hFs.trans hvU)
  have hiG : Integrable G := EuclideanC1Integration.integrable_of_continuousOn_compactSupport hU hG
    (hvc.of_isClosed_subset (isClosed_tsupport G) hGs) (hGs.trans hvU)
  have heq (x : Plane) : divField (stress A V v) x = F x - G x := by
    by_cases hx : x ∈ U
    · rw [divField_stress_eq A V v x hv.contDiffAt
        (fun i j ↦ ((hA i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
        (fun i ↦ ((hV i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) (hs x hx)]
      dsimp only [F, G]
      ring
    · have hfv : x ∉ tsupport v := fun h ↦ hx (hvU h)
      have hds (i : Fin 2) : fderiv ℝ (stress A V v i) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h ↦ hfv (tsupport_stress_subset A V v i h))
      have hF0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hfv (hFs h))
      have hG0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hfv (hGs h))
      simp [divField, hds, hF0, hG0]
  have hz := integral_divField_stress_eq_zero hU hA hV hv hvc hvU
  simp_rw [heq] at hz
  rw [integral_sub hiF hiG] at hz
  exact sub_eq_zero.mp hz

end SteklovLean.PlanarRellichIntegral

/-- info: 'SteklovLean.PlanarRellichIntegral.integral_rellich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarRellichIntegral.integral_rellich
