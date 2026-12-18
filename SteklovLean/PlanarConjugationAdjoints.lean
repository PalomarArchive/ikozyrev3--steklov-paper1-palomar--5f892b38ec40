module

public import SteklovLean.PlanarExponentialConjugation
public import SteklovLean.EuclideanClosable

@[expose] public section

/-! # Integration by parts for the exponentially conjugated operator

All integrals use planar Lebesgue measure. Coefficients and the weight need
regularity only on the open domain; test functions have compact support there.
The transport correction is skew symmetric in the actual integral pairing.
No Carleman lower bound or unique continuation is assumed here.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators

namespace SteklovLean.PlanarConjugationAdjoints

open PlanarFluxReflection (Plane)
open HalfSpaceDivergenceExpansion (flux)
open PlanarZeroExtensionEquation (divergence continuousOn_divergence)
open PlanarDivergenceProduct
open PlanarExponentialConjugation
open EuclideanClosable
local notation "b" => Module.Basis.finTwoProd ℝ

theorem integrable_mul_test {U : Set Plane} (hU : IsOpen U) {q t : Plane → ℝ}
    (hq : ContinuousOn q U) (ht : Continuous t) (htc : HasCompactSupport t)
    (htU : tsupport t ⊆ U) : Integrable (fun x ↦ q x * t x) :=
  (continuous_mul_of_continuousOn hU hq ht htU).integrable_of_hasCompactSupport htc.mul_left

theorem integrable_energy_test {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ t : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 2 φ U) (ht : ContDiff ℝ ∞ t)
    (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    Integrable (energy A t φ) := by
  have hi (i : Fin 2) : Integrable (fun x ↦ flux A φ i x * fderiv ℝ t x (b i)) :=
    integrable_mul_test hU (contDiffOn_flux hU hA hφ i).continuousOn
      (contDiff_fderiv_apply ht (b i)).continuous
      (hasCompactSupport_fderiv_apply htc (b i))
      ((tsupport_fderiv_apply_subset (b i)).trans htU)
  apply ((hi 0).add (hi 1)).congr
  filter_upwards [] with x
  simp only [Pi.add_apply, energy, Fin.sum_univ_two]
  ring

/-- Green's identity for the literal variable-coefficient divergence. Symmetry
of the matrix is not needed for this ordering of the energy pairing. -/
theorem integral_divergence_mul_test {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ t : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hφ : ContDiffOn ℝ 2 φ U) (ht : ContDiff ℝ ∞ t)
    (htc : HasCompactSupport t) (htU : tsupport t ⊆ U) :
    (∫ x, divergence A φ x * t x) = -∫ x, energy A t φ x := by
  have hflux (i : Fin 2) := contDiffOn_flux hU hA hφ i
  have hd (i : Fin 2) : ContinuousOn (fun x ↦ fderiv ℝ (flux A φ i) x (b i)) U :=
    ((hflux i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
  have hparts (i : Fin 2) := integral_fderiv_mul_test (μ := (volume : Measure Plane))
    (b i) hU (fun x hx ↦ ((hflux i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
    (hflux i).continuousOn (hd i) ht htc htU
  have hleft (i : Fin 2) : Integrable (fun x ↦ fderiv ℝ (flux A φ i) x (b i) * t x) :=
    integrable_mul_test hU (hd i) ht.continuous htc htU
  have hright (i : Fin 2) : Integrable (fun x ↦ flux A φ i x * fderiv ℝ t x (b i)) :=
    integrable_mul_test hU (hflux i).continuousOn (contDiff_fderiv_apply ht (b i)).continuous
      (hasCompactSupport_fderiv_apply htc (b i))
      ((tsupport_fderiv_apply_subset (b i)).trans htU)
  simp only [divergence, energy, Fin.sum_univ_two, add_mul]
  rw [integral_add (hleft 0) (hleft 1), hparts 0, hparts 1]
  simp_rw [mul_comm (fderiv ℝ t _ _) (flux A φ _ _)]
  rw [integral_add (hright 0) (hright 1)]
  ring

theorem energy_mul_left (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    {f g : Plane → ℝ} (φ : Plane → ℝ) {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    energy A (f * g) φ x = f x * energy A g φ x + g x * energy A f φ x := by
  simp only [energy, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem continuousOn_energy {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    ContinuousOn (energy A f g) U :=
  continuousOn_finsetSum _ fun i _ ↦
    (((hf.fderiv_of_isOpen (m := 1) hU (by norm_num)).clm_apply contDiffOn_const).continuousOn).mul
      (contDiffOn_flux hU hA hg i).continuousOn

/-- The first-order term with the full divergence correction is skew symmetric
on smooth compactly supported tests. Matrix symmetry is local to the domain. -/
theorem integral_transport_skew {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 2 φ U)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfU : tsupport f ⊆ U) (hgU : tsupport g ⊆ U) (τ : ℝ) :
    (∫ x, transportPart A φ f τ x * g x) =
      -∫ x, f x * transportPart A φ g τ x := by
  have hf2 : ContDiffOn ℝ 2 f U := (hf.of_le (by norm_num)).contDiffOn
  have hg2 : ContDiffOn ℝ 2 g U := (hg.of_le (by norm_num)).contDiffOn
  have hcont (v : Plane → ℝ) (hv : ContDiffOn ℝ 2 v U) :
      ContinuousOn (transportPart A φ v τ) U :=
    (continuousOn_const.mul (continuousOn_energy hU hA hφ hv)).sub
      ((continuousOn_const.mul (continuousOn_divergence hU hA hφ)).mul hv.continuousOn)
  have hleft := integrable_mul_test hU (hcont f hf2) hg.continuous hgc hgU
  have hright : Integrable (fun x ↦ f x * transportPart A φ g τ x) := by
    simpa only [mul_comm] using integrable_mul_test hU (hcont g hg2) hf.continuous hfc hfU
  have ht : ContDiff ℝ ∞ (f * g) := hf.mul hg
  have htc : HasCompactSupport (f * g) := hfc.mul_right
  have htU : tsupport (f * g) ⊆ U := (tsupport_mul_subset_left (f := f) (g := g)).trans hfU
  have hiE := integrable_energy_test hU hA hφ ht htc htU
  have hiL := integrable_mul_test hU (continuousOn_divergence hU hA hφ) ht.continuous htc htU
  have hgreen := integral_divergence_mul_test hU hA hφ ht htc htU
  have heq (x : Plane) : transportPart A φ f τ x * g x + f x * transportPart A φ g τ x =
      (-2 * τ) * (energy A (f * g) φ x + divergence A φ x * (f * g) x) := by
    rw [energy_mul_left A φ (hf.differentiable (by simp)).differentiableAt
      (hg.differentiable (by simp)).differentiableAt]
    by_cases hx : x ∈ U
    · rw [transportPart, transportPart, energy_symm A φ f x (hs x hx),
        energy_symm A φ g x (hs x hx)]
      simp only [Pi.mul_apply]
      ring
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfU h))
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgU h))
      simp [hfx, hgx]
  have hzero : (∫ x, transportPart A φ f τ x * g x + f x * transportPart A φ g τ x) = 0 := by
    simp_rw [heq]
    rw [integral_const_mul, integral_add hiE hiL, hgreen]
    ring
  rw [integral_add hleft hright] at hzero
  linarith

/-- The second-order part is symmetric on the same compactly supported domain.
This is an integral identity, not a self-adjoint operator realization. -/
theorem integral_secondOrder_symm {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {φ f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hs : ∀ x ∈ U, (A x).IsSymm) (hφ : ContDiffOn ℝ 2 φ U)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfU : tsupport f ⊆ U) (hgU : tsupport g ⊆ U) (τ : ℝ) :
    (∫ x, secondOrderPart A φ f τ x * g x) =
      ∫ x, f x * secondOrderPart A φ g τ x := by
  have hf2 : ContDiffOn ℝ 2 f U := (hf.of_le (by norm_num)).contDiffOn
  have hg2 : ContDiffOn ℝ 2 g U := (hg.of_le (by norm_num)).contDiffOn
  have hDf := integrable_mul_test hU (continuousOn_divergence hU hA hf2) hg.continuous hgc hgU
  have hDg := integrable_mul_test hU (continuousOn_divergence hU hA hg2) hf.continuous hfc hfU
  have hpot : ContinuousOn (fun x ↦ τ ^ 2 * energy A φ φ x) U :=
    continuousOn_const.mul (continuousOn_energy hU hA hφ hφ)
  have hPf := integrable_mul_test hU (hpot.mul hf.continuous.continuousOn) hg.continuous hgc hgU
  have hPg := integrable_mul_test hU (hpot.mul hg.continuous.continuousOn) hf.continuous hfc hfU
  simp only [Pi.mul_apply] at hPf hPg
  have hE : (∫ x, energy A g f x) = ∫ x, energy A f g x := by
    apply integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    · exact energy_symm A g f x (hs x hx)
    · have hdf : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hfU h))
      simp [energy, flux, hdf]
  calc
    _ = ∫ x, secondOrderPart A φ g τ x * f x := by
      simp only [secondOrderPart, add_mul]
      rw [integral_add hDf hPf, integral_add hDg hPg,
        integral_divergence_mul_test hU hA hf2 hg hgc hgU,
        integral_divergence_mul_test hU hA hg2 hf hfc hfU, hE]
      congr 1
      apply integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    _ = _ := integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

end SteklovLean.PlanarConjugationAdjoints

/-- info: 'SteklovLean.PlanarConjugationAdjoints.integral_divergence_mul_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarConjugationAdjoints.integral_divergence_mul_test

/-- info: 'SteklovLean.PlanarConjugationAdjoints.integral_transport_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarConjugationAdjoints.integral_transport_skew

/-- info: 'SteklovLean.PlanarConjugationAdjoints.integral_secondOrder_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarConjugationAdjoints.integral_secondOrder_symm
