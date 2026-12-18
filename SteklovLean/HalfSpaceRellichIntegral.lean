module

public import SteklovLean.HalfSpaceProductGreen

@[expose] public section

/-!
# Integrated variable-coefficient Rellich identity

This module combines the pointwise Rellich stress identity with Gauss--Green
on the product upper half plane.  Compact support is carried by the scalar
field, so no boundedness assumption on the smooth coefficient field is needed.
-/

noncomputable section

open MeasureTheory Set Module
open scoped ContDiff BigOperators

namespace SteklovLean.HalfSpaceRellichIntegral

open PlanarFluxReflection
open HalfSpaceDivergenceExpansion
open HalfSpaceRellichStress
open HalfSpaceProductGreen

local notation "b" => Basis.finTwoProd ℝ

def stressEnergy (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (f : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, A z j k * rderiv f j z * rderiv f k z

theorem contDiff_rderiv {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (rderiv f i) := by
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem hasCompactSupport_rderiv {f : Plane → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (rderiv f i) :=
  EuclideanClosable.hasCompactSupport_fderiv_apply hf (b i)

theorem contDiff_flux {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j)) (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (flux A f i) := by
  unfold flux
  simp only [Fin.sum_univ_two]
  fun_prop

theorem hasCompactSupport_flux (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    {f : Plane → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (flux A f i) := by
  unfold flux
  simp only [Fin.sum_univ_two]
  exact ((hasCompactSupport_rderiv hf 0).mul_left).add
    (hasCompactSupport_rderiv hf 1).mul_left

theorem contDiff_stress {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j)) (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (stress A f i) := by
  have hmain : ContDiff ℝ 1 (fun z ↦ 2 * (rderiv f 0 z * flux A f i z)) := by
    exact contDiff_const.mul ((contDiff_rderiv hf 0).mul (contDiff_flux hA hf i))
  have hterm (j k : Fin 2) : ContDiff ℝ 1
      (fun z ↦ A z j k * rderiv f j z * rderiv f k z) :=
    ((hA j k).mul (contDiff_rderiv hf j)).mul (contDiff_rderiv hf k)
  have henergy : ContDiff ℝ 1 (stressEnergy A f) := by
    unfold stressEnergy
    simp only [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  by_cases hi : i = 0
  · rw [show stress A f i = fun z ↦
        2 * (rderiv f 0 z * flux A f i z) - stressEnergy A f z by
      funext z
      simp [stress, stressEnergy, hi]]
    exact hmain.sub henergy
  · rw [show stress A f i = fun z ↦
        2 * (rderiv f 0 z * flux A f i z) by
      funext z
      simp [stress, hi]]
    exact hmain

set_option maxHeartbeats 800000 in
theorem hasCompactSupport_stress (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    {f : Plane → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (stress A f i) := by
  have hmain : HasCompactSupport
      (fun z ↦ 2 * (rderiv f 0 z * flux A f i z)) :=
    (hasCompactSupport_flux A hf i).mul_left.mul_left
  have hterm (j k : Fin 2) : HasCompactSupport
      (fun z ↦ A z j k * rderiv f j z * rderiv f k z) :=
    (hasCompactSupport_rderiv hf j).mul_left.mul_right
  have henergy : HasCompactSupport
      (stressEnergy A f) := by
    unfold stressEnergy
    simp only [Fin.sum_univ_two]
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  by_cases hi : i = 0
  · rw [show stress A f i = fun z ↦
        2 * (rderiv f 0 z * flux A f i z) - stressEnergy A f z by
      funext z
      simp [stress, stressEnergy, hi]]
    exact hmain.sub henergy
  · rw [show stress A f i = fun z ↦
        2 * (rderiv f 0 z * flux A f i z) by
      funext z
      simp [stress, hi]]
    exact hmain

/-- The flux of the Rellich stress through the product upper half plane is
the negative normal boundary stress. -/
theorem integral_sum_rderiv_stress_eq_boundary
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j))
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, (∑ i, rderiv (stress A f i) i z)
        ∂(volume.restrict productUpperHalfPlane) =
      -∫ t : ℝ, stress A f 0 (0, t) := by
  have hgreen (i : Fin 2) := integral_productUpperHalfPlane_rderiv_axis_c1
    (contDiff_stress hA hf i) (hasCompactSupport_stress A hfc i) i
  have hint (i : Fin 2) : Integrable (rderiv (stress A f i) i)
      (volume.restrict productUpperHalfPlane) :=
    ((contDiff_stress hA hf i).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
      |>.integrable_of_hasCompactSupport
      (hasCompactSupport_rderiv (hasCompactSupport_stress A hfc i) i)).mono_measure
        Measure.restrict_le_self
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  simp only [Fin.sum_univ_two, hgreen]
  simp

/-- Integrated variable-coefficient Rellich identity. -/
theorem integral_rellich_identity
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j))
    (hsymm : ∀ z i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ t : ℝ, stress A f 0 (0, t) =
      -∫ z, (2 * rderiv f 0 z * (∑ i, rderiv (flux A f i) i z) -
          ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
  have hflux := integral_sum_rderiv_stress_eq_boundary hA hf hfc
  have hboundary : (∫ t : ℝ, stress A f 0 (0, t)) =
      -(∫ z, (∑ i, rderiv (stress A f i) i z)
        ∂(volume.restrict productUpperHalfPlane)) := by
    linarith
  rw [hboundary]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [] with z
  exact sum_rderiv_stress_eq A f z (hf.contDiffAt.of_le (by norm_num))
    (fun i j ↦ (hA i j).differentiable (by simp) |>.differentiableAt) (hsymm z)

/-- For a divergence-form solution, the boundary normal-minus-tangential
energy equals the first-derivative coefficient error in the bulk.  This is
the coercive form used in the boundary estimate. -/
theorem integral_boundary_energy_eq_coefficient_error
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j))
    (hsymm : ∀ z i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productUpperHalfPlane, ∑ i, rderiv (flux A f i) i z = 0) :
    ∫ t : ℝ, (A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
        A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) =
      ∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
  have hrel := integral_rellich_identity hA hsymm hf hfc
  have hset : MeasurableSet productUpperHalfPlane :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hbulk :
      (∫ z, (2 * rderiv f 0 z * (∑ i, rderiv (flux A f i) i z) -
          ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane)) =
      -∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hset] with z hz
    rw [hdiv z hz]
    ring
  rw [hbulk, neg_neg] at hrel
  calc
    _ = ∫ t : ℝ, stress A f 0 (0, t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (stress_zero_eq A f (0, t) (hsymm (0, t) 1 0)).symm
    _ = _ := hrel

/-- Almost-everywhere divergence is sufficient for the same boundary energy
identity.  This is the correct form for a one-sided geometric coefficient,
because the boundary line has planar measure zero. -/
theorem integral_boundary_energy_eq_coefficient_error_ae
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j))
    (hsymm : ∀ z i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      ∑ i, rderiv (flux A f i) i z = 0) :
    ∫ t : ℝ, (A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
        A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) =
      ∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
  have hrel := integral_rellich_identity hA hsymm hf hfc
  have hbulk :
      (∫ z, (2 * rderiv f 0 z * (∑ i, rderiv (flux A f i) i z) -
          ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane)) =
      -∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hdiv] with z hz
    rw [hz]
    ring
  rw [hbulk, neg_neg] at hrel
  calc
    _ = ∫ t : ℝ, stress A f 0 (0, t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (stress_zero_eq A f (0, t) (hsymm (0, t) 1 0)).symm
    _ = _ := hrel

/-- Quantitative coercive consequence of the integrated Rellich identity.
The hypotheses isolate the three estimates supplied geometrically by a
normalized boundary chart: normal ellipticity, tangential boundedness, and
control of the coefficient-derivative error by the bulk first energy. -/
theorem boundary_normal_integral_le
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun z ↦ A z i j))
    (hsymm : ∀ z i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productUpperHalfPlane, ∑ i, rderiv (flux A f i) i z = 0)
    (lam Λ C : ℝ)
    (hN : Integrable (fun t : ℝ ↦ rderiv f 0 (0, t) ^ 2))
    (hAN : Integrable (fun t : ℝ ↦ A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2))
    (hT : Integrable (fun t : ℝ ↦ rderiv f 1 (0, t) ^ 2))
    (hAT : Integrable (fun t : ℝ ↦ A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2))
    (hE : Integrable (fun z ↦ ∑ j, ∑ k,
      rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        (volume.restrict productUpperHalfPlane))
    (hB : Integrable (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
        (volume.restrict productUpperHalfPlane))
    (hnormal : ∀ᵐ t : ℝ ∂volume,
      lam * rderiv f 0 (0, t) ^ 2 ≤ A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2)
    (htangential : ∀ᵐ t : ℝ ∂volume,
      A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2 ≤ Λ * rderiv f 1 (0, t) ^ 2)
    (herror : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z) ≤
        C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)) :
    lam * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) ≤
      Λ * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) +
        C * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
          ∂(volume.restrict productUpperHalfPlane)) := by
  have hbalance := integral_boundary_energy_eq_coefficient_error hA hsymm hf hfc hdiv
  rw [integral_sub hAN hAT] at hbalance
  have hn := integral_mono_ae (hN.const_mul lam) hAN hnormal
  have ht := integral_mono_ae hAT (hT.const_mul Λ) htangential
  have he := integral_mono_ae hE (hB.const_mul C) herror
  rw [integral_const_mul] at hn ht he
  calc
    lam * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) ≤
        ∫ t : ℝ, A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 := hn
    _ = (∫ t : ℝ, A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) +
        ∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
          ∂(volume.restrict productUpperHalfPlane) := by linarith [hbalance]
    _ ≤ Λ * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) +
        C * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
          ∂(volume.restrict productUpperHalfPlane)) := by
      simpa only [] using add_le_add ht he

end SteklovLean.HalfSpaceRellichIntegral

/-- info: 'SteklovLean.HalfSpaceRellichIntegral.integral_rellich_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichIntegral.integral_rellich_identity

/-- info: 'SteklovLean.HalfSpaceRellichIntegral.integral_boundary_energy_eq_coefficient_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichIntegral.integral_boundary_energy_eq_coefficient_error

/-- info: 'SteklovLean.HalfSpaceRellichIntegral.integral_boundary_energy_eq_coefficient_error_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichIntegral.integral_boundary_energy_eq_coefficient_error_ae

/-- info: 'SteklovLean.HalfSpaceRellichIntegral.boundary_normal_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceRellichIntegral.boundary_normal_integral_le
