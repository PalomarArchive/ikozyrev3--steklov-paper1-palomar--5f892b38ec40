module

public import SteklovLean.HalfSpaceOneSidedRellichIntegral

@[expose] public section

/-! # Tangential control from the one-sided Rellich identity

Rearrange the exact identity to bound the tangential boundary derivative.
The coefficient error and divergence source have the opposite signs from
the normal estimate. No reversed normal inequality is assumed.
-/

noncomputable section
open MeasureTheory Set Filter Module
open scoped ContDiff BigOperators Topology

namespace SteklovLean.HalfSpaceTangentialRellich
open PlanarFluxReflection PlanarFluxOneSided HalfSpaceDivergenceExpansion
open HalfSpaceRellichStress HalfSpaceProductGreen HalfSpaceRellichIntegral
open HalfSpaceOneSidedRellichIntegral

/-- The same one-sided divergence identity controls tangential boundary
energy when the negative coefficient error and positive source are bounded. -/
theorem boundary_tangential_integral_le_source
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux A f i) i z = g z)
    (lam Λ C D : ℝ) (sourceEnergy : Plane → ℝ)
    (hN : Integrable (fun t : ℝ ↦ rderiv f 0 (0, t) ^ 2))
    (hAN : Integrable (fun t : ℝ ↦ A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2))
    (hT : Integrable (fun t : ℝ ↦ rderiv f 1 (0, t) ^ 2))
    (hAT : Integrable (fun t : ℝ ↦ A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2))
    (hE : Integrable (fun z ↦ ∑ j, ∑ k,
      rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        (volume.restrict productUpperHalfPlane))
    (hBulk : Integrable (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
        (volume.restrict productUpperHalfPlane))
    (hSource : Integrable (fun z ↦ 2 * rderiv f 0 z * g z)
        (volume.restrict productUpperHalfPlane))
    (hSourceEnergy : Integrable sourceEnergy (volume.restrict productUpperHalfPlane))
    (hnormal : ∀ᵐ t : ℝ ∂volume,
      A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 ≤ Λ * rderiv f 0 (0, t) ^ 2)
    (htangential : ∀ᵐ t : ℝ ∂volume,
      lam * rderiv f 1 (0, t) ^ 2 ≤ A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2)
    (herror : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      -(∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
        rderiv f j z * rderiv f k z) ≤
          C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2))
    (hsource : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      2 * rderiv f 0 z * g z ≤ D * sourceEnergy z) :
    lam * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) ≤
      Λ * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) +
        C * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
          ∂(volume.restrict productUpperHalfPlane)) +
        D * (∫ z, sourceEnergy z ∂(volume.restrict productUpperHalfPlane)) := by
  let err : Plane → ℝ := fun z ↦ ∑ j, ∑ k,
    rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z
  let src : Plane → ℝ := fun z ↦ 2 * rderiv f 0 z * g z
  have hbalance := integral_boundary_energy_eq_coefficient_error_source_oneSided
    hA hsymm hf hfc hdiv
  rw [integral_sub hAN hAT] at hbalance
  have hbalance' :
      (∫ t : ℝ, A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) -
        (∫ t : ℝ, A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2) =
      ∫ z, (src z - err z) ∂(volume.restrict productUpperHalfPlane) := by
    dsimp only [src, err]
    linarith [hbalance]
  have hn := integral_mono_ae hAN (hN.const_mul Λ) hnormal
  have ht := integral_mono_ae (hT.const_mul lam) hAT htangential
  have hpoint : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      src z - err z ≤
        C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) + D * sourceEnergy z := by
    filter_upwards [herror, hsource] with z he hs
    dsimp only [err, src]
    linarith
  have he := integral_mono_ae (hSource.sub hE)
    ((hBulk.const_mul C).add (hSourceEnergy.const_mul D)) hpoint
  simp only [Pi.sub_apply, Pi.add_apply] at he
  rw [integral_add (hBulk.const_mul C) (hSourceEnergy.const_mul D)] at he
  rw [integral_const_mul, integral_const_mul] at he
  rw [integral_const_mul] at hn ht
  linarith [hbalance']

end SteklovLean.HalfSpaceTangentialRellich

/-- info: 'SteklovLean.HalfSpaceTangentialRellich.boundary_tangential_integral_le_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTangentialRellich.boundary_tangential_integral_le_source
