module

public import SteklovLean.HalfSpaceC1SymmetricMatrixExtension
public import SteklovLean.HalfSpaceRellichIntegral

@[expose] public section

/-!
# Integrated Rellich identity for one-sided geometric coefficients

This is the regularity/domain interface used by an actual boundary chart.
The coefficient matrix is assumed `C¹` only on the closed physical half
plane, while the equation is needed only in its interior.  Reflection gives a
global symmetric `C¹` matrix; the boundary has zero planar measure, so the
global Rellich identity transports back without an extra hypothesis.
-/

noncomputable section

open MeasureTheory Set Filter Module
open scoped ContDiff BigOperators Topology

namespace SteklovLean.HalfSpaceOneSidedRellichIntegral

open PlanarFluxReflection PlanarFluxOneSided HalfSpaceDivergenceExpansion
open HalfSpaceRellichStress HalfSpaceProductGreen HalfSpaceRellichIntegral
open HalfSpaceC1SymmetricMatrixExtension

private theorem rderiv_eq_of_eventuallyEq {g h : Plane → ℝ} {z : Plane}
    (heq : g =ᶠ[𝓝 z] h) (i : Fin 2) :
    rderiv g i z = rderiv h i z := by
  unfold rderiv
  rw [heq.fderiv_eq]

/-- Exact boundary energy identity for a one-sided symmetric coefficient and
an arbitrary divergence right-hand side.  This is the form needed after a
partition of unity: the localized scalar is no longer divergence free, but
its cutoff and commutator right-hand side is an `L²` reading already
constructed by the boundary Poisson pipeline. -/
theorem integral_boundary_energy_eq_coefficient_error_source_oneSided
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f g : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux A f i) i z = g z) :
    ∫ t : ℝ, (A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
        A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) =
      -∫ z, (2 * rderiv f 0 z * g z -
        ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
  obtain ⟨B, hB, hBsymm, hBA⟩ := exists_extension hA hsymm
  have hopen : IsOpen productOpenUpperHalfPlane := isOpen_Ioi.prod isOpen_univ
  have hopen_pos {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) : z ∈ positive := by
    exact (show 0 < z.1 from hz.1).le
  have hmatrixGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) :
      B =ᶠ[𝓝 z] A := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact hBA y (hopen_pos hy)
  have hentryGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) (i j : Fin 2) :
      (fun y ↦ B y i j) =ᶠ[𝓝 z] fun y ↦ A y i j :=
    (hmatrixGerm hz).fun_comp fun M ↦ M i j
  have hfluxGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) (i : Fin 2) :
      flux B f i =ᶠ[𝓝 z] flux A f i := by
    filter_upwards [hmatrixGerm hz] with y hy
    simp [flux, hy]
  have hdivB : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      ∑ i, rderiv (flux B f i) i z = g z := by
    filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
    rw [show (∑ i, rderiv (flux B f i) i z) =
        ∑ i, rderiv (flux A f i) i z by
      apply Finset.sum_congr rfl
      intro i _
      exact rderiv_eq_of_eventuallyEq (hfluxGerm hz i) i]
    exact hdiv z hz
  have hglobal := integral_rellich_identity hB hBsymm hf hfc
  have hboundary (t : ℝ) : B (0, t) = A (0, t) := by
    exact hBA (0, t) (by simp [positive])
  have hintegrand : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      (2 * rderiv f 0 z * (∑ i, rderiv (flux B f i) i z) -
        ∑ j, ∑ k, rderiv (fun y ↦ B y j k) 0 z *
          rderiv f j z * rderiv f k z) =
      (2 * rderiv f 0 z * g z -
        ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z) := by
    filter_upwards [ae_mem_productOpenUpperHalfPlane, hdivB] with z hz hzdiv
    rw [hzdiv]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [rderiv_eq_of_eventuallyEq (hentryGerm hz j k) 0]
  calc
    _ = ∫ t : ℝ, stress B f 0 (0, t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [stress_zero_eq B f (0, t) (hBsymm (0, t) 1 0), hboundary t]
    _ = -∫ z, (2 * rderiv f 0 z * (∑ i, rderiv (flux B f i) i z) -
          ∑ j, ∑ k, rderiv (fun y ↦ B y j k) 0 z *
            rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := hglobal
    _ = _ := congrArg Neg.neg (integral_congr_ae hintegrand)

/-- Exact boundary energy identity for a symmetric coefficient matrix with
only one-sided `C¹` regularity. -/
theorem integral_boundary_energy_eq_coefficient_error_oneSided
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux A f i) i z = 0) :
    ∫ t : ℝ, (A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
        A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) =
      ∫ z, (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
          rderiv f j z * rderiv f k z)
        ∂(volume.restrict productUpperHalfPlane) := by
  obtain ⟨B, hB, hBsymm, hBA⟩ := exists_extension hA hsymm
  have hopen : IsOpen productOpenUpperHalfPlane := isOpen_Ioi.prod isOpen_univ
  have hopen_pos {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) : z ∈ positive := by
    exact (show 0 < z.1 from hz.1).le
  have hmatrixGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) :
      B =ᶠ[𝓝 z] A := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact hBA y (hopen_pos hy)
  have hentryGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) (i j : Fin 2) :
      (fun y ↦ B y i j) =ᶠ[𝓝 z] fun y ↦ A y i j :=
    (hmatrixGerm hz).fun_comp fun M ↦ M i j
  have hfluxGerm {z : Plane} (hz : z ∈ productOpenUpperHalfPlane) (i : Fin 2) :
      flux B f i =ᶠ[𝓝 z] flux A f i := by
    filter_upwards [hmatrixGerm hz] with y hy
    simp [flux, hy]
  have hdivB : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      ∑ i, rderiv (flux B f i) i z = 0 := by
    filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
    rw [show (∑ i, rderiv (flux B f i) i z) =
        ∑ i, rderiv (flux A f i) i z by
      apply Finset.sum_congr rfl
      intro i _
      exact rderiv_eq_of_eventuallyEq (hfluxGerm hz i) i]
    exact hdiv z hz
  have hglobal := integral_boundary_energy_eq_coefficient_error_ae hB hBsymm hf hfc hdivB
  have hboundary (t : ℝ) : B (0, t) = A (0, t) := by
    exact hBA (0, t) (by simp [positive])
  have herror : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      (∑ j, ∑ k, rderiv (fun y ↦ B y j k) 0 z * rderiv f j z * rderiv f k z) =
        ∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z := by
    filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [rderiv_eq_of_eventuallyEq (hentryGerm hz j k) 0]
  rw [show (∫ t : ℝ, (A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
      A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2)) =
      ∫ t : ℝ, (B (0, t) 0 0 * rderiv f 0 (0, t) ^ 2 -
        B (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hboundary t]]
  rw [hglobal]
  exact integral_congr_ae herror

/-- Quantitative coercive estimate with precisely the one-sided coefficient
regularity available in a physical boundary chart. -/
theorem boundary_normal_integral_le_oneSided
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hdiv : ∀ z ∈ productOpenUpperHalfPlane,
      ∑ i, rderiv (flux A f i) i z = 0)
    (lam Λ C : ℝ)
    (hN : Integrable (fun t : ℝ ↦ rderiv f 0 (0, t) ^ 2))
    (hAN : Integrable (fun t : ℝ ↦ A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2))
    (hT : Integrable (fun t : ℝ ↦ rderiv f 1 (0, t) ^ 2))
    (hAT : Integrable (fun t : ℝ ↦ A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2))
    (hE : Integrable (fun z ↦ ∑ j, ∑ k,
      rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        (volume.restrict productUpperHalfPlane))
    (hBulk : Integrable (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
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
  have hbalance := integral_boundary_energy_eq_coefficient_error_oneSided
    hA hsymm hf hfc hdiv
  rw [integral_sub hAN hAT] at hbalance
  have hn := integral_mono_ae (hN.const_mul lam) hAN hnormal
  have ht := integral_mono_ae hAT (hT.const_mul Λ) htangential
  have he := integral_mono_ae hE (hBulk.const_mul C) herror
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

/-- Quantitative inhomogeneous one-sided Rellich estimate.  Besides the
coefficient error, it retains the localized divergence source and bounds it
against any integrable source-energy majorant.  Young's inequality can be
used by callers to take that majorant to be `|∂₀f|² + |g|²`. -/
theorem boundary_normal_integral_le_source_oneSided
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
    (hSourceEnergy : Integrable sourceEnergy
        (volume.restrict productUpperHalfPlane))
    (hnormal : ∀ᵐ t : ℝ ∂volume,
      lam * rderiv f 0 (0, t) ^ 2 ≤ A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2)
    (htangential : ∀ᵐ t : ℝ ∂volume,
      A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2 ≤ Λ * rderiv f 1 (0, t) ^ 2)
    (herror : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      (∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z *
        rderiv f j z * rderiv f k z) ≤
          C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2))
    (hsource : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      -(2 * rderiv f 0 z * g z) ≤ D * sourceEnergy z) :
    lam * (∫ t : ℝ, rderiv f 0 (0, t) ^ 2) ≤
      Λ * (∫ t : ℝ, rderiv f 1 (0, t) ^ 2) +
        C * (∫ z, (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
          ∂(volume.restrict productUpperHalfPlane)) +
        D * (∫ z, sourceEnergy z
          ∂(volume.restrict productUpperHalfPlane)) := by
  let err : Plane → ℝ := fun z ↦ ∑ j, ∑ k,
    rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z
  let src : Plane → ℝ := fun z ↦ 2 * rderiv f 0 z * g z
  have hbalance := integral_boundary_energy_eq_coefficient_error_source_oneSided
    hA hsymm hf hfc hdiv
  rw [integral_sub hAN hAT] at hbalance
  have hbalance' :
      (∫ t : ℝ, A (0, t) 0 0 * rderiv f 0 (0, t) ^ 2) -
        (∫ t : ℝ, A (0, t) 1 1 * rderiv f 1 (0, t) ^ 2) =
      ∫ z, (err z - src z) ∂(volume.restrict productUpperHalfPlane) := by
    rw [hbalance, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [err, src]
    ring
  have hn := integral_mono_ae (hN.const_mul lam) hAN hnormal
  have ht := integral_mono_ae hAT (hT.const_mul Λ) htangential
  have hES : Integrable (fun z ↦ err z - src z)
      (volume.restrict productUpperHalfPlane) := by
    exact hE.sub hSource
  have hmajor : Integrable (fun z ↦
      C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) + D * sourceEnergy z)
      (volume.restrict productUpperHalfPlane) :=
    (hBulk.const_mul C).add (hSourceEnergy.const_mul D)
  have hpoint : ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      err z - src z ≤
        C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) + D * sourceEnergy z := by
    filter_upwards [herror, hsource] with z he hs
    dsimp only [err, src]
    linarith
  have he := integral_mono_ae hES hmajor hpoint
  rw [integral_add (hBulk.const_mul C) (hSourceEnergy.const_mul D)] at he
  rw [integral_const_mul, integral_const_mul] at he
  rw [integral_const_mul] at hn ht
  linarith [hbalance']

private theorem cross_abs_le (x y : ℝ) :
    |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  have h := sq_nonneg (|x| - |y|)
  nlinarith [sq_abs x, sq_abs y]

private theorem abs_coefficient_term_le {a x y D : ℝ}
    (hD : 0 ≤ D) (ha : |a| ≤ D) :
    |a * x * y| ≤ D * ((x ^ 2 + y ^ 2) / 2) := by
  calc
    |a * x * y| = |a| * |x * y| := by simp only [abs_mul]; ring
    _ ≤ D * ((x ^ 2 + y ^ 2) / 2) :=
      mul_le_mul ha (cross_abs_le x y) (abs_nonneg _) hD

/-- A uniform bound for the four normal coefficient derivatives controls
the absolute Rellich error by the two-component first energy. -/
theorem abs_coefficientError_le_of_abs_rderiv_le
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    {z : Plane} {D : ℝ} (hD : 0 ≤ D)
    (hderiv : ∀ j k, |rderiv (fun y ↦ A y j k) 0 z| ≤ D) :
    |∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z| ≤
      2 * D * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) := by
  let a00 := rderiv (fun y ↦ A y 0 0) 0 z * rderiv f 0 z * rderiv f 0 z
  let a01 := rderiv (fun y ↦ A y 0 1) 0 z * rderiv f 0 z * rderiv f 1 z
  let a10 := rderiv (fun y ↦ A y 1 0) 0 z * rderiv f 1 z * rderiv f 0 z
  let a11 := rderiv (fun y ↦ A y 1 1) 0 z * rderiv f 1 z * rderiv f 1 z
  have h00 : |a00| ≤ D * ((rderiv f 0 z ^ 2 + rderiv f 0 z ^ 2) / 2) :=
    abs_coefficient_term_le hD (hderiv 0 0)
  have h01 : |a01| ≤ D * ((rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) / 2) :=
    abs_coefficient_term_le hD (hderiv 0 1)
  have h10 : |a10| ≤ D * ((rderiv f 1 z ^ 2 + rderiv f 0 z ^ 2) / 2) :=
    abs_coefficient_term_le hD (hderiv 1 0)
  have h11 : |a11| ≤ D * ((rderiv f 1 z ^ 2 + rderiv f 1 z ^ 2) / 2) :=
    abs_coefficient_term_le hD (hderiv 1 1)
  simp only [Fin.sum_univ_two]
  change |a00 + a01 + (a10 + a11)| ≤ _
  calc
    |a00 + a01 + (a10 + a11)| ≤ |a00 + a01| + |a10 + a11| :=
      abs_add_le _ _
    _ ≤ (|a00| + |a01|) + (|a10| + |a11|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |a00| + |a01| + (|a10| + |a11|) := by ring
    _ ≤ _ := by nlinarith

/-- On the compact support of a localized scalar, one-sided `C¹`
coefficients have a single finite Rellich error constant.  Outside that
support the first jet of the scalar vanishes, so the estimate is global
almost everywhere on the physical half plane. -/
theorem exists_coefficientError_bound
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
      |∑ j, ∑ k, rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z| ≤
        C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) := by
  obtain ⟨B, hB, _hBsymm, hBA⟩ :=
    HalfSpaceC1SymmetricMatrixExtension.exists_extension hA hsymm
  let g : Plane → ℝ := fun z ↦ ∑ j, ∑ k, |rderiv (fun y ↦ B y j k) 0 z|
  have hg : Continuous g := by
    dsimp [g]
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro k _
    exact (continuous_rderiv (hB j k) 0).abs
  obtain ⟨M, hM⟩ := hfc.bddAbove_image hg.continuousOn
  let D := max 0 M
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨2 * D, mul_nonneg (by norm_num) hD, ?_⟩
  filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
  by_cases hzf : z ∈ tsupport f
  · have hsum : g z ≤ M := hM ⟨z, hzf, rfl⟩
    have hDM : M ≤ D := le_max_right _ _
    have hboundB (j k : Fin 2) :
        |rderiv (fun y ↦ B y j k) 0 z| ≤ D := by
      have hjk : |rderiv (fun y ↦ B y j k) 0 z| ≤ g z := by
        calc
          _ ≤ ∑ k', |rderiv (fun y ↦ B y j k') 0 z| :=
            Finset.single_le_sum (fun k' _ ↦ abs_nonneg _) (Finset.mem_univ k)
          _ ≤ g z := by
            fin_cases j <;> simp [g, Fin.sum_univ_two] <;> positivity
      exact hjk.trans (hsum.trans hDM)
    have hopen : productOpenUpperHalfPlane ∈ 𝓝 z :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds hz
    have heq (j k : Fin 2) :
        (fun y ↦ B y j k) =ᶠ[𝓝 z] (fun y ↦ A y j k) := by
      filter_upwards [hopen] with y hy
      rw [hBA y (show y ∈ positive by
        change 0 ≤ y.1
        exact hy.1.le)]
    have hboundA (j k : Fin 2) :
        |rderiv (fun y ↦ A y j k) 0 z| ≤ D := by
      rw [← rderiv_eq_of_eventuallyEq (heq j k) 0]
      exact hboundB j k
    exact abs_coefficientError_le_of_abs_rderiv_le hD hboundA
  · have hfd : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hzf
    simp [rderiv, hfd]

/-- The Rellich coefficient error is strongly measurable for the restricted
half-plane measure.  A global `C¹` extension supplies a continuous
representative, and the open physical half plane has full restricted
measure. -/
theorem coefficientError_aestronglyMeasurable
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) :
    AEStronglyMeasurable (fun z ↦ ∑ j, ∑ k,
      rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
        (volume.restrict productUpperHalfPlane) := by
  obtain ⟨B, hB, _hBsymm, hBA⟩ :=
    HalfSpaceC1SymmetricMatrixExtension.exists_extension hA hsymm
  have hcont : Continuous (fun z ↦ ∑ j, ∑ k,
      rderiv (fun y ↦ B y j k) 0 z * rderiv f j z * rderiv f k z) := by
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro k _
    exact (((continuous_rderiv (hB j k) 0).mul
      (continuous_rderiv (hf.of_le (by norm_num)) j)).mul
        (continuous_rderiv (hf.of_le (by norm_num)) k))
  apply hcont.aestronglyMeasurable.restrict.congr
  filter_upwards [ae_mem_productOpenUpperHalfPlane] with z hz
  have hopen : productOpenUpperHalfPlane ∈ 𝓝 z :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds hz
  have heq (j k : Fin 2) :
      (fun y ↦ B y j k) =ᶠ[𝓝 z] (fun y ↦ A y j k) := by
    filter_upwards [hopen] with y hy
    rw [hBA y (show y ∈ positive by
      change 0 ≤ y.1
      exact hy.1.le)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [rderiv_eq_of_eventuallyEq (heq j k) 0]

/-- A compactly supported `C²` scalar with integrable bulk first energy has
an integrable coefficient error, together with a single absolute pointwise
bound by that energy. -/
theorem exists_integrable_coefficientError_bound
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hsymm : ∀ z ∈ positive, ∀ i j, A z i j = A z j i)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hBulk : Integrable (fun z ↦ rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2)
      (volume.restrict productUpperHalfPlane)) :
    ∃ C : ℝ, 0 ≤ C ∧
      Integrable (fun z ↦ ∑ j, ∑ k,
        rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z)
          (volume.restrict productUpperHalfPlane) ∧
      ∀ᵐ z ∂(volume.restrict productUpperHalfPlane),
        |∑ j, ∑ k,
            rderiv (fun y ↦ A y j k) 0 z * rderiv f j z * rderiv f k z| ≤
          C * (rderiv f 0 z ^ 2 + rderiv f 1 z ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_coefficientError_bound hA hsymm hfc
  refine ⟨C, hC, ?_, hbound⟩
  exact (hBulk.const_mul C).mono'
    (coefficientError_aestronglyMeasurable hA hsymm hf) (by
      filter_upwards [hbound] with z hz
      simpa only [Real.norm_eq_abs] using hz)

/-- A compactly supported `C²` scalar has integrable squared coordinate
derivatives on the boundary line. -/
theorem integrable_boundary_rderiv_sq {f : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (i : Fin 2) :
    Integrable (fun t : ℝ ↦ rderiv f i (0, t) ^ 2) := by
  have hd : Continuous (rderiv f i) :=
    continuous_rderiv (hf.of_le (by norm_num)) i
  have hdc : HasCompactSupport (rderiv f i) :=
    HalfSpaceProductGreen.hasCompactSupport_rderiv hfc i
  have hs : Continuous (fun t : ℝ ↦ rderiv f i (0, t)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hsc : HasCompactSupport (fun t : ℝ ↦ rderiv f i (0, t)) :=
    hasCompactSupport_slice_snd hdc 0
  exact (hs.pow 2).integrable_of_hasCompactSupport (by
    simpa only [pow_two] using hsc.mul_right)

/-- Multiplying the squared boundary derivative by the diagonal trace of a
one-sided `C¹` coefficient preserves integrability. -/
theorem integrable_boundary_coefficient_rderiv_sq
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {f : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z ↦ A z i j) positive)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (i : Fin 2) :
    Integrable (fun t : ℝ ↦ A (0, t) i i * rderiv f i (0, t) ^ 2) := by
  have hline : Continuous (fun t : ℝ ↦ A (0, t) i i) := by
    change Continuous ((fun z ↦ A z i i) ∘ fun t : ℝ ↦ (0, t))
    exact (hA i i).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun t ↦ by
        change 0 ≤ (0 : ℝ)
        norm_num)
  have hd : Continuous (rderiv f i) :=
    continuous_rderiv (hf.of_le (by norm_num)) i
  have hdc : HasCompactSupport (rderiv f i) :=
    HalfSpaceProductGreen.hasCompactSupport_rderiv hfc i
  have hs : Continuous (fun t : ℝ ↦ rderiv f i (0, t)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hsc : HasCompactSupport (fun t : ℝ ↦ rderiv f i (0, t)) :=
    hasCompactSupport_slice_snd hdc 0
  exact (hline.mul (hs.pow 2)).integrable_of_hasCompactSupport (by
    simpa only [pow_two] using (hsc.mul_right).mul_left)

end SteklovLean.HalfSpaceOneSidedRellichIntegral

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.integral_boundary_energy_eq_coefficient_error_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.integral_boundary_energy_eq_coefficient_error_oneSided

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.integral_boundary_energy_eq_coefficient_error_source_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.integral_boundary_energy_eq_coefficient_error_source_oneSided

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.boundary_normal_integral_le_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.boundary_normal_integral_le_oneSided

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.boundary_normal_integral_le_source_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.boundary_normal_integral_le_source_oneSided

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.abs_coefficientError_le_of_abs_rderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.abs_coefficientError_le_of_abs_rderiv_le

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.exists_coefficientError_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.exists_coefficientError_bound

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.coefficientError_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.coefficientError_aestronglyMeasurable

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.exists_integrable_coefficientError_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.exists_integrable_coefficientError_bound

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.integrable_boundary_rderiv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.integrable_boundary_rderiv_sq

/-- info: 'SteklovLean.HalfSpaceOneSidedRellichIntegral.integrable_boundary_coefficient_rderiv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceOneSidedRellichIntegral.integrable_boundary_coefficient_rderiv_sq
