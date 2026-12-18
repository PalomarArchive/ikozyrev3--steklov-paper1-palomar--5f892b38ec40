module

public import SteklovLean.ConformalFermiUniformPositiveCollar

@[expose] public section

/-!
# Global smooth periodic extension of supplied old-side Fermi data

The diagonal extension is already jointly smooth on the positive side and
at seam angles in the interior of the compact estimate set. One full
period inside that interior transports seam regularity to every angular
lift. Exact equality with the smooth source settles the strictly old side.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiGlobalSmoothExtension

open ProductHalfPlaneC1Splice
open ConformalFermiCorrectionSummability
open ConformalFermiDiagonalPeriodic
open ConformalFermiLocalizedCorrection
open ConformalFermiDiagonalPositiveSmooth

/-- A full period contained in the compact estimate strip makes the one
diagonal continuation jointly smooth at every angular lift of the seam. -/
theorem diagonalExtension_contDiffAt_seam_all_angles
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    (T a : ℝ) (hT : 0 < T)
    (hinterval : Icc a (a + T) ⊆ interior K)
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η))
    (θ : ℝ) :
    ContDiffAt ℝ ∞ (diagonalExtension hφ hK) ((0 : ℝ), θ) := by
  let η : ℝ := toIcoMod hT a θ
  let z : ℤ := toIcoDiv hT a θ
  have hη : η ∈ interior K :=
    hinterval (Ico_subset_Icc_self (toIcoMod_mem_Ico hT a θ))
  have hrep : η + z • T = θ := toIcoMod_add_toIcoDiv_zsmul hT a θ
  have hseam := diagonalExtension_contDiffAt_seam_infty_of_interior hφ hK hη
  let shift : Plane → Plane := fun p => (p.1, p.2 - z • T)
  have hshift : ContDiff ℝ ∞ shift := by
    dsimp [shift]
    fun_prop
  have hshift_val : shift ((0 : ℝ), θ) = ((0 : ℝ), η) := by
    dsimp [shift]
    simp [← hrep]
  have hperiodic : (fun p : Plane => diagonalExtension hφ hK (shift p)) =
      diagonalExtension hφ hK := by
    funext p
    have hperExt : Function.Periodic
        (fun t : ℝ => diagonalExtension hφ hK (p.1, t)) T := by
      intro t
      exact diagonalExtension_periodic_of_old hφ hK T p.1 t hper
    exact hperExt.sub_zsmul_eq z
  have hcomp : ContDiffAt ℝ ∞
      (fun p : Plane => diagonalExtension hφ hK (shift p)) ((0 : ℝ), θ) := by
    exact ContDiffAt.comp ((0 : ℝ), θ) (hshift_val ▸ hseam) hshift.contDiffAt
  simpa only [hperiodic] using hcomp

/-- The one coherent diagonal continuation is globally jointly smooth,
provided one full angular period lies inside the compact estimate strip.
It agrees exactly with the supplied source on the entire old half-plane. -/
theorem diagonalExtension_contDiff_global
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    (T a : ℝ) (hT : 0 < T)
    (hinterval : Icc a (a + T) ⊆ interior K)
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    ContDiff ℝ ∞ (diagonalExtension hφ hK) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  rcases lt_trichotomy p.1 0 with hpneg | hpzero | hppos
  · have hOpen : IsOpen {q : Plane | q.1 < 0} := by
      change IsOpen (Prod.fst ⁻¹' Iio (0 : ℝ))
      exact isOpen_Iio.preimage continuous_fst
    have hleft : left ∈ 𝓝 p := by
      apply Filter.mem_of_superset (hOpen.mem_nhds hpneg)
      intro q hq
      change q.1 < 0 at hq
      exact ⟨hq.le, trivial⟩
    have heq : diagonalExtension hφ hK =ᶠ[𝓝 p] φ := by
      filter_upwards [hleft] with q hq
      exact diagonalExtension_old hφ hK hq.1
    exact (hφ.contDiffAt hleft).congr_of_eventuallyEq heq
  · cases p with
    | mk u θ =>
        dsimp at hpzero ⊢
        subst u
        exact diagonalExtension_contDiffAt_seam_all_angles hφ hK T a hT
          hinterval hper θ
  · have hp : p ∈ positiveSide := hppos
    exact (diagonalExtension_contDiffOn_positiveSide hφ hK).contDiffAt
      (isOpen_positiveSide.mem_nhds hp)

end SteklovLean.ConformalFermiGlobalSmoothExtension

/-- info: 'SteklovLean.ConformalFermiGlobalSmoothExtension.diagonalExtension_contDiffAt_seam_all_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGlobalSmoothExtension.diagonalExtension_contDiffAt_seam_all_angles

/-- info: 'SteklovLean.ConformalFermiGlobalSmoothExtension.diagonalExtension_contDiff_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiGlobalSmoothExtension.diagonalExtension_contDiff_global
