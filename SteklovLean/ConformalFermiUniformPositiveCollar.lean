module

public import SteklovLean.ConformalFermiDiagonalPeriodic
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# Uniform positivity on a compact angular collar

The diagonal continuation is continuous on every compact angular strip.
If its source is positive along the seam over a smaller compact angular
set, the tube lemma yields one positive normal width for the whole set.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiUniformPositiveCollar

open ProductHalfPlaneC1Splice
open ConformalFermiCorrectionSummability
open ConformalFermiDiagonalSeamContinuous
open ConformalFermiDiagonalPeriodic

def interiorStrip (K : Set ℝ) : Set Plane := univ ×ˢ interior K

theorem isOpen_interiorStrip (K : Set ℝ) : IsOpen (interiorStrip K) := by
  exact isOpen_univ.prod isOpen_interior

theorem diagonalExtension_continuousOn_interiorStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (diagonalExtension hφ hK) (interiorStrip K) := by
  apply (diagonalExtension_continuousOn_angularStrip hφ hK).mono
  intro p hp
  change p ∈ univ ×ˢ interior K at hp
  exact ⟨trivial, interior_subset hp.2⟩

theorem isOpen_positive_interiorStrip
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K) :
    IsOpen (interiorStrip K ∩
      (diagonalExtension hφ hK) ⁻¹' Ioi (0 : ℝ)) := by
  exact (diagonalExtension_continuousOn_interiorStrip hφ hK).isOpen_inter_preimage
    (isOpen_interiorStrip K) isOpen_Ioi

/-- One normal width preserves positivity at every angle of a compact
subset of the interior angular strip. -/
theorem exists_uniform_positive_collar
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K J : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    (hJK : J ⊆ interior K)
    (hpos : ∀ θ ∈ J, 0 < φ ((0 : ℝ), θ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u θ : ℝ,
      0 ≤ u → u < ε → θ ∈ J →
        0 < diagonalExtension hφ hK (u, θ) := by
  let N : Set Plane := interiorStrip K ∩
    (diagonalExtension hφ hK) ⁻¹' Ioi (0 : ℝ)
  have hN : IsOpen N := isOpen_positive_interiorStrip hφ hK
  have hseam : ({(0 : ℝ)} : Set ℝ) ×ˢ J ⊆ N := by
    intro p hp
    have hu : p.1 = 0 := hp.1
    have hθ : p.2 ∈ J := hp.2
    have hφpos : 0 < φ (0, p.2) := hpos p.2 hθ
    have hExt : 0 < diagonalExtension hφ hK p := by
      have hOld : p.1 ≤ 0 := hu.le
      rw [diagonalExtension_old hφ hK hOld]
      cases p with
      | mk u θ =>
          dsimp at hu hφpos ⊢
          subst u
          exact hφpos
    exact ⟨⟨trivial, hJK hθ⟩, hExt⟩
  obtain ⟨U, V, hUopen, _hVopen, h0U, hJV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hJ hN hseam
  have hzU : (0 : ℝ) ∈ U := h0U (by simp)
  obtain ⟨l, r, h0I, hIU⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hUopen.mem_nhds hzU)
  refine ⟨r, h0I.2, ?_⟩
  intro u θ hu hur hθ
  have huU : u ∈ U := hIU ⟨by linarith [h0I.1], hur⟩
  exact (hUV ⟨huU, hJV hθ⟩).2

/-- A full closed period interval controls positivity at every lift of
the angular variable, using the actual period of the same extension. -/
theorem exists_global_positive_collar_of_period
    {φ : Plane → ℝ} (hφ : ContDiffOn ℝ ∞ φ left)
    {K : Set ℝ} (hK : IsCompact K)
    (T a : ℝ) (hT : 0 < T)
    (hinterval : Icc a (a + T) ⊆ interior K)
    (hpos : ∀ θ ∈ Icc a (a + T), 0 < φ ((0 : ℝ), θ))
    (hper : ∀ v ≤ 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u θ : ℝ,
      0 ≤ u → u < ε → 0 < diagonalExtension hφ hK (u, θ) := by
  obtain ⟨ε, hε, hcollar⟩ :=
    exists_uniform_positive_collar hφ hK isCompact_Icc hinterval hpos
  refine ⟨ε, hε, ?_⟩
  intro u θ hu hur
  let η : ℝ := toIcoMod hT a θ
  let z : ℤ := toIcoDiv hT a θ
  have hη : η ∈ Icc a (a + T) := Ico_subset_Icc_self (toIcoMod_mem_Ico hT a θ)
  have hrep : η + z • T = θ := toIcoMod_add_toIcoDiv_zsmul hT a θ
  have hExtPer : Function.Periodic
      (fun t : ℝ => diagonalExtension hφ hK (u, t)) T := by
    intro t
    exact diagonalExtension_periodic_of_old hφ hK T u t hper
  have hpositive := hcollar u η hu hur hη
  rw [← hrep]
  exact (hExtPer.zsmul z η) ▸ hpositive

end SteklovLean.ConformalFermiUniformPositiveCollar

/-- info: 'SteklovLean.ConformalFermiUniformPositiveCollar.exists_uniform_positive_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformPositiveCollar.exists_uniform_positive_collar

/-- info: 'SteklovLean.ConformalFermiUniformPositiveCollar.exists_global_positive_collar_of_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiUniformPositiveCollar.exists_global_positive_collar_of_period
