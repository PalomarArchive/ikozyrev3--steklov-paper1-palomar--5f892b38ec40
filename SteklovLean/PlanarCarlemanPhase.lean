module

public import SteklovLean.PlanarCarlemanLocalization

@[expose] public section

/-! # A noncritical phase with tangential decay at a flat interface -/

noncomputable section
open Set
open scoped ContDiff

namespace SteklovLean.PlanarCarlemanPhase
open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)
open HalfSpaceRellichStress (rderiv)

/-- The normal derivative is -1, independently of the tangential coordinate. -/
def phase (p x : Plane) : ℝ := -(x.1 - p.1) - (x.2 - p.2) ^ 2

theorem contDiff_phase (p : Plane) : ContDiff ℝ ∞ (phase p) :=
  ((contDiff_fst.sub contDiff_const).neg).sub ((contDiff_snd.sub contDiff_const).pow 2)

theorem normal_derivative (p x : Plane) : rderiv (phase p) 0 x = -1 := by
  change fderiv ℝ (fun y : Plane ↦ -(y.1 - p.1) - (y.2 - p.2) ^ 2) x
    (Module.Basis.finTwoProd ℝ 0) = -1
  have hn : DifferentiableAt ℝ (fun y : Plane ↦ y.1 - p.1) x := by fun_prop
  have ht : DifferentiableAt ℝ (fun y : Plane ↦ y.2 - p.2) x := by fun_prop
  have hd : HasFDerivAt (fun y : Plane ↦ -(y.1 - p.1) - (y.2 - p.2) ^ 2)
      (-fderiv ℝ (fun y : Plane ↦ y.1 - p.1) x -
        (2 * (x.2 - p.2)) • fderiv ℝ (fun y : Plane ↦ y.2 - p.2) x) x := by
    convert! hn.hasFDerivAt.neg.sub (ht.hasFDerivAt.pow 2) using 1; simp
  rw [hd.fderiv]
  simp [fderiv_fun_sub, fderiv_fst, fderiv_snd]

/-- Positive definiteness, not an assumed noncritical energy, supplies positivity. -/
theorem energy_pos (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (p x : Plane)
    (hA : (A x).PosDef) : 0 < energy A (phase p) (phase p) x := by
  rw [PlanarWeightedEllipticity.energy_eq_quadratic]
  have hn : (fun i ↦ rderiv (phase p) i x) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [normal_derivative] at h0
  have h := hA.dotProduct_mulVec_pos hn
  simpa only [PlanarUniformEllipticity.quadratic, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using h

/-- On the nonzero side of the interface, leaving the inner ball strictly
lowers the phase. Plane has the product (maximum) norm. -/
theorem phase_le_on_annulus {p x : Plane} {r : ℝ} (hr : 0 < r)
    (hx : p.1 ≤ x.1) (hd : r ≤ dist x p) :
    phase p x ≤ -min r (r ^ 2) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at hd
  dsimp only [phase]
  rcases hd with hn | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hn
    have hm := min_le_left r (r ^ 2)
    nlinarith [sq_nonneg (x.2 - p.2)]
  · have hs : r ^ 2 ≤ (x.2 - p.2) ^ 2 := by
      nlinarith [sq_abs (x.2 - p.2)]
    have hm := min_le_right r (r ^ 2)
    linarith

theorem phase_at_center (p : Plane) : phase p p = 0 := by simp [phase]

end SteklovLean.PlanarCarlemanPhase

/-- info: 'SteklovLean.PlanarCarlemanPhase.energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanPhase.energy_pos
