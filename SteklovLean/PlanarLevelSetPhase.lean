module

public import SteklovLean.PlanarCarlemanCutoffGeometry

@[expose] public section

/-! # Quadratic penalization of a general level-set phase

Subtracting the squared Euclidean coordinate distance preserves the first jet
at the interface point and lowers the weight on every cutoff annulus.
-/

noncomputable section
open Set Metric
open scoped ContDiff

namespace SteklovLean.PlanarLevelSetPhase
open PlanarFluxReflection (Plane)
open PlanarDivergenceProduct (energy)

def radiusSq (p x : Plane) : ℝ := (x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2

def phase (f : Plane → ℝ) (p x : Plane) : ℝ := f x - radiusSq p x

theorem contDiff_radiusSq (p : Plane) : ContDiff ℝ ∞ (radiusSq p) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)

theorem radiusSq_self (p : Plane) : radiusSq p p = 0 := by simp [radiusSq]

theorem radiusSq_nonneg (p x : Plane) : 0 ≤ radiusSq p x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radiusSq_ge_of_dist {p x : Plane} {r : ℝ} (hr : 0 ≤ r) (hx : r ≤ dist x p) :
    r ^ 2 ≤ radiusSq p x := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at hx
  rcases hx with hn | ht
  · dsimp only [radiusSq]
    nlinarith [sq_abs (x.1 - p.1), sq_nonneg (x.2 - p.2)]
  · dsimp only [radiusSq]
    nlinarith [sq_abs (x.2 - p.2), sq_nonneg (x.1 - p.1)]

/-- The quadratic penalty has zero differential at its center. -/
theorem hasFDerivAt_radiusSq_self (p : Plane) : HasFDerivAt (𝕜 := ℝ) (radiusSq p) 0 p := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const p.1).pow 2
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const p.2).pow 2
  convert! h1.add h2 using 1; simp

theorem contDiff_phase {f : Plane → ℝ} (hf : ContDiff ℝ 3 f) (p : Plane) :
    ContDiff ℝ 3 (phase f p) :=
  hf.sub ((contDiff_radiusSq p).of_le (by norm_num))

theorem fderiv_phase_self {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (phase f p) p = fderiv ℝ f p := by
  have hd : HasFDerivAt (phase f p) (fderiv ℝ f p) p := by
    convert! hf.hasFDerivAt.sub (hasFDerivAt_radiusSq_self p) using 1; simp
  exact hd.fderiv

theorem energy_phase_self {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p)
    (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) :
    energy A (phase f p) (phase f p) p = energy A f f p := by
  simp only [energy, HalfSpaceDivergenceExpansion.flux, fderiv_phase_self hf]

theorem phase_self (f : Plane → ℝ) (p : Plane) : phase f p p = f p := by
  simp [phase, radiusSq_self]

theorem phase_le_on_annulus {f : Plane → ℝ} {p x : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hx : r ≤ dist x p) (hf : f x ≤ 0) : phase f p x ≤ -(r ^ 2) := by
  have hd := radiusSq_ge_of_dist hr hx
  dsimp only [phase]
  linarith

end SteklovLean.PlanarLevelSetPhase

/-- info: 'SteklovLean.PlanarLevelSetPhase.energy_phase_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarLevelSetPhase.energy_phase_self
