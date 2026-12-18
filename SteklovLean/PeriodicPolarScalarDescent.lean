module

public import SteklovLean.PolarCoverGeometry
public import SteklovLean.ProductCollarPoissonCutoff

@[expose] public section

/-! # Descent of periodic scalars from the polar cover

A periodic smooth scalar on the full polar cover defines a genuine smooth scalar through the
angular cut. Applying this to the cutoff finite Poisson fields gives globally smooth,
compactly-supported annular representatives with their boundary values unchanged.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.PeriodicPolarScalarDescent

open PolarCoverGeometry RegularEndGraph
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open ProductCollarFinitePoissonField ProductCollarPoissonCutoff

/-- The scalar selected by the canonical polar lift. -/
def descendedScalar (v : ℝ × ℝ → ℝ) (x : WithLp 2 (ℝ × ℝ)) : ℝ := v (polarLift x)

/-- Periodicity makes the descended scalar read the original value on every positive polar lift. -/
theorem descendedScalar_polarMap {v : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : 0 < z.1)
    (hp : Function.Periodic (fun θ ↦ v (z.1, θ)) (2 * Real.pi)) :
    descendedScalar v (polarMap z) = v z := by
  apply periodic_eq_of_polarMap_eq (z := polarLift (polarMap z)) (w := z)
    (by change 0 < ‖polarMap z‖; unfold polarMap; rw [norm_polarBase z.1 z.2 hz]; exact hz) hz
    (polarMap_polarLift _)
  change Function.Periodic (fun θ ↦ v (‖polarMap z‖, θ)) (2 * Real.pi)
  unfold polarMap
  rwa [norm_polarBase z.1 z.2 hz]

/-- A periodic `C²` scalar on the polar cover descends smoothly through every angular cut. -/
theorem contDiffOn_descendedScalar {R : ℝ} (hR : 0 < R) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v {z | R < z.1})
    (hp : ∀ r, R < r → Function.Periodic (fun θ ↦ v (r, θ)) (2 * Real.pi)) :
    ContDiffOn ℝ 2 (descendedScalar v) {x | R < ‖x‖} := by
  have hU : IsOpen {z : ℝ × ℝ | R < z.1} := isOpen_lt continuous_const continuous_fst
  intro x hx
  let z := polarLift x
  have hz : R < z.1 := hx
  obtain ⟨e, hze, hsub, he, _, hci⟩ := exists_local_inverse hR hz
  have hxe : x ∈ e.target := by
    have h := e.map_source hze
    rw [he z, polarMap_polarLift] at h
    exact h
  have heq : descendedScalar v =ᶠ[𝓝 x] (v ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hxe] with y hy
    have hPy : polarMap (e.symm y) = y := (he _).symm.trans (e.right_inv hy)
    simpa only [Function.comp_apply, hPy] using
      descendedScalar_polarMap (hR.trans (hsub (e.map_target hy)))
        (hp _ (hsub (e.map_target hy)))
  exact (((hv.contDiffAt (hU.mem_nhds (hsub (e.map_target hxe)))).comp x
    (hci.contDiffAt (e.open_target.mem_nhds hxe))).congr_of_eventuallyEq heq).contDiffWithinAt

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ]

/-- The finite real Poisson field is `2π`-periodic in its real angular coordinate. -/
theorem finitePoissonRealPlaneField_periodic (f : B32 κ) (k : κ) (N : ℕ) (t : ℝ) :
    Function.Periodic (fun θ ↦ finitePoissonRealPlaneField f k N (t, θ))
      (2 * Real.pi) := by
  intro θ
  apply congrArg Complex.re
  rw [finitePoissonPlaneField_eq_circle, finitePoissonPlaneField_eq_circle]
  congr 1
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  simp

/-- The cutoff Poisson field in polar radius `r`, centered on the circle `r = R`. -/
def polarCutoffPoissonCoverField {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ)
    (N : ℕ) (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  cutoffPoissonRealPlaneField ha f k N (z.1 - R, z.2)

theorem polarCutoffPoissonCoverField_contDiff {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (polarCutoffPoissonCoverField ha f k N R) := by
  unfold polarCutoffPoissonCoverField
  exact (cutoffPoissonRealPlaneField_contDiff ha f k N).comp (by fun_prop)

theorem polarCutoffPoissonCoverField_periodic {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R r : ℝ) :
    Function.Periodic (fun θ ↦ polarCutoffPoissonCoverField ha f k N R (r, θ))
      (2 * Real.pi) := by
  intro θ
  change cutoffPoissonRealPlaneField ha f k N (r - R, θ + 2 * Real.pi) =
    cutoffPoissonRealPlaneField ha f k N (r - R, θ)
  unfold cutoffPoissonRealPlaneField
  exact congrArg (fun q : ℝ ↦ collarCutoff ha (r - R) * q)
    (finitePoissonRealPlaneField_periodic f k N (r - R) θ)

/-- The actual Cartesian annular cutoff Poisson scalar. -/
def annularCutoffPoissonField {a : ℝ} (ha : 0 < a) (f : B32 κ) (k : κ)
    (N : ℕ) (R : ℝ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  descendedScalar (polarCutoffPoissonCoverField ha f k N R)

/-- The descended scalar reads the original product-collar formula at every positive radius. -/
theorem annularCutoffPoissonField_polarMap {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R : ℝ) {r θ : ℝ} (hr : 0 < r) :
    annularCutoffPoissonField ha f k N R (polarMap (r, θ)) =
      cutoffPoissonRealPlaneField ha f k N (r - R, θ) := by
  exact descendedScalar_polarMap hr (polarCutoffPoissonCoverField_periodic ha f k N R r)

/-- Near every positive-radius cover point, the Cartesian annular scalar composed with the polar
map is the original cutoff product-collar scalar.  This germ statement is what allows derivative
identification without differentiating the discontinuous canonical angle. -/
theorem annularCutoffPoissonField_comp_polarMap_eventuallyEq {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R : ℝ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    annularCutoffPoissonField ha f k N R ∘ polarMap =ᶠ[𝓝 z]
      polarCutoffPoissonCoverField ha f k N R := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
  exact annularCutoffPoissonField_polarMap ha f k N R hy

/-- The full first Fréchet derivative in radius-angle coordinates is exactly the derivative of
the original cutoff product-collar formula. -/
theorem fderiv_annularCutoffPoissonField_comp_polarMap {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R : ℝ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    fderiv ℝ (annularCutoffPoissonField ha f k N R ∘ polarMap) z =
      fderiv ℝ (polarCutoffPoissonCoverField ha f k N R) z :=
  (annularCutoffPoissonField_comp_polarMap_eventuallyEq ha f k N R hz).fderiv_eq

/-- The full second Fréchet derivative in radius-angle coordinates is likewise the derivative of
the same cutoff product-collar formula. -/
theorem second_fderiv_annularCutoffPoissonField_comp_polarMap {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) (R : ℝ) {z : ℝ × ℝ} (hz : 0 < z.1) :
    fderiv ℝ (fderiv ℝ (annularCutoffPoissonField ha f k N R ∘ polarMap)) z =
      fderiv ℝ (fderiv ℝ (polarCutoffPoissonCoverField ha f k N R)) z :=
  ((annularCutoffPoissonField_comp_polarMap_eventuallyEq ha f k N R hz).fderiv
    (𝕜 := ℝ)).fderiv_eq

/-- On `r = R`, polar descent preserves the exact finite Fourier trace. -/
theorem annularCutoffPoissonField_boundary {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    annularCutoffPoissonField ha f k N R (polarMap (R, θ)) =
      finitePoissonRealPlaneField f k N (0, θ) := by
  rw [annularCutoffPoissonField_polarMap ha f k N R hR]
  simpa using cutoffPoissonRealPlaneField_boundary ha f k N θ

/-- If the circle is wider than the cutoff, the descended field is globally `C²`. -/
theorem annularCutoffPoissonField_contDiff {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) {R : ℝ} (hRa : a / 2 < R) :
    ContDiff ℝ 2 (annularCutoffPoissonField ha f k N R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < ‖x‖
  · let ρ := ‖x‖ / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hxρ : ρ < ‖x‖ := by dsimp [ρ]; linarith
    exact (contDiffOn_descendedScalar (R := ρ) hρ
      ((polarCutoffPoissonCoverField_contDiff ha f k N R).of_le (by norm_num)).contDiffOn
      (fun r _ ↦ polarCutoffPoissonCoverField_periodic ha f k N R r)).contDiffAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hxρ)
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hx) (norm_nonneg x))
    subst x
    have hd : 0 < R - a / 2 := by linarith
    have heq : annularCutoffPoissonField ha f k N R =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × ℝ)) hd] with y hy
      have hyn : ‖y‖ < R - a / 2 := by simpa [Metric.mem_ball] using hy
      apply cutoffPoissonRealPlaneField_eq_zero_of_abs_ge ha f k N
      change a / 2 ≤ |‖y‖ - R|
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- The annular scalar has compact support in the disk of radius `R + a/2`. -/
theorem annularCutoffPoissonField_hasCompactSupport {a : ℝ} (ha : 0 < a)
    (f : B32 κ) (k : κ) (N : ℕ) {R : ℝ} (_hR : 0 < R) :
    HasCompactSupport (annularCutoffPoissonField ha f k N R) := by
  refine HasCompactSupport.intro (isCompact_closedBall
    (0 : WithLp 2 (ℝ × ℝ)) (R + a / 2)) ?_
  intro x hx
  have hnorm : R + a / 2 < ‖x‖ := by
    simpa [Metric.mem_closedBall] using hx
  apply cutoffPoissonRealPlaneField_eq_zero_of_abs_ge ha f k N
  change a / 2 ≤ |‖x‖ - R|
  rw [abs_of_nonneg (by linarith)]
  linarith

end SteklovLean.PeriodicPolarScalarDescent

section AxiomCheck

/-- info: 'SteklovLean.PeriodicPolarScalarDescent.contDiffOn_descendedScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPolarScalarDescent.contDiffOn_descendedScalar

/-- info: 'SteklovLean.PeriodicPolarScalarDescent.annularCutoffPoissonField_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPolarScalarDescent.annularCutoffPoissonField_contDiff

/-- info: 'SteklovLean.PeriodicPolarScalarDescent.annularCutoffPoissonField_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPolarScalarDescent.annularCutoffPoissonField_hasCompactSupport

/-- info: 'SteklovLean.PeriodicPolarScalarDescent.fderiv_annularCutoffPoissonField_comp_polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPolarScalarDescent.fderiv_annularCutoffPoissonField_comp_polarMap

/-- info: 'SteklovLean.PeriodicPolarScalarDescent.second_fderiv_annularCutoffPoissonField_comp_polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicPolarScalarDescent.second_fderiv_annularCutoffPoissonField_comp_polarMap

end AxiomCheck
