module

public import SteklovLean.RegularEndGraphTransportConstructor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The positive cutoff weight of Paper 1

The radial cutoff is one up to R₀ and zero from 2R₀ onward. The paper
formula is smooth even on the planar axis: it is locally constant there.
No positivity of the original planar radius on the compact core is needed.
-/

noncomputable section

open Manifold Filter
open scoped ContDiff Topology

namespace SteklovLean.Paper1CutoffWeight

open ImmersionCoordinates RegularEndGraphTransportConstructor

/-- A fixed smooth cutoff with the orientation used in the paper. -/
def radialCutoff (R₀ s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - R₀) / R₀)

theorem radialCutoff_bounds (R₀ s : ℝ) :
    0 ≤ radialCutoff R₀ s ∧ radialCutoff R₀ s ≤ 1 := by
  unfold radialCutoff
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · linarith [Real.smoothTransition.nonneg ((s - R₀) / R₀)]

theorem radialCutoff_eq_one {R₀ s : ℝ} (hR : 0 < R₀) (hs : s ≤ R₀) :
    radialCutoff R₀ s = 1 := by
  rw [radialCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hR.le), sub_zero]

theorem radialCutoff_eq_zero {R₀ s : ℝ} (hR : 0 < R₀) (hs : 2 * R₀ ≤ s) :
    radialCutoff R₀ s = 0 := by
  rw [radialCutoff, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hR).mpr (by linarith)), sub_self]

theorem contDiff_radialCutoff (R₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (radialCutoff R₀) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const R₀))

/-- Exactly η(r) + (1 − η(r)) r, with the constant-core branch built in. -/
def radialWeight (R₀ s : ℝ) : ℝ :=
  radialCutoff R₀ s + (1 - radialCutoff R₀ s) * s

theorem radialWeight_eq_one {R₀ s : ℝ} (hR : 0 < R₀) (hs : s ≤ R₀) :
    radialWeight R₀ s = 1 := by
  simp [radialWeight, radialCutoff_eq_one hR hs]

theorem radialWeight_eq_radius {R₀ s : ℝ} (hR : 0 < R₀) (hs : 2 * R₀ ≤ s) :
    radialWeight R₀ s = s := by
  simp [radialWeight, radialCutoff_eq_zero hR hs]

theorem one_le_radialWeight {R₀ : ℝ} (hR : 1 ≤ R₀) (s : ℝ) :
    1 ≤ radialWeight R₀ s := by
  by_cases hs : s ≤ R₀
  · rw [radialWeight_eq_one (lt_of_lt_of_le zero_lt_one hR) hs]
  · have hs1 : 1 ≤ s := hR.trans (le_of_lt (lt_of_not_ge hs))
    have hη := (radialCutoff_bounds R₀ s).2
    have hprod := mul_nonneg (sub_nonneg.mpr hη) (sub_nonneg.mpr hs1)
    unfold radialWeight
    nlinarith

theorem contDiff_radialWeight (R₀ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (radialWeight R₀) :=
  (contDiff_radialCutoff R₀ n).add
    ((contDiff_const.sub (contDiff_radialCutoff R₀ n)).mul contDiff_id)

/-- Composing the radial weight with sqrt is smooth at zero as well:
the cutoff makes the composition locally constant near zero. -/
theorem contDiff_radialWeight_sqrt {R₀ : ℝ} (hR : 0 < R₀) (n : ℕ∞) :
    ContDiff ℝ n (fun s ↦ radialWeight R₀ (Real.sqrt s)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : (fun t ↦ radialWeight R₀ (Real.sqrt t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ ↦ (1 : ℝ)) := by
      have hnb : {t : ℝ | Real.sqrt t < R₀} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt Real.continuous_sqrt continuous_const).mem_nhds (by simpa using hR)
      filter_upwards [hnb] with t ht
      exact radialWeight_eq_one hR ht.le
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact (contDiff_radialWeight R₀ n).contDiffAt.comp s (Real.contDiffAt_sqrt hs)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)

/-- The paper cutoff weight on the actual immersed surface. -/
def immersionCutoffWeight (R₀ : ℝ) (p : M) : ℝ :=
  radialWeight R₀ (immersionPlanarRadius F p)

theorem contMDiff_immersionCutoffWeight {R₀ : ℝ} (hR : 0 < R₀) (n : ℕ∞)
    (hcoord : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) n (F.immersionCoordinate i)) :
    ContMDiff I 𝓘(ℝ, ℝ) n (immersionCutoffWeight F R₀) := by
  exact (contDiff_radialWeight_sqrt hR n).contMDiff.comp
    (((hcoord 0).pow 2).add ((hcoord 1).pow 2))

theorem contMDiff_two_immersionCutoffWeight {R₀ : ℝ} (hR : 0 < R₀) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (immersionCutoffWeight F R₀) :=
  contMDiff_immersionCutoffWeight F hR 2 F.immersionCoordinate_contMDiff_two

theorem continuous_immersionCutoffWeight {R₀ : ℝ} (hR : 0 < R₀) :
    Continuous (immersionCutoffWeight F R₀) :=
  (contMDiff_two_immersionCutoffWeight F hR).continuous

theorem one_le_immersionCutoffWeight {R₀ : ℝ} (hR : 1 ≤ R₀) (p : M) :
    1 ≤ immersionCutoffWeight F R₀ p :=
  one_le_radialWeight hR _

theorem immersionCutoffWeight_eq_one {R₀ : ℝ} (hR : 0 < R₀) {p : M}
    (hp : immersionPlanarRadius F p ≤ R₀) :
    immersionCutoffWeight F R₀ p = 1 :=
  radialWeight_eq_one hR hp

theorem immersionCutoffWeight_eq_radius {R₀ : ℝ} (hR : 0 < R₀) {p : M}
    (hp : 2 * R₀ ≤ immersionPlanarRadius F p) :
    immersionCutoffWeight F R₀ p = immersionPlanarRadius F p :=
  radialWeight_eq_radius hR hp

theorem immersionCutoffWeight_eventuallyEq_one {R₀ : ℝ} (hR : 0 < R₀) {p : M}
    (hp : immersionPlanarRadius F p < R₀) :
    immersionCutoffWeight F R₀ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  have hc : Continuous (immersionPlanarRadius F) :=
    Real.continuous_sqrt.comp
      (((F.immersionCoordinate_contMDiff_two 0).continuous.pow 2).add
        ((F.immersionCoordinate_contMDiff_two 1).continuous.pow 2))
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with q hq
  exact immersionCutoffWeight_eq_one F hR hq.le

/-- The planar radius never exceeds the ambient distance from the origin. -/
theorem immersionPlanarRadius_le_norm (p : M) :
    immersionPlanarRadius F p ≤ ‖F.toFun p‖ := by
  have hn : ‖F.toFun p‖ ^ 2 = (F.immersionCoordinate 0 p) ^ 2 +
      (F.immersionCoordinate 1 p) ^ 2 + (F.immersionCoordinate 2 p) ^ 2 := by
    simpa [C2Immersion.immersionCoordinate, ambientCoordinate, Fin.sum_univ_succ,
      add_assoc] using EuclideanSpace.real_norm_sq_eq (F.toFun p)
  have hs : (immersionPlanarRadius F p) ^ 2 =
      (F.immersionCoordinate 0 p) ^ 2 + (F.immersionCoordinate 1 p) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith [norm_nonneg (F.toFun p), sq_nonneg (F.immersionCoordinate 2 p)]

/-- In particular the weight is one near every point of the unit sphere,
including every physical free-boundary point, whenever R₀ > 1. -/
theorem immersionCutoffWeight_eventuallyEq_one_of_unit_sphere
    {R₀ : ℝ} (hR : 1 < R₀) {p : M} (hp : ‖F.toFun p‖ = 1) :
    immersionCutoffWeight F R₀ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  apply immersionCutoffWeight_eventuallyEq_one F (lt_trans zero_lt_one hR)
  have h := immersionPlanarRadius_le_norm F p
  rw [hp] at h
  exact lt_of_le_of_lt h hR

end SteklovLean.Paper1CutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.radialCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialCutoff

/-- info: 'SteklovLean.Paper1CutoffWeight.radialCutoff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialCutoff_bounds

/-- info: 'SteklovLean.Paper1CutoffWeight.radialCutoff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialCutoff_eq_one

/-- info: 'SteklovLean.Paper1CutoffWeight.radialCutoff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialCutoff_eq_zero

/-- info: 'SteklovLean.Paper1CutoffWeight.contDiff_radialCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.contDiff_radialCutoff

/-- info: 'SteklovLean.Paper1CutoffWeight.radialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.radialWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialWeight_eq_one

/-- info: 'SteklovLean.Paper1CutoffWeight.radialWeight_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.radialWeight_eq_radius

/-- info: 'SteklovLean.Paper1CutoffWeight.one_le_radialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.one_le_radialWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.contDiff_radialWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.contDiff_radialWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.contDiff_radialWeight_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.contDiff_radialWeight_sqrt

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionCutoffWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionCutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.contMDiff_immersionCutoffWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.contMDiff_immersionCutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.contMDiff_two_immersionCutoffWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.contMDiff_two_immersionCutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.continuous_immersionCutoffWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.continuous_immersionCutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.one_le_immersionCutoffWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.one_le_immersionCutoffWeight

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eq_one

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eq_radius

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eventuallyEq_one

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionPlanarRadius_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionPlanarRadius_le_norm

/-- info: 'SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eventuallyEq_one_of_unit_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CutoffWeight.immersionCutoffWeight_eventuallyEq_one_of_unit_sphere
