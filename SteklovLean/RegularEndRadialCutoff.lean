module

public import SteklovLean.RegularEndWeightSublevel
public import SteklovLean.CutoffInfinity

@[expose] public section

/-! # Genuine radial cutoffs on independently framed regular ends
The original global end weight equals each end's own radius on its tail.
Its logarithm supplies C2 cutoffs, compact by the original finite-end geometry,
and identically one near the actual physical boundary for every index.
-/
noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndRadialCutoff
open ImmersionCoordinates RegularEndCompactCore RegularEndCutoffWeight
open RegularEndClosedTail CutoffInfinity.Witness

/-- The scalar profile on the genuine positive end radius. -/
def profile (n : ℕ) (r : ℝ) : ℝ := psiB (Real.log r / ((n : ℝ) + 1))

/-- Its actual radial derivative, with the original logarithmic scale. -/
theorem profile_derivative (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profile n)
      (deriv (psiB : ℝ → ℝ) (Real.log r / ((n : ℝ) + 1)) / (((n : ℝ) + 1) * r)) r := by
  have h := (((psiB.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp r
    ((Real.hasDerivAt_log hr.ne').div_const ((n : ℝ) + 1))
  convert h using 1 <;> first | rfl | simp only [div_eq_mul_inv, mul_inv_rev]

private theorem profile_zero_of_large (n : ℕ) {r : ℝ}
    (hr : Real.exp (2 * ((n : ℝ) + 1)) ≤ r) : profile n r = 0 := by
  have hl := Real.log_le_log (Real.exp_pos _) hr
  rw [Real.log_exp] at hl
  apply psiB.zero_of_le_dist
  change (2 : ℝ) ≤ dist (Real.log r / ((n : ℝ) + 1)) 0
  rw [Real.dist_eq, sub_zero]
  exact ((le_div_iff₀ (npos n)).mpr hl).trans (le_abs_self _)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} {κ : Type*} [Fintype κ]
  (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)

/-- A cutoff on the original surface using the exact original finite-end weight. -/
def chi (n : ℕ) (p : M) : ℝ := profile n (globalWeight D R₀ p)

/-- Original C2 regularity suffices; no smooth immersion is substituted. -/
theorem contMDiff_chi (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) (n : ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (chi D R₀ n) := by
  have hw := contMDiff_two_globalWeight D R₀ hDR hR₀
  have hl : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ Real.log (globalWeight D R₀ p)) := by
    intro p
    exact (Real.contDiffAt_log.mpr (ne_of_gt (zero_lt_one.trans_le
      (one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p)))).contMDiffAt.comp p (hw p)
  exact (psiB.contDiff (n := 2)).contMDiff.comp (hl.div_const _)

omit [T2Space M] in
theorem chi_bounds (n : ℕ) (p : M) : 0 ≤ chi D R₀ n p ∧ chi D R₀ n p ≤ 1 :=
  ⟨psiB.nonneg, psiB.le_one⟩

/-- The finite-end cover and proper immersion prove compact support, rather
than assuming an exhaustion or properness of the weight. -/
theorem hasCompactSupport_chi
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) (n : ℕ) :
    HasCompactSupport (chi D R₀ n) := by
  apply HasCompactSupport.intro (RegularEndWeightSublevel.isCompact_sublevel
    D R₀ hdisj hDR hR₀ hproper hK hcover (Real.exp (2 * ((n : ℝ) + 1))))
  intro p hp
  exact profile_zero_of_large n (lt_of_not_ge hp).le

omit [T2Space M] in
/-- On every actual end chart beyond its transition, the scalar is literally
the radial profile in that chart's independently chosen Cartesian coordinates. -/
theorem chi_on_chart
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) (n : ℕ)
    (x : RegularEndSmoothParametrization.positiveExteriorBase (D e).R)
    (hx : 2 * R₀ e ≤ ‖(x : WithLp 2 (ℝ × ℝ))‖) :
    chi D R₀ n ((D e).chart x : M) = profile n ‖(x : WithLp 2 (ℝ × ℝ))‖ := by
  unfold chi
  rw [globalWeight_eq_radius D R₀ hdisj e hR₀ ((D e).chart x).2
    (by simpa only [frameRadius_chart] using hx), frameRadius_chart]

/-- Every index preserves the actual physical boundary, including a neighbourhood
of each boundary point; no eventual threshold or end-frame boundary shift is used. -/
theorem chi_one_near_boundary [IsManifold I 1 M]
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) (n : ℕ) {p : M}
    (hp : I.IsBoundaryPoint p) : chi D R₀ n =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [globalWeight_eventuallyEq_one_of_boundary D R₀ hDR hR₀ hp] with q hq
  change psiB (Real.log (globalWeight D R₀ q) / ((n : ℝ) + 1)) = 1
  rw [hq, Real.log_one, zero_div]
  exact psiB.one_of_mem_closedBall (by simp [psiB])

/-- These geometric cutoffs equal one on any fixed compact set for all sufficiently
large indices, with the threshold chosen before all points of that compact set. -/
theorem eventually_one_on_compact
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ p ∈ K, chi D R₀ n p = 1 := by
  obtain ⟨B, _, hB⟩ := globalWeight_bounds_on_compact D R₀ hDR hR₀ hK
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log B)
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  have hw := hB p hp
  apply psiB.one_of_mem_closedBall
  change dist (Real.log (globalWeight D R₀ p) / ((n : ℝ) + 1)) 0 ≤ (1 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hw.1) (npos n).le),
    div_le_one (npos n)]
  exact (Real.log_le_log (zero_lt_one.trans_le hw.1) hw.2).trans
    (hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))

/-- The actual intrinsic cutoff covector is the derivative of the literal profile
multiplied by the original weight covector. -/
theorem mvfderiv_chi
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) (n : ℕ) (p : M)
    (v : TangentSpace I p) :
    mvfderiv I (chi D R₀ n) p v =
      (deriv (psiB : ℝ → ℝ) (Real.log (globalWeight D R₀ p) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) * globalWeight D R₀ p)) * mvfderiv I (globalWeight D R₀) p v := by
  have hk := profile_derivative n (zero_lt_one.trans_le
    (one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p))
  change mvfderiv I (profile n ∘ globalWeight D R₀) p v = _
  rw [mvfderiv_comp_apply p hk.differentiableAt.mdifferentiableAt
    ((contMDiff_two_globalWeight D R₀ hDR hR₀).mdifferentiableAt (by norm_num))]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  change fderiv ℝ (profile n) (globalWeight D R₀ p)
    (mfderiv I 𝓘(ℝ, ℝ) (globalWeight D R₀) p v) = _
  rw [hk.hasFDerivAt.fderiv]
  change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (globalWeight D R₀) p v) * _ = _
  exact mul_comm _ _

/-- On a true end tail the intrinsic derivative is radial in that end's own frame.
Both the coefficient and covector use the original frameRadius, not ambient norm F. -/
theorem mvfderiv_chi_on_end
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    (e : κ) (n : ℕ) {p : M} (hp : p ∈ (D e).endSet)
    (hr : 2 * R₀ e < frameRadius (D e) p) (v : TangentSpace I p) :
    mvfderiv I (chi D R₀ n) p v =
      (deriv (psiB : ℝ → ℝ) (Real.log (frameRadius (D e) p) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) * frameRadius (D e) p)) * mvfderiv I (frameRadius (D e)) p v := by
  have hw : globalWeight D R₀ =ᶠ[𝓝 p] frameRadius (D e) := by
    filter_upwards [(D e).endSet_open.mem_nhds hp,
      (isOpen_lt continuous_const (continuous_frameRadius (D e))).mem_nhds hr] with q hq hqr
    exact globalWeight_eq_radius D R₀ hdisj e (zero_lt_one.trans (hR₀ e)) hq hqr.le
  have hd : mvfderiv I (globalWeight D R₀) p = mvfderiv I (frameRadius (D e)) p := by
    unfold mvfderiv
    rw [hw.self_of_nhds, hw.mfderiv_eq]
    rfl
  rw [mvfderiv_chi D R₀ hDR hR₀, hw.self_of_nhds, hd]

end SteklovLean.RegularEndRadialCutoff

/-- info: 'SteklovLean.RegularEndRadialCutoff.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.profile

/-- info: 'SteklovLean.RegularEndRadialCutoff.profile_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.profile_derivative

/-- info: 'SteklovLean.RegularEndRadialCutoff.chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.chi

/-- info: 'SteklovLean.RegularEndRadialCutoff.contMDiff_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.contMDiff_chi

/-- info: 'SteklovLean.RegularEndRadialCutoff.chi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.chi_bounds

/-- info: 'SteklovLean.RegularEndRadialCutoff.hasCompactSupport_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.hasCompactSupport_chi

/-- info: 'SteklovLean.RegularEndRadialCutoff.chi_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.chi_on_chart

/-- info: 'SteklovLean.RegularEndRadialCutoff.chi_one_near_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.chi_one_near_boundary

/-- info: 'SteklovLean.RegularEndRadialCutoff.eventually_one_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.eventually_one_on_compact

/-- info: 'SteklovLean.RegularEndRadialCutoff.mvfderiv_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.mvfderiv_chi

/-- info: 'SteklovLean.RegularEndRadialCutoff.mvfderiv_chi_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialCutoff.mvfderiv_chi_on_end
