module

public import SteklovLean.LocalFluxDivergence

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.FlatZeroExtension
open PlanarFluxReflection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def extend (f : Plane → V) (z : Plane) : V := if 0 ≤ z.1 then f z else 0

omit [NormedSpace ℝ V] in
private theorem positive_germ (f : Plane → V) {z : Plane} (hz : 0 < z.1) :
    extend f =ᶠ[𝓝 z] f := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
  simp [extend, hy.le]

omit [NormedSpace ℝ V] in
private theorem negative_germ (f : Plane → V) {z : Plane} (hz : z.1 < 0) :
    extend f =ᶠ[𝓝 z] (fun _ ↦ (0 : V)) := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
  simp [extend, not_le.mpr hy]

/-- A vanishing value and first jet allow zero extension with the expected derivative. -/
theorem hasFDerivAt_extend {f : Plane → V} {z : Plane} (hf : DifferentiableAt ℝ f z)
    (hz : z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0) :
    HasFDerivAt (extend f) (extend (fderiv ℝ f) z) z := by
  rcases lt_trichotomy z.1 0 with hn | he | hp
  · simpa [extend, not_le.mpr hn] using
      (hasFDerivAt_const (0 : V) z).congr_of_eventuallyEq (negative_germ f hn)
  · have h := hf.hasFDerivAt
    rw [(hz he).2] at h
    have hg := FlatOddReflection.hasFDerivAt_ite_of_eq (p := fun y : Plane ↦ 0 ≤ y.1)
      h (hasFDerivAt_const (0 : V) z) (hz he).1
    change HasFDerivAt (extend f) 0 z at hg
    simpa [extend, he, (hz he).2] using hg
  · simpa [extend, hp.le] using hf.hasFDerivAt.congr_of_eventuallyEq (positive_germ f hp)

omit [NormedSpace ℝ V] in
private theorem continuousAt_extend {f : Plane → V} {z : Plane} (hf : ContinuousAt f z)
    (hz : z.1 = 0 → f z = 0) : ContinuousAt (extend f) z := by
  rcases lt_trichotomy z.1 0 with hn | he | hp
  · exact continuousAt_const.congr_of_eventuallyEq (negative_germ f hn)
  · exact FlatOddReflection.continuousAt_ite_of_eq hf continuousAt_const (hz he)
  · exact hf.congr_of_eventuallyEq (positive_germ f hp)

/-- Matching zero jets through order one give C1 zero extension on an open set. -/
theorem contDiffOn_one {f : Plane → V} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U)
    (hz : ∀ z ∈ U, z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0) :
    ContDiffOn ℝ 1 (extend f) U := by
  intro z hzu
  have hD : ContinuousOn (extend (fderiv ℝ f)) U := by
    intro y hy
    exact (continuousAt_extend
      ((hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.continuousAt (hU.mem_nhds hy))
      (fun h ↦ (hz y hy h).2)).continuousWithinAt
  have H : ContDiffAt ℝ 1 (extend f) z := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    refine ⟨extend (fderiv ℝ f), ⟨U, hU.mem_nhds hzu, ?_⟩, ?_⟩
    · intro y hy
      exact hasFDerivAt_extend ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hz y hy)
    · exact (contDiffOn_zero.mpr hD).contDiffAt (hU.mem_nhds hzu)
  exact H.contDiffWithinAt

/-- Matching zero jets through order two give an actual C2 zero extension. -/
theorem contDiffOn_two {f : Plane → V} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U)
    (hz : ∀ z ∈ U, z.1 = 0 → f z = 0 ∧ fderiv ℝ f z = 0 ∧
      fderiv ℝ (fderiv ℝ f) z = 0) : ContDiffOn ℝ 2 (extend f) U := by
  have hD := contDiffOn_one hU (hf.fderiv_of_isOpen hU (m := 1) (by norm_num))
    (fun z hzU hz0 ↦ (hz z hzU hz0).2)
  intro z hzu
  have H : ContDiffAt ℝ 2 (extend f) z := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    refine ⟨extend (fderiv ℝ f), ⟨U, hU.mem_nhds hzu, ?_⟩, hD.contDiffAt (hU.mem_nhds hzu)⟩
    intro y hy
    exact hasFDerivAt_extend ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
      (fun h ↦ ⟨(hz y hy h).1, (hz y hy h).2.1⟩)
  exact H.contDiffWithinAt

end SteklovLean.FlatZeroExtension

/-- info: 'SteklovLean.FlatZeroExtension.hasFDerivAt_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatZeroExtension.hasFDerivAt_extend

/-- info: 'SteklovLean.FlatZeroExtension.contDiffOn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatZeroExtension.contDiffOn_one

/-- info: 'SteklovLean.FlatZeroExtension.contDiffOn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatZeroExtension.contDiffOn_two
