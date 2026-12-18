module

public import SteklovLean.ChartOverlap
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace SteklovLean.NestedInteriorCutoffs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Retain the range [0,1] of the actual smooth cutoff construction. -/
theorem bounded {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      (∀ x ∈ K, ψ =ᶠ[𝓝 x] fun _ ↦ 1) ∧ ∀ x, ψ x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hLc, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨ψ, hone, hzero, hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hK.isClosed hKL (n := (⊤ : ℕ∞))
  have hs : tsupport (ψ : E → ℝ) ⊆ L := by
    apply closure_minimal _ hLc
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  exact ⟨ψ, ψ.contMDiff.contDiff, HasCompactSupport.intro hL hzero, hs.trans hLU,
    fun x hx ↦ eventually_nhdsSet_iff_forall.mp hone x hx, hrange⟩

/-- Interior energy and scalar cutoffs fit in one genuine convex compact ball.
Their ranges are bounded, and every small shift from the energy support stays
inside the flat region of the scalar cutoff. -/
theorem nested {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ (r : ℝ) (η ψ : E → ℝ), 0 < r ∧
      IsCompact (Metric.closedBall x (4*r)) ∧ Convex ℝ (Metric.closedBall x (4*r)) ∧
      Metric.closedBall x (4*r) ⊆ U ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Metric.ball x (2*r) ∧
      (∀ z ∈ Metric.closedBall x r, η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, η z ∈ Icc 0 1) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball x (4*r) ∧
      (∀ z ∈ Metric.closedBall x (3*r), ψ =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, ψ z ∈ Icc 0 1) ∧
      tsupport η ⊆ Metric.closedBall x (3*r) ∧
      ∀ z ∈ tsupport η, ∀ (v : E) (h : ℝ), ‖h • v‖ < r → z + h • v ∈ Metric.closedBall x (3*r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := ε/8
  have hr : 0 < r := by dsimp [r]; positivity
  have houter : Metric.closedBall x (4*r) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  obtain ⟨η, hη, hηc, hηs, hηone, hηrange⟩ := bounded (isCompact_closedBall x r) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith : r < 2*r))
  obtain ⟨ψ, hψ, hψc, hψs, hψone, hψrange⟩ := bounded (isCompact_closedBall x (3*r)) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith : 3*r < 4*r))
  refine ⟨r, η, ψ, hr, isCompact_closedBall x (4*r), convex_closedBall x (4*r), houter,
    hη, hηc, hηs, hηone, hηrange, hψ, hψc, hψs, hψone, hψrange, ?_, ?_⟩
  · exact hηs.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith : 2*r ≤ 3*r)))
  · intro z hz v h hh
    have hz' : dist z x < 2*r := hηs hz
    have hshift : dist (z+h • v) z < r := by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hh
    change dist (z+h • v) x ≤ 3*r
    have ht := dist_triangle (z+h • v) z x
    linarith

/-- The nested cutoff radius can be required to lie below any prescribed
positive scale.  This lets analytic absorption constants be chosen before
the geometric localization. -/
theorem nested_below {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (η ψ : E → ℝ), 0 < r ∧ r < R ∧
      IsCompact (Metric.closedBall x (4*r)) ∧ Convex ℝ (Metric.closedBall x (4*r)) ∧
      Metric.closedBall x (4*r) ⊆ U ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Metric.ball x (2*r) ∧
      (∀ z ∈ Metric.closedBall x r, η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, η z ∈ Icc 0 1) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball x (4*r) ∧
      (∀ z ∈ Metric.closedBall x (3*r), ψ =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, ψ z ∈ Icc 0 1) ∧
      tsupport η ⊆ Metric.closedBall x (3*r) ∧
      ∀ z ∈ tsupport η, ∀ (v : E) (h : ℝ), ‖h • v‖ < r →
        z + h • v ∈ Metric.closedBall x (3*r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := min (ε / 8) (R / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrR : r < R := by
    have hle : r ≤ R / 2 := min_le_right _ _
    linarith
  have hrε : r ≤ ε / 8 := min_le_left _ _
  have houter : Metric.closedBall x (4*r) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨η, hη, hηc, hηs, hηone, hηrange⟩ :=
    bounded (isCompact_closedBall x r) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : r < 2*r))
  obtain ⟨ψ, hψ, hψc, hψs, hψone, hψrange⟩ :=
    bounded (isCompact_closedBall x (3*r)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : 3*r < 4*r))
  refine ⟨r, η, ψ, hr, hrR, isCompact_closedBall x (4*r),
    convex_closedBall x (4*r), houter, hη, hηc, hηs, hηone, hηrange,
    hψ, hψc, hψs, hψone, hψrange, ?_, ?_⟩
  · exact hηs.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith : 2*r ≤ 3*r)))
  · intro z hz v h hh
    have hz' : dist z x < 2*r := hηs hz
    have hshift : dist (z+h • v) z < r := by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hh
    change dist (z+h • v) x ≤ 3*r
    have ht := dist_triangle (z+h • v) z x
    linarith

/-- Three nested cutoffs for the variable-coefficient bootstrap.  The inner
cutoff is used in the energy estimate, the middle cutoff localizes the
equation and is flat on every shifted inner support, and the outer cutoff
globalizes the weak `W²,²` jet while remaining identically one throughout
the entire middle support. -/
theorem triple {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ (r : ℝ) (η ψ ζ : E → ℝ), 0 < r ∧
      IsCompact (Metric.closedBall x (4*r)) ∧ Convex ℝ (Metric.closedBall x (4*r)) ∧
      Metric.closedBall x (4*r) ⊆ U ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Metric.ball x (2*r) ∧
      (∀ z ∈ Metric.closedBall x r, η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, η z ∈ Icc 0 1) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball x (4*r) ∧
      (∀ z ∈ Metric.closedBall x (3*r), ψ =ᶠ[𝓝 z] fun _ ↦ 1) ∧ (∀ z, ψ z ∈ Icc 0 1) ∧
      tsupport η ⊆ Metric.closedBall x (3*r) ∧
      (∀ z ∈ tsupport η, ∀ (v : E) (h : ℝ), ‖h • v‖ < r →
        z + h • v ∈ Metric.closedBall x (3*r)) ∧
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      ∀ z ∈ Metric.closedBall x (4*r), ζ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  obtain ⟨r, η, ψ, hr, hK, hconv, hKU, hη, hηc, hηs, hηone, hηrange,
    hψ, hψc, hψs, hψone, hψrange, hη3, hshift⟩ := nested hU hx
  obtain ⟨ζ, hζ, hζc, hζs, hζone, _⟩ := bounded hK hU hKU
  exact ⟨r, η, ψ, ζ, hr, hK, hconv, hKU, hη, hηc, hηs, hηone, hηrange,
    hψ, hψc, hψs, hψone, hψrange, hη3, hshift, hζ, hζc, hζs, hζone⟩

end SteklovLean.NestedInteriorCutoffs

/-- info: 'SteklovLean.NestedInteriorCutoffs.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NestedInteriorCutoffs.bounded

/-- info: 'SteklovLean.NestedInteriorCutoffs.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NestedInteriorCutoffs.nested

/-- info: 'SteklovLean.NestedInteriorCutoffs.nested_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NestedInteriorCutoffs.nested_below

/-- info: 'SteklovLean.NestedInteriorCutoffs.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NestedInteriorCutoffs.triple
