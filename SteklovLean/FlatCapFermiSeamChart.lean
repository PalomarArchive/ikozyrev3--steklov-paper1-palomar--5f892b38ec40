module

public import SteklovLean.FlatCapFermiSeamMetric

@[expose] public section

/-!
# Smooth local Cartesian charts at the Fermi seam

The normal-coordinate reflection transports the proved smooth local inverse
of the genuine polar map to the Fermi-to-Cartesian transition. This remains a
local statement on coordinate planes; global attachment to the article surface
requires a collar chart of that surface.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology

namespace SteklovLean.FlatCapFermiSeamChart

open FlatCapFermiSeamMetric FlatCapFullWarping FlatCapCartesianTensor
open PolarCoverGeometry

def normalReflection (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (outerRadius c - p.1, p.2)

theorem normalReflection_involutive (c : ℝ) (p : ℝ × ℝ) :
    normalReflection c (normalReflection c p) = p := by
  ext <;> simp [normalReflection]

theorem continuous_normalReflection (c : ℝ) :
    Continuous (normalReflection c) := by
  unfold normalReflection
  fun_prop

theorem contDiff_normalReflection (c : ℝ) :
    ContDiff ℝ ∞ (normalReflection c) := by
  unfold normalReflection
  fun_prop

/-- Around every point with positive reflected radius, the actual Fermi-to-
Cartesian coordinate change has open source and target, mutual inverse, and
smooth forward and reverse maps. -/
theorem exists_smooth_local_fermi_inverse {c : ℝ} {p : ℝ × ℝ}
    (hp : p.1 < outerRadius c) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set Plane) (i : Plane → ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      U ⊆ {y | y.1 < outerRadius c} ∧
      (∀ y ∈ U, fermiToCartesian c y ∈ V ∧ i (fermiToCartesian c y) = y) ∧
      (∀ x ∈ V, i x ∈ U ∧ fermiToCartesian c (i x) = x) ∧
      ContDiffOn ℝ ∞ (fermiToCartesian c) U ∧
      ContDiffOn ℝ ∞ i V := by
  have hr : 0 < (normalReflection c p).1 := by
    dsimp [normalReflection]
    linarith
  obtain ⟨e, hez, hes, he, heSmooth, hiSmooth⟩ :=
    exists_smooth_local_inverse_on
      (U := {z : ℝ × ℝ | 0 < z.1})
      (isOpen_lt continuous_const continuous_fst)
      (fun _ h => h) hr
  let U : Set (ℝ × ℝ) := (normalReflection c) ⁻¹' e.source
  let V : Set Plane := e.target
  let i : Plane → ℝ × ℝ := normalReflection c ∘ e.symm
  have hU : IsOpen U := e.open_source.preimage (continuous_normalReflection c)
  have hpU : p ∈ U := hez
  refine ⟨U, V, i, hU, e.open_target, hpU, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyz := hes hy
    change 0 < outerRadius c - y.1 at hyz
    exact lt_of_sub_pos hyz
  · intro y hy
    have hyr : normalReflection c y ∈ e.source := hy
    have hF : fermiToCartesian c y = e (normalReflection c y) := by
      change polarMap (normalReflection c y) = _
      exact (he _).symm
    rw [hF]
    constructor
    · exact e.map_source hyr
    · change normalReflection c (e.symm (e (normalReflection c y))) = y
      rw [e.left_inv hyr, normalReflection_involutive]
  · intro x hx
    have hxr : e.symm x ∈ e.source := e.map_target hx
    have hiU : i x ∈ U := by
      change normalReflection c (normalReflection c (e.symm x)) ∈ e.source
      rwa [normalReflection_involutive]
    refine ⟨hiU, ?_⟩
    change polarMap (normalReflection c (normalReflection c (e.symm x))) = x
    rw [normalReflection_involutive, ← he, e.right_inv hx]
  · change ContDiffOn ℝ ∞ (polarMap ∘ normalReflection c) U
    exact (contDiff_polarMap.comp (contDiff_normalReflection c)).contDiffOn
  · change ContDiffOn ℝ ∞ (normalReflection c ∘ e.symm) V
    exact (contDiff_normalReflection c).contDiffOn.comp hiSmooth
      (fun x hx => e.map_target hx)

end SteklovLean.FlatCapFermiSeamChart

/-- info: 'SteklovLean.FlatCapFermiSeamChart.exists_smooth_local_fermi_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFermiSeamChart.exists_smooth_local_fermi_inverse
