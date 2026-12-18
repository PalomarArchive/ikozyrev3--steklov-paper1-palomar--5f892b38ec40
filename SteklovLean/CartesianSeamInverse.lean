module

public import SteklovLean.FlatCapFermiSeamChart
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section

/-! Smooth inverse of an actual chart with the Cartesian seam reading. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.CartesianSeamInverse
abbrev Cartesian := WithLp 2 (ℝ × ℝ)

def toCartesian (R : ℝ) (p : ℝ × ℝ) : Cartesian :=
  PolarCoverGeometry.polarMap (R-p.1,p.2)

theorem contDiff_toCartesian (R : ℝ) : ContDiff ℝ ∞ (toCartesian R) := by
  exact PolarCoverGeometry.contDiff_polarMap.comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

theorem exists_local_inverse (R : ℝ) (p : ℝ × ℝ) (hp : p.1 < R) :
    ∃ (U : Set (ℝ × ℝ)) (V : Set Cartesian) (i : Cartesian → ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ U ⊆ {q | q.1 < R} ∧
      (∀ q ∈ U, toCartesian R q ∈ V ∧ i (toCartesian R q) = q) ∧
      (∀ x ∈ V, i x ∈ U ∧ toCartesian R (i x) = x) ∧
      ContDiffOn ℝ ∞ (toCartesian R) U ∧ ContDiffOn ℝ ∞ i V := by
  have he : FlatCapFullWarping.outerRadius (R-3) = R := by
    unfold FlatCapFullWarping.outerRadius; ring
  have hh := FlatCapFermiSeamChart.exists_smooth_local_fermi_inverse
    (c := R-3) (p := p) (by rw [he]; exact hp)
  have hf : FlatCapFermiSeamMetric.fermiToCartesian (R-3) = toCartesian R := by
    funext q
    simp only [FlatCapFermiSeamMetric.fermiToCartesian, toCartesian, he]
  simpa only [he, hf] using hh

/-- The inverse of a genuine open chart with the polar reading is smooth
on its whole target. No smoothness of that inverse is assumed. -/
theorem contDiffOn_symm (R : ℝ) (g : OpenPartialHomeomorph (ℝ × ℝ) Cartesian)
    (hR : ∀ p ∈ g.source, p.1 < R)
    (hg : ∀ p ∈ g.source, g p = toCartesian R p) :
    ContDiffOn ℝ ∞ g.symm g.target := by
  intro x hx
  let p := g.symm x
  have hp : p ∈ g.source := g.mapsTo_symm hx
  have hpx : toCartesian R p = x := (hg p hp).symm.trans (g.right_inv hx)
  obtain ⟨U,V,i,hU,hV,hpU,_,hli,_,_,hi⟩ := exists_local_inverse R p (hR p hp)
  have hxV : x ∈ V := hpx ▸ (hli p hpU).1
  have hiAt : ContDiffAt ℝ ∞ i x := (hi x hxV).contDiffAt (hV.mem_nhds hxV)
  have hnear : ∀ᶠ y in nhds x, g.symm y ∈ U :=
    (g.continuousAt_symm hx).eventually (hU.mem_nhds hpU)
  have heq : g.symm =ᶠ[nhds x] i := by
    filter_upwards [g.open_target.mem_nhds hx,hnear] with y hy hyU
    have hq := g.mapsTo_symm hy
    have hh := (hli (g.symm y) hyU).2
    rw [← hg _ hq, g.right_inv hy] at hh
    exact hh.symm
  exact (hiAt.congr_of_eventuallyEq heq).contDiffWithinAt
end SteklovLean.CartesianSeamInverse

/-- info: 'SteklovLean.CartesianSeamInverse.contDiffOn_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CartesianSeamInverse.contDiffOn_symm
