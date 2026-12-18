module

public import SteklovLean.FlatCapInteriorChart

@[expose] public section

/-!
# Smooth overlap of polar and Cartesian flat-cap coordinates

At every positive-radius point strictly inside the cap, the real polar cover
has a local `C∞` inverse. Its forward map is exactly the Cartesian coordinate
of the corresponding point of the quotient cap. Attachment to the original
surface remains separate.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff

namespace SteklovLean.FlatCapSmoothOverlap

open FlatCapInteriorChart PolarCoverGeometry RegularEndGraph

variable (c : ℝ)

/-- Local `C∞` polar inverses on the annular overlap of the quotient cap,
with their exact reading in the Cartesian interior chart. -/
theorem exists_smooth_cartesian_overlap {z : ℝ × ℝ}
    (hz0 : 0 < z.1) (hzc : z.1 < c) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (WithLp 2 (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ {y | 0 < y.1 ∧ y.1 < c} ∧
      (∀ y, e y = polarMap y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e.target ⊆ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c ∧
      (∀ y, y ∈ e.source →
        ∃ (hy0 : 0 ≤ y.1) (hyc : y.1 < c),
          (interiorChart c
            (polarInteriorPoint c y.1 hy0 hyc
              (y.2 : AddCircle (2 * Real.pi)))).1 = e y) := by
  obtain ⟨e, hz, hs, he, hf, hi⟩ :=
    exists_smooth_local_inverse_annulus hz0 hzc
  refine ⟨e, hz, hs, he, hf, hi, ?_, ?_⟩
  · intro x hx
    have hy := hs (e.map_target hx)
    have hxy := e.right_inv hx
    rw [he] at hxy
    change x ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c
    rw [Metric.mem_ball, dist_zero_right, ← hxy]
    simpa only [polarMap, norm_polarBase _ _ hy.1] using hy.2
  · intro y hy
    have hband := hs hy
    refine ⟨le_of_lt hband.1, hband.2, ?_⟩
    rw [interiorChart_polarMap]
    exact (he y).symm

end SteklovLean.FlatCapSmoothOverlap

/-- info: 'SteklovLean.FlatCapSmoothOverlap.exists_smooth_cartesian_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapSmoothOverlap.exists_smooth_cartesian_overlap
