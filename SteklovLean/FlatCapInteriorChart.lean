module

public import SteklovLean.FlatCapDiskTopology

@[expose] public section

/-!
# Euclidean coordinates on the interior of the flat cap

The center point belongs to an open cap interior, and the canonical quotient
homeomorphism identifies that entire interior with an ordinary Euclidean open
ball. This is the topological chart needed before metric and manifold gluing.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace SteklovLean.FlatCapInteriorChart

open FlatCapDiskTopology FlatCapAngularQuotient

variable (c : ℝ) [Fact (0 < c)]

/-- The open interior of the quotient disk, defined by physical Euclidean radius. -/
def capInterior : Set (CapDisk c) :=
  (fun q => (capDiskHomeomorph c q).1) ⁻¹'
    Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c

omit [Fact (0 < c)] in
theorem isOpen_capInterior : IsOpen (capInterior c) :=
  Metric.isOpen_ball.preimage
    (continuous_subtype_val.comp (capDiskHomeomorph c).continuous)

/-- The quotient cap's interior has genuine Cartesian coordinates, including
its center. -/
def interiorChart : capInterior c ≃ₜ
    Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c where
  toFun q := ⟨(capDiskHomeomorph c q.1).1, q.2⟩
  invFun x :=
    ⟨(capDiskHomeomorph c).symm
      ⟨x.1, Metric.ball_subset_closedBall x.2⟩, by
        change ((capDiskHomeomorph c)
          ((capDiskHomeomorph c).symm
            ⟨x.1, Metric.ball_subset_closedBall x.2⟩)).1 ∈
              Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c
        simpa only [Homeomorph.apply_symm_apply] using x.2⟩
  left_inv q := by
    apply Subtype.ext
    exact (capDiskHomeomorph c).symm_apply_apply q.1
  right_inv x := by
    apply Subtype.ext
    change ((capDiskHomeomorph c)
      ((capDiskHomeomorph c).symm
        ⟨x.1, Metric.ball_subset_closedBall x.2⟩)).1 = x.1
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (capDiskHomeomorph c).continuous).comp
      continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (capDiskHomeomorph c).symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)

/-- A polar representative of a point strictly inside the cap disk. -/
def polarInteriorPoint (r : ℝ) (hr0 : 0 ≤ r) (hrc : r < c)
    (θ : AddCircle (2 * Real.pi)) : capInterior c := by
  let p : PolarAnnulus c := (⟨r, ⟨hr0, le_of_lt hrc⟩⟩, θ)
  refine ⟨Quotient.mk (Setoid.ker (polarDiskMap c)) p, ?_⟩
  change (capDiskHomeomorph c
    (Quotient.mk (Setoid.ker (polarDiskMap c)) p)).1 ∈
      Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c
  rw [capDiskHomeomorph_mk]
  change polarCircle r θ ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) c
  simpa only [Metric.mem_ball, dist_zero_right,
    polarCircle_norm_nonnegative hr0 θ] using hrc

omit [Fact (0 < c)] in
@[simp] theorem interiorChart_polar (r : ℝ) (hr0 : 0 ≤ r)
    (hrc : r < c) (θ : AddCircle (2 * Real.pi)) :
    (interiorChart c (polarInteriorPoint c r hr0 hrc θ)).1 = polarCircle r θ := by
  simp [interiorChart, polarInteriorPoint, polarDiskMap, polarCylinderMap]

omit [Fact (0 < c)] in
/-- On the real angular cover, the new Cartesian chart agrees exactly with
the ordinary smooth polar map used in the flat metric calculation. -/
theorem interiorChart_polarMap (r : ℝ) (hr0 : 0 ≤ r)
    (hrc : r < c) (θ : ℝ) :
    (interiorChart c
      (polarInteriorPoint c r hr0 hrc (θ : AddCircle (2 * Real.pi)))).1 =
        PolarCoverGeometry.polarMap (r, θ) := by
  rw [interiorChart_polar, polarCircle_coe]
  rfl

/-- The collapsed center belongs to the open Cartesian chart. -/
def centerPoint : capInterior c :=
  polarInteriorPoint c 0 le_rfl (Fact.out) 0

@[simp] theorem interiorChart_center :
    (interiorChart c (centerPoint c)).1 = 0 := by
  simp [centerPoint, polarCircle_zero]

end SteklovLean.FlatCapInteriorChart

/-- info: 'SteklovLean.FlatCapInteriorChart.isOpen_capInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapInteriorChart.isOpen_capInterior

/-- info: 'SteklovLean.FlatCapInteriorChart.interiorChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapInteriorChart.interiorChart

/-- info: 'SteklovLean.FlatCapInteriorChart.interiorChart_polarMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapInteriorChart.interiorChart_polarMap
