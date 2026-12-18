module

public import SteklovLean.RegularEndSectionLength

@[expose] public section

/-! # The same original section in the area cylinder and length parametrization
The old area cylinder and the complete section circle describe exactly the
same points of the original end. This is proved from the original framed
immersion and the injective planar coordinates of that end.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace NNReal ENNReal
namespace SteklovLean.RegularEndSectionCylinder
open ImmersionCoordinates RegularEndCompactCore RegularEndClosedTail
open RegularEndFramedConstruction RegularEndPhysicalArea RegularEndCoordinateGrowth
open RegularEndGraph RegularEndSectionCurve RegularEndSectionCircle RegularEndSectionLength
open HuberOssermanGraphCarrier HuberOssermanBridge

private theorem exteriorBaseCylinderMap_real_angle {R : ℝ} (hR : 0 < R)
    (t : Set.Ioi (Real.log R)) (θ : ℝ) :
    (exteriorBaseCylinderMap hR (t, (θ : AddCircle (2 * Real.pi))) : WithLp 2 (ℝ × ℝ)) =
      polarBase (Real.exp t.1) θ := by
  simp [exteriorBaseCylinderMap, cylinderPoleCoordCircle_coe, cylinderPoleCoord,
    polarBase, polarCoord_symm_apply, Complex.exp_re, Complex.exp_im]

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The original end's planar projection distinguishes all of its actual points. -/
theorem frameBase_injOn_endSet (D : ExteriorRegularGraphEnd F) :
    Set.InjOn (frameBase D) D.endSet := by
  intro p hp q hq heq
  let x := D.chart.symm ⟨p, hp⟩
  let y := D.chart.symm ⟨q, hq⟩
  have hx : (D.chart x : M) = p := by simp [x]
  have hy : (D.chart y : M) = q := by simp [y]
  rw [← hx, ← hy, frameBase_chart, frameBase_chart] at heq
  have hxy : x = y := Subtype.ext heq
  rw [← hx, ← hy, hxy]

/-- The original framed planar coordinates of the old area-cylinder point. -/
theorem frameBase_cylinderPoint (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (p : positiveExteriorCylinderDomain (framedDatum D hRS).R) :
    frameBase D (cylinderPoint D hRS p) =
      (exteriorBaseCylinderMap (framedDatum D hRS).hR p.1 : WithLp 2 (ℝ × ℝ)) := by
  let Q := framedDatum D hRS
  have h := Q.identification.toSmooth.toImmersed.immersion_chart I Q.hf.continuous p
  change D.frame (F.toFun (cylinderPoint D hRS p)) = exteriorGraphCylinderAmbient3 Q.hR Q.f p.1 at h
  unfold frameBase
  rw [h]
  rfl

theorem originalRadius_lt_exp (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) :
    D.R < Real.exp t.1 := by
  exact hRS.trans ((framedDatum_radius D hRS).symm.trans_lt
    ((Real.log_lt_iff_lt_exp (framedDatum D hRS).hR).mp t.2))

/-- A literal angular slice of the old cylinder used by physical area Green. -/
def cylinderSlice (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1)
    (θ : AddCircle (2 * Real.pi)) : M := cylinderPoint D hRS ⟨(t, θ), ht⟩

/-- The area slice is exactly the original complete section parametrization. -/
theorem cylinderSlice_eq_sectionCircle (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1) :
    cylinderSlice D hRS t ht =
      sectionCircle D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht) := by
  funext θ
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  apply frameBase_injOn_endSet D (cylinderPoint_mem_radiusTail D hRS _).1
    (sectionCircle_mem_radiusSection D _ _ _).1
  rw [sectionCircle_coe, circlePoint, frameBase_chart]
  rw [frameBase_cylinderPoint]
  exact exteriorBaseCylinderMap_real_angle (framedDatum D hRS).hR t θ

variable [IsManifold I 2 M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrability of the original cut integral is read on the very same area-cylinder slice. -/
theorem integrable_lengthMeasure_cylinderSlice_iff (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1) (f : M → V) :
    Integrable f (lengthMeasure D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht)) ↔
      Integrable (fun θ ↦
        speedCircle D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht) θ •
          f (cylinderSlice D hRS t ht θ)) := by
  rw [integrable_lengthMeasure_iff, cylinderSlice_eq_sectionCircle]

/-- Exact physical cut integration in the old area cylinder, including the angular 2π factor. -/
theorem integral_lengthMeasure_cylinderSlice (D : ExteriorRegularGraphEnd F) {S : ℝ}
    (hRS : D.R < S) (t : Set.Ioi (Real.log (framedDatum D hRS).R)) (ht : 0 < t.1) (f : M → V) :
    (∫ p, f p ∂lengthMeasure D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht)) =
      (2 * Real.pi) • ∫ θ,
        speedCircle D (originalRadius_lt_exp D hRS t) (Real.one_lt_exp_iff.mpr ht) θ •
          f (cylinderSlice D hRS t ht θ) ∂AddCircle.haarAddCircle := by
  rw [integral_lengthMeasure_haar, cylinderSlice_eq_sectionCircle]

end SteklovLean.RegularEndSectionCylinder

/-- info: 'SteklovLean.RegularEndSectionCylinder.frameBase_injOn_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.frameBase_injOn_endSet

/-- info: 'SteklovLean.RegularEndSectionCylinder.frameBase_cylinderPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.frameBase_cylinderPoint

/-- info: 'SteklovLean.RegularEndSectionCylinder.originalRadius_lt_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.originalRadius_lt_exp

/-- info: 'SteklovLean.RegularEndSectionCylinder.cylinderSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.cylinderSlice

/-- info: 'SteklovLean.RegularEndSectionCylinder.cylinderSlice_eq_sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.cylinderSlice_eq_sectionCircle

/-- info: 'SteklovLean.RegularEndSectionCylinder.integrable_lengthMeasure_cylinderSlice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.integrable_lengthMeasure_cylinderSlice_iff

/-- info: 'SteklovLean.RegularEndSectionCylinder.integral_lengthMeasure_cylinderSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionCylinder.integral_lengthMeasure_cylinderSlice
