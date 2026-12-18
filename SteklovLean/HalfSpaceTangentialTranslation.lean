module

public import SteklovLean.HalfSpaceBoundaryLimits
public import SteklovLean.BoundaryLinePeriodization

@[expose] public section

/-!
# Translation of actual weak half-space traces

Tangential translation preserves the upper-half measure and all seven interior
L² limits. The translated approximation has the translated boundary limits by
uniqueness. The resulting line translation is an actual L² linear isometry.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceTangentialTranslation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceSmoothGreenWitness
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits BoundaryLinePeriodization

/-- Translation parallel to the actual boundary line. -/
def tangentShift (a : ℝ) : CoordinatePlane → CoordinatePlane := fun x ↦ x + boundaryPoint a

theorem tangentShift_boundary (a t : ℝ) :
    tangentShift a (boundaryPoint t) = boundaryPoint (t + a) := by
  ext i
  fin_cases i <;> simp [tangentShift, boundaryPoint]

theorem tangentShift_measurePreserving (a : ℝ) :
    MeasurePreserving (tangentShift a) (volume : Measure CoordinatePlane) volume :=
  measurePreserving_add_right volume (boundaryPoint a)

theorem tangentShift_upper_measurePreserving (a : ℝ) :
    MeasurePreserving (tangentShift a) (volume.restrict upperHalfPlane)
      (volume.restrict upperHalfPlane) := by
  have he : tangentShift a ⁻¹' upperHalfPlane = upperHalfPlane := by
    ext x
    simp [tangentShift, upperHalfPlane, boundaryPoint]
  simpa only [he] using (tangentShift_measurePreserving a).restrict_preimage measurableSet_upperHalfPlane

/-- Actual line translation, with its norm preserved exactly. -/
def lineShift (a : ℝ) : LineL2 →ₗᵢ[ℝ] LineL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ ↦ t + a) (measurePreserving_add_right volume a)

theorem lineShift_coe_ae (a : ℝ) (v : LineL2) :
    (lineShift a v : ℝ → ℝ) =ᵐ[volume] fun t ↦ (v : ℝ → ℝ) (t + a) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right volume a)

theorem norm_lineShift (a : ℝ) (v : LineL2) : ‖lineShift a v‖ = ‖v‖ :=
  (lineShift a).norm_map v

theorem fderiv_tangentShift {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x v : CoordinatePlane) :
    fderiv ℝ (f ∘ tangentShift a) x v = fderiv ℝ f (tangentShift a x) v := by
  have hd : HasFDerivAt (tangentShift a) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const (boundaryPoint a)
  rw [fderiv_comp x (hf.differentiable (by simp) _) hd.differentiableAt,
    hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

theorem second_fderiv_tangentShift {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x v w : CoordinatePlane) :
    fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ tangentShift a) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) (tangentShift a x) w := by
  have he : (fun y ↦ fderiv ℝ (f ∘ tangentShift a) y v) =
      (fun y ↦ fderiv ℝ f y v) ∘ tangentShift a :=
    funext fun y ↦ fderiv_tangentShift hf a y v
  rw [he]
  exact fderiv_tangentShift (EuclideanClosable.contDiff_fderiv_apply hf v) a x w

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Translate the actual smooth approximation and all its interior weak
slots. Every convergence follows from exact preservation of the L² norm. -/
def translateApprox (A : InteriorApprox f g h) (a : ℝ) :
    InteriorApprox (f ∘ tangentShift a) (fun i ↦ g i ∘ tangentShift a)
      (fun i j ↦ h i j ∘ tangentShift a) where
  seq k := A.seq k ∘ tangentShift a
  seq_contDiff k := (A.seq_contDiff k).comp (contDiff_id.add contDiff_const)
  seq_hasCompactSupport k :=
    (A.seq_hasCompactSupport k).comp_homeomorph (Homeomorph.addRight (boundaryPoint a))
  value_memLp := A.value_memLp.comp_measurePreserving (tangentShift_upper_measurePreserving a)
  first_memLp i := (A.first_memLp i).comp_measurePreserving (tangentShift_upper_measurePreserving a)
  second_memLp i j := (A.second_memLp i j).comp_measurePreserving (tangentShift_upper_measurePreserving a)
  tendsto_value := by
    refine A.tendsto_value.congr fun k ↦ ?_
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      ((A.seq_contDiff k).continuous.aestronglyMeasurable.sub A.value_memLp.aestronglyMeasurable)
      (tangentShift_upper_measurePreserving a)).symm
  tendsto_first i := by
    refine (A.tendsto_first i).congr fun k ↦ ?_
    apply congrArg ENNReal.toReal
    simp only [fderiv_tangentShift (A.seq_contDiff k)]
    exact (eLpNorm_comp_measurePreserving
      ((EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff k) (coordinateAxis i)).continuous.aestronglyMeasurable.sub
        (A.first_memLp i).aestronglyMeasurable) (tangentShift_upper_measurePreserving a)).symm
  tendsto_second i j := by
    refine (A.tendsto_second i j).congr fun k ↦ ?_
    apply congrArg ENNReal.toReal
    simp only [second_fderiv_tangentShift (A.seq_contDiff k)]
    exact (eLpNorm_comp_measurePreserving
      ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff k) (coordinateAxis i))
        (coordinateAxis j)).continuous.aestronglyMeasurable.sub
          (A.second_memLp i j).aestronglyMeasurable) (tangentShift_upper_measurePreserving a)).symm

private theorem boundary_limit_unique {u : ℕ → ℝ → ℝ} {b c : ℝ → ℝ}
    (hu : ∀ k, MemLp (u k) 2 volume) (hb : MemLp b 2 volume) (hc : MemLp c 2 volume)
    (hbu : Tendsto (fun k ↦ (eLpNorm (fun t ↦ u k t - b t) 2 volume).toReal) atTop (𝓝 0))
    (hcu : Tendsto (fun k ↦ (eLpNorm (fun t ↦ u k t - c t) 2 volume).toReal) atTop (𝓝 0)) :
    b =ᵐ[volume] c := by
  have conv {v : ℝ → ℝ} (hv : MemLp v 2 volume)
      (H : Tendsto (fun k ↦ (eLpNorm (fun t ↦ u k t - v t) 2 volume).toReal) atTop (𝓝 0)) :
      Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← MemLp.toLp_sub, Lp.norm_toLp]
    exact H
  have he := tendsto_nhds_unique (conv hb hbu) (conv hc hcu)
  exact hb.coeFn_toLp.symm.trans ((Filter.EventuallyEq.of_eq (congrArg (fun v : LineL2 ↦ (v : ℝ → ℝ)) he)).trans
    hc.coeFn_toLp)

/-- The derived value trace commutes with genuine tangential translation. -/
theorem valueTrace_translate_ae (A : InteriorApprox f g h) (a : ℝ) :
    valueTrace (translateApprox A a) =ᵐ[volume] fun t ↦ valueTrace A (t + a) := by
  have ha := (exists_valueTrace A).choose_spec
  have hb := (exists_valueTrace (translateApprox A a)).choose_spec
  apply boundary_limit_unique
    (fun k ↦ memLp_boundaryComp ((translateApprox A a).seq_contDiff k).continuous
      ((translateApprox A a).seq_hasCompactSupport k)) hb.1
    (ha.1.comp_measurePreserving (measurePreserving_add_right volume a)) hb.2
  refine ha.2.congr fun k ↦ ?_
  apply congrArg ENNReal.toReal
  simp only [translateApprox, Function.comp_apply, tangentShift_boundary]
  exact (eLpNorm_comp_measurePreserving
    ((memLp_boundaryComp (A.seq_contDiff k).continuous (A.seq_hasCompactSupport k)).sub ha.1).aestronglyMeasurable
    (measurePreserving_add_right volume a)).symm

/-- Both first trace limits commute with the same translation. -/
theorem firstTrace_translate_ae (A : InteriorApprox f g h) (a : ℝ) (i : Fin 2) :
    firstTrace (translateApprox A a) i =ᵐ[volume] fun t ↦ firstTrace A i (t + a) := by
  have ha := (exists_firstTrace A i).choose_spec
  have hb := (exists_firstTrace (translateApprox A a) i).choose_spec
  have hu (k : ℕ) := memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply ((translateApprox A a).seq_contDiff k) (coordinateAxis i)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ((translateApprox A a).seq_hasCompactSupport k) (coordinateAxis i))
  apply boundary_limit_unique hu hb.1
    (ha.1.comp_measurePreserving (measurePreserving_add_right volume a)) hb.2
  refine ha.2.congr fun k ↦ ?_
  apply congrArg ENNReal.toReal
  simp only [translateApprox, fderiv_tangentShift (A.seq_contDiff k), tangentShift_boundary]
  exact (eLpNorm_comp_measurePreserving
    ((memLp_boundaryComp
      (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff k) (coordinateAxis i)).continuous
      (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport k) (coordinateAxis i))).sub ha.1).aestronglyMeasurable
    (measurePreserving_add_right volume a)).symm

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.tangentShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentShift

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.tangentShift_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentShift_boundary

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.tangentShift_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentShift_measurePreserving

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.tangentShift_upper_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangentShift_upper_measurePreserving

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.lineShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineShift

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.lineShift_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineShift_coe_ae

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.norm_lineShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_lineShift

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.fderiv_tangentShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_tangentShift

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.second_fderiv_tangentShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_fderiv_tangentShift

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.translateApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translateApprox

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.valueTrace_translate_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueTrace_translate_ae

/-- info: 'SteklovLean.HalfSpaceTangentialTranslation.firstTrace_translate_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstTrace_translate_ae

end SteklovLean.HalfSpaceTangentialTranslation
