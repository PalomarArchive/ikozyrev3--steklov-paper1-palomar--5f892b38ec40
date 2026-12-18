module

public import SteklovLean.PlaneDifferenceSegment
public import SteklovLean.HalfSpaceDifferenceDerivative

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceDifferenceSegment
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference HalfSpaceTangentialTranslation

/-- Every point of the tangential line stays in the closed half-plane. -/
theorem line_mem {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) (s : ℝ) :
    x + s • coordinateAxis 1 ∈ upperHalfPlane := by
  simpa [upperHalfPlane, coordinateAxis] using hx

/-- Signed difference representation uses only C1 within the closed half-plane. -/
theorem representation (u : CoordinatePlane → ℝ) (hu : ContDiffOn ℝ 1 u upperHalfPlane)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) (a : ℝ) (ha : a ≠ 0) :
    difference u a x = ∫ t in (0 : ℝ)..1, withinPartial u 1 (x + (t*a) • coordinateAxis 1) := by
  have hd : Continuous (fun t : ℝ ↦ withinPartial u 1 (x + (t*a) • coordinateAxis 1)) :=
    (continuousOn_withinPartial hu 1).comp_continuous (by fun_prop) (fun t ↦ line_mem hx (t*a))
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + (t*a) • coordinateAxis 1)
      (a • coordinateAxis 1) t := by
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id t).mul_const a).smul_const (coordinateAxis 1)).const_add x
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ ↦ u (x + (t*a) • coordinateAxis 1))
      (a * withinPartial u 1 (x + (t*a) • coordinateAxis 1)) t := by
    simpa only [withinPartial, map_smul, smul_eq_mul, Function.comp_def] using
      ((hu.differentiableOn one_ne_zero _ (line_mem hx (t*a))).hasFDerivWithinAt.comp_hasDerivAt
        t (hp t) (Eventually.of_forall (fun s ↦ line_mem hx (s*a))))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hder t) ((hd.const_mul a).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [one_mul, zero_mul, zero_smul, add_zero] at he
  have hs : tangentShift a x = x + a • coordinateAxis 1 := by
    ext i
    fin_cases i <;> simp [tangentShift, boundaryPoint, coordinateAxis]
  unfold difference
  rw [hs]
  apply (div_eq_iff ha).mpr
  nlinarith [he]

/-- The pointwise segment bound has no inverse power of the step. -/
theorem pointwise_sq (u : CoordinatePlane → ℝ) (hu : ContDiffOn ℝ 1 u upperHalfPlane)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) (a : ℝ) :
    (difference u a x)^2 ≤ ∫ t in (0 : ℝ)..1,
      (withinPartial u 1 (x + (t*a) • coordinateAxis 1))^2 := by
  by_cases ha : a = 0
  · subst a
    simp only [difference, div_zero, zero_pow (by decide : 2 ≠ 0)]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ sq_nonneg _)
  · rw [representation u hu hx a ha]
    exact PlaneDifferenceSegment.average_sq _
      ((continuousOn_withinPartial hu 1).comp_continuous (by fun_prop) (fun t ↦ line_mem hx (t*a)))

/-- Uniform squared L2 bound for actual tangential differences. Only the
first derivative within the closed half-plane is required in L2. -/
theorem integral_sq (u : CoordinatePlane → ℝ) (hu : ContDiffOn ℝ 1 u upperHalfPlane)
    (hD : MemLp (withinPartial u 1) 2 (volume.restrict upperHalfPlane)) (a : ℝ) :
    Integrable (fun x ↦ (difference u a x)^2) (volume.restrict upperHalfPlane) ∧
    (∫ x in upperHalfPlane, (difference u a x)^2) ≤
      ∫ x in upperHalfPlane, (withinPartial u 1 x)^2 := by
  let μ : Measure CoordinatePlane := volume.restrict upperHalfPlane
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℝ × CoordinatePlane → ℝ := fun z ↦
    (withinPartial u 1 (z.2 + (z.1*a) • coordinateAxis 1))^2
  have hs (t : ℝ) (x : CoordinatePlane) :
      x + (t*a) • coordinateAxis 1 = tangentShift (t*a) x := by
    ext i
    fin_cases i <;> simp [tangentShift, boundaryPoint, coordinateAxis]
  have hFc : ContinuousOn F ((univ : Set ℝ) ×ˢ upperHalfPlane) :=
    ((continuousOn_withinPartial hu 1).comp (by fun_prop)
      (fun z hz ↦ line_mem hz.2 (z.1*a))).pow 2
  have hFm : AEStronglyMeasurable F (ν.prod μ) := by
    have hm := hFc.aestronglyMeasurable (MeasurableSet.univ.prod isClosed_upper.measurableSet)
      (μ := ν.prod (volume : Measure CoordinatePlane))
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hm
    exact hm
  have hslice (t : ℝ) : Integrable (fun x ↦ F (t,x)) μ := by
    simpa only [F, hs, Function.comp_def, μ] using
      (hD.comp_measurePreserving (tangentShift_upper_measurePreserving (t*a))).integrable_sq
  have he (t : ℝ) : (∫ x, F (t,x) ∂μ) = ∫ x, (withinPartial u 1 x)^2 ∂μ := by
    simpa only [F, hs] using (tangentShift_upper_measurePreserving (t*a)).integral_comp
      (Homeomorph.addRight (boundaryPoint (t*a))).toMeasurableEquiv.measurableEmbedding
      (fun x ↦ (withinPartial u 1 x)^2)
  have hprod : Integrable F (ν.prod μ) := by
    apply (integrable_prod_iff hFm).mpr
    refine ⟨Eventually.of_forall hslice, ?_⟩
    have hn : (fun t ↦ ∫ x, ‖F (t,x)‖ ∂μ) =
        fun _ : ℝ ↦ ∫ x, (withinPartial u 1 x)^2 ∂μ := by
      funext t
      simpa only [F, Real.norm_eq_abs, abs_sq] using he t
    rw [hn]
    exact integrable_const _
  have hmean := hprod.integral_prod_right
  have hbound : ∀ᵐ x ∂μ, (difference u a x)^2 ≤ ∫ t, F (t,x) ∂ν := by
    filter_upwards [ae_restrict_mem isClosed_upper.measurableSet] with x hx
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      pointwise_sq u hu hx a
  have hq : ContinuousOn (fun x ↦ (difference u a x)^2) upperHalfPlane := by
    have hc : ContinuousOn (fun x ↦ u (tangentShift a x)) upperHalfPlane :=
      hu.continuousOn.comp (continuous_id.add (continuous_const (y := boundaryPoint a))).continuousOn
      (fun x hx ↦ by simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx)
    exact ((hc.sub hu.continuousOn).div_const a).pow 2
  have hqi : Integrable (fun x ↦ (difference u a x)^2) μ :=
    hmean.mono' (hq.aestronglyMeasurable isClosed_upper.measurableSet) (by
      filter_upwards [hbound] with x hx
      simpa only [Real.norm_eq_abs, abs_sq] using hx)
  refine ⟨hqi, (integral_mono_ae hqi hmean hbound).trans_eq ?_⟩
  rw [← integral_integral_swap hprod]
  simp_rw [he]
  norm_num [ν, μ, integral_const, Measure.real]

end SteklovLean.HalfSpaceDifferenceSegment

/-- info: 'SteklovLean.HalfSpaceDifferenceSegment.line_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSegment.line_mem

/-- info: 'SteklovLean.HalfSpaceDifferenceSegment.representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSegment.representation

/-- info: 'SteklovLean.HalfSpaceDifferenceSegment.pointwise_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSegment.pointwise_sq

/-- info: 'SteklovLean.HalfSpaceDifferenceSegment.integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceSegment.integral_sq
