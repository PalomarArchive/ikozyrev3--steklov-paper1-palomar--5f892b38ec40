module

public import SteklovLean.HalfSpaceGreenMultiplier

@[expose] public section

/-!
# One-sided smooth multipliers for half-plane Green data

A coefficient which is `C²` only on the closed upper half-plane still has an
exact second-order Leibniz jet there.  This is the multiplier needed for a
physical partition of unity in a boundary chart: no arbitrary continuation
of that partition through the boundary is involved.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWithinGreenMultiplier

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceC1FluxGreen HalfSpaceGreenMultiplier HalfSpaceSmoothGreenWitness

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
  (G : UpperGreenW22Data f g h)
  {a φ : CoordinatePlane → ℝ}

/-- First slots in the one-sided Leibniz jet. -/
def mulFirstWithin (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ) : Fin 2 → CoordinatePlane → ℝ :=
  fun i x ↦ a x * g i x + withinPartial a i x * f x

/-- Ordered second slots in the one-sided Leibniz jet. -/
def mulSecondWithin (a f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j x ↦ a x * h i j x + withinPartial a j x * g i x +
    withinPartial a i x * g j x + withinPartial (withinPartial a i) j x * f x

/-- Boundary first slots of the one-sided product jet. -/
def mulFirstTraceWithin (a : CoordinatePlane → ℝ) (b : ℝ → ℝ)
    (c : Fin 2 → ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  fun i t ↦ a (boundaryPoint t) * c i t +
    withinPartial a i (boundaryPoint t) * b t

/-- A first within derivative of a `C²` coefficient is `C¹` on the same
closed half-plane. -/
theorem contDiffOn_withinPartial (ha : ContDiffOn ℝ 2 a upperHalfPlane)
    (i : Fin 2) : ContDiffOn ℝ 1 (withinPartial a i) upperHalfPlane := by
  exact (ha.fderivWithin uniqueDiffOn_upper (by norm_num)).clm_apply contDiffOn_const

/-- The tangential within derivative on the seam is the ordinary derivative
of the literal boundary restriction. -/
theorem hasDerivAt_boundary_slice (ha : ContDiffOn ℝ 1 a upperHalfPlane) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a (boundaryPoint s))
      (withinPartial a 1 (boundaryPoint t)) t := by
  rw [show boundaryPoint = fun s : ℝ ↦ cle.symm (0, s) from
    funext fun s ↦ (cle_symm_zero_snd s).symm]
  have hx : cle.symm (0, t) ∈ upperHalfPlane := by
    change 0 ≤ (cle.symm (0, t)) 0
    simp
  have hin : HasFDerivWithinAt (fun s : ℝ ↦ cle.symm (0, s))
      (ContinuousLinearMap.toSpanSingleton ℝ (coordinateAxis 1)) univ t :=
    (hasDerivAt_lineSlice_snd 0 t).hasFDerivAt.hasFDerivWithinAt
  have hd := ((ha.differentiableOn one_ne_zero _ hx).hasFDerivWithinAt).comp t
    hin
    (fun s _ ↦ by change 0 ≤ (cle.symm (0, s)) 0; simp)
  have hd' : HasFDerivAt (a ∘ fun s : ℝ ↦ cle.symm (0, s))
      ((fderivWithin ℝ a upperHalfPlane (cle.symm (0, t))).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (coordinateAxis 1))) t := by
    simpa only [HasFDerivWithinAt, HasFDerivAt, nhdsWithin_univ] using hd
  simpa only [withinPartial, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] using hd'.hasDerivAt

/-- The value-row product Green formula, with the ordinary derivative only
on the globally smooth test and the genuine within derivative on the
coefficient. -/
theorem value_row_green_within (ha : ContDiffOn ℝ 1 a upperHalfPlane)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    (∫ x, a x * f x * fderiv ℝ φ x (coordinateAxis i)
      ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then
          ∫ t, a (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t)
        else 0) -
        ∫ x, (a x * g i x + withinPartial a i x * f x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
  have H := value_row_green G ha (hφ.of_le (by norm_num)).contDiffOn hφc i
  have hdφ : (fun x ↦ withinPartial φ i x) =ᵐ[volume.restrict upperHalfPlane]
      fun x ↦ fderiv ℝ φ x (coordinateAxis i) := by
    apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
    intro x hx
    exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
      ((hφ.differentiable (by simp)).differentiableAt.fderivWithin
        (uniqueDiffOn_upper x hx))
  convert H using 1 <;> apply integral_congr_ae
  filter_upwards [hdφ] with x hx
  rw [hx]

/-- A `C²` coefficient turns a half-plane Green carrier into its exact
one-sided second-order Leibniz carrier.  The resulting `L²` facts are kept
as explicit premises. -/
def UpperGreenW22Data.mulWithin
    (ha : ContDiffOn ℝ 2 a upperHalfPlane)
    (hv : MemLp (mulValue a f) 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (mulFirstWithin a f g i) 2
      (volume.restrict upperHalfPlane))
    (hh : ∀ i j, MemLp (mulSecondWithin a f g h i j) 2
      (volume.restrict upperHalfPlane))
    (hb : MemLp (mulValueTrace a G.valueTrace) 2 volume)
    (hc : ∀ i, MemLp (mulFirstTraceWithin a G.valueTrace G.firstTrace i) 2 volume) :
    UpperGreenW22Data (mulValue a f) (mulFirstWithin a f g)
      (mulSecondWithin a f g h) where
  valueTrace := mulValueTrace a G.valueTrace
  firstTrace := mulFirstTraceWithin a G.valueTrace G.firstTrace
  value_memLp := hv
  first_memLp := hg
  second_memLp := hh
  valueTrace_memLp := hb
  firstTrace_memLp := hc
  firstGreen := by
    intro i φ hφ hφc
    simpa only [mulValue, mulFirstWithin, mulValueTrace, boundaryPairing] using
      value_row_green_within G (ha.of_le (by norm_num)) hφ hφc i
  secondGreen := by
    intro i j φ hφ hφc
    let da : CoordinatePlane → ℝ := withinPartial a i
    have hda : ContDiffOn ℝ 1 da upperHalfPlane :=
      contDiffOn_withinPartial ha i
    have H1 := row_green G (ha.of_le (by norm_num))
      (hφ.of_le (by norm_num)).contDiffOn hφc i j
    have H2 := value_row_green G hda
      (hφ.of_le (by norm_num)).contDiffOn hφc j
    have I1 := row_pairings G (ha.of_le (by norm_num))
      (hφ.of_le (by norm_num)).contDiffOn hφc i j
    have I2 := value_row_pairings G hda
      (hφ.of_le (by norm_num)).contDiffOn hφc j
    have within_test : (fun x ↦ withinPartial φ j x) =ᵐ[volume.restrict upperHalfPlane]
        fun x ↦ fderiv ℝ φ x (coordinateAxis j) := by
      apply ae_restrict_of_forall_mem measurableSet_upperHalfPlane
      intro x hx
      exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis j))
        ((hφ.differentiable (by simp)).differentiableAt.fderivWithin
          (uniqueDiffOn_upper x hx))
    have I1L : Integrable
        (fun x ↦ a x * g i x * fderiv ℝ φ x (coordinateAxis j))
        (volume.restrict upperHalfPlane) :=
      I1.1.congr (within_test.mono fun x hx ↦
        congrArg (fun z ↦ a x * g i x * z) hx)
    have I2L : Integrable
        (fun x ↦ da x * f x * fderiv ℝ φ x (coordinateAxis j))
        (volume.restrict upperHalfPlane) :=
      I2.1.congr (within_test.mono fun x hx ↦
        congrArg (fun z ↦ da x * f x * z) hx)
    have hH1left :
        (∫ x, a x * g i x * withinPartial φ j x
          ∂(volume.restrict upperHalfPlane)) =
        ∫ x, a x * g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) := by
      apply integral_congr_ae
      exact within_test.mono fun x hx ↦ congrArg (fun z ↦ a x * g i x * z) hx
    have hH2left :
        (∫ x, da x * f x * withinPartial φ j x
          ∂(volume.restrict upperHalfPlane)) =
        ∫ x, da x * f x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) := by
      apply integral_congr_ae
      exact within_test.mono fun x hx ↦ congrArg (fun z ↦ da x * f x * z) hx
    rw [hH1left] at H1
    rw [hH2left] at H2
    have I1R : Integrable
        (fun x ↦ (a x * h i j x + withinPartial a j x * g i x) * φ x)
        (volume.restrict upperHalfPlane) := by
      exact (I1.2.1.add I1.2.2.1).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        ring)
    have I2R : Integrable
        (fun x ↦ (da x * g j x + withinPartial da j x * f x) * φ x)
        (volume.restrict upperHalfPlane) := by
      exact (I2.2.1.add I2.2.2.1).congr (.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        ring)
    have hleft :
        (∫ x, mulFirstWithin a f g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)) =
        (∫ x, a x * g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)) +
        ∫ x, da x * f x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_add I1L I2L]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [mulFirstWithin, da]; ring
    have hboundary :
        (∫ t, mulFirstTraceWithin a G.valueTrace G.firstTrace i t * φ (boundaryPoint t)) =
        (∫ t, a (boundaryPoint t) * G.firstTrace i t * φ (boundaryPoint t)) +
        ∫ t, da (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t) := by
      rw [← integral_add I1.2.2.2 I2.2.2.2]
      apply integral_congr_ae
      exact .of_forall fun t ↦ by simp only [mulFirstTraceWithin, da]; ring
    have hright :
        (∫ x, mulSecondWithin a f g h i j x * φ x
          ∂(volume.restrict upperHalfPlane)) =
        (∫ x, (a x * h i j x + withinPartial a j x * g i x) * φ x
          ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (da x * g j x + withinPartial da j x * f x) * φ x
          ∂(volume.restrict upperHalfPlane) := by
      rw [← integral_add I1R I2R]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [mulSecondWithin, da]; ring
    have hif :
        (if j = 0 then
            ∫ t, mulFirstTraceWithin a G.valueTrace G.firstTrace i t * φ (boundaryPoint t)
          else 0) =
        (if j = 0 then
            ∫ t, a (boundaryPoint t) * G.firstTrace i t * φ (boundaryPoint t)
          else 0) +
        (if j = 0 then
            ∫ t, da (boundaryPoint t) * G.valueTrace t * φ (boundaryPoint t)
          else 0) := by
      by_cases hj : j = 0 <;> simp only [hj, if_true, if_false, hboundary, add_zero]
    simp only [boundaryPairing]
    rw [hleft, hright, hif]
    linarith only [H1, H2]

/-- Compact support and one-sided `C²` regularity automatically discharge
all `L²` premises of `mulWithin`. -/
def UpperGreenW22Data.mulWithinCompact
    (ha : ContDiffOn ℝ 2 a upperHalfPlane) (hac : HasCompactSupport a) :
    UpperGreenW22Data (mulValue a f) (mulFirstWithin a f g)
      (mulSecondWithin a f g h) := by
  have hda (i : Fin 2) : ContDiffOn ℝ 1 (withinPartial a i) upperHalfPlane :=
    contDiffOn_withinPartial ha i
  have hdda (i j : Fin 2) : ContinuousOn
      (withinPartial (withinPartial a i) j) upperHalfPlane :=
    (continuousOn_withinPartial (hda i) j)
  have ha0 : MemLp a ∞ (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper ha.continuousOn hac ∞
  have ha1 (i : Fin 2) : MemLp (withinPartial a i) ∞
      (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper (hda i).continuousOn
      (hasCompactSupport_withinPartial hac i) ∞
  have ha2 (i j : Fin 2) : MemLp (withinPartial (withinPartial a i) j) ∞
      (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper (hdda i j)
      (hasCompactSupport_withinPartial (hasCompactSupport_withinPartial hac i) j) ∞
  have hb0 : MemLp (fun t ↦ a (boundaryPoint t)) ∞ volume :=
    memLp_boundary ha.continuousOn hac ∞
  have hb1 (i : Fin 2) : MemLp
      (fun t ↦ withinPartial a i (boundaryPoint t)) ∞ volume :=
    memLp_boundary (hda i).continuousOn (hasCompactSupport_withinPartial hac i) ∞
  have mul_mem {q b : CoordinatePlane → ℝ}
      (hq : MemLp q 2 (volume.restrict upperHalfPlane))
      (hb : MemLp b ∞ (volume.restrict upperHalfPlane)) :
      MemLp (fun x ↦ b x * q x) 2 (volume.restrict upperHalfPlane) := by
    simpa only [mul_comm] using hq.mul' (r := 2) hb
  have mul_mem_boundary {q b : ℝ → ℝ} (hq : MemLp q 2 volume)
      (hb : MemLp b ∞ volume) : MemLp (fun t ↦ b t * q t) 2 volume := by
    simpa only [mul_comm] using hq.mul' (r := 2) hb
  apply UpperGreenW22Data.mulWithin G ha
  · exact mul_mem G.value_memLp ha0
  · intro i
    exact (mul_mem (G.first_memLp i) ha0).add (mul_mem G.value_memLp (ha1 i))
  · intro i j
    exact (((mul_mem (G.second_memLp i j) ha0).add
      (mul_mem (G.first_memLp i) (ha1 j))).add
      (mul_mem (G.first_memLp j) (ha1 i))).add (mul_mem G.value_memLp (ha2 i j))
  · exact mul_mem_boundary G.valueTrace_memLp hb0
  · intro i
    exact (mul_mem_boundary (G.firstTrace_memLp i) hb0).add
      (mul_mem_boundary G.valueTrace_memLp (hb1 i))

end SteklovLean.HalfSpaceWithinGreenMultiplier

/-- info: 'SteklovLean.HalfSpaceWithinGreenMultiplier.UpperGreenW22Data.mulWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinGreenMultiplier.UpperGreenW22Data.mulWithin

/-- info: 'SteklovLean.HalfSpaceWithinGreenMultiplier.UpperGreenW22Data.mulWithinCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinGreenMultiplier.UpperGreenW22Data.mulWithinCompact
