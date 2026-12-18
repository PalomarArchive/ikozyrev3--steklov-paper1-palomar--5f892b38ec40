module

public import SteklovLean.HalfSpaceDirichletOddExtension

@[expose] public section

/-!
# Odd Dirichlet extension on L2 classes

The parity-correct pointwise odd jet extension is promoted to a bounded
linear operator on ambient L2 equivalence classes.  This supplies the
operator-norm control needed after boundary normalization.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace SteklovLean.HalfSpaceDirichletOddLpExtensionOperator

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceDirichletOddExtension

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)

private theorem normalRescale_one_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (normalRescale 1) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional
    (normalRescale 1)).measurable, ?_⟩
  rw [map_normalRescale_volume (by norm_num)]
  exact Measure.smul_absolutelyContinuous

/-- Odd reflection respects ambient almost-everywhere equality. -/
theorem oddJetExtension_congr_ae (order : ℕ) {f g : CoordinatePlane → ℝ}
    (hfg : f =ᵐ[volume] g) :
    oddJetExtension order f =ᵐ[volume] oddJetExtension order g := by
  have hr := Measure.QuasiMeasurePreserving.ae_eq_comp normalRescale_one_quasiMeasurePreserving hfg
  filter_upwards [hfg, hr] with x hx hxr
  by_cases hxu : 0 ≤ x 0
  · simp only [oddJetExtension, hxu, ite_true]
    exact hx
  · simp only [oddJetExtension, oddLowerJet, hxu, ite_false]
    exact congrArg (oddCoefficient order * ·) hxr

private theorem oddJetExtension_add (order : ℕ)
    (f g : CoordinatePlane → ℝ) :
    oddJetExtension order (f + g) =
      oddJetExtension order f + oddJetExtension order g := by
  funext x
  by_cases hxu : 0 ≤ x 0
  · simp [oddJetExtension, hxu]
  · simp [oddJetExtension, oddLowerJet, hxu]
    ring

private theorem oddJetExtension_smul (order : ℕ) (c : ℝ)
    (f : CoordinatePlane → ℝ) :
    oddJetExtension order (c • f) = c • oddJetExtension order f := by
  funext x
  by_cases hxu : 0 ≤ x 0
  · simp [oddJetExtension, hxu]
  · simp [oddJetExtension, oddLowerJet, hxu]
    ring

/-- The odd extension of an ambient L2 representative remains ambient L2. -/
theorem oddMemLp (order : ℕ) (f : PlaneL2) :
    MemLp (oddJetExtension order (f : CoordinatePlane → ℝ)) 2 volume :=
  memLp_oddJetExtension order (Lp.memLp f |>.restrict upperHalfPlane)

/-- Odd reflection as a linear map on L2 equivalence classes. -/
def oddLpLinear (order : ℕ) : PlaneL2 →ₗ[ℝ] PlaneL2 where
  toFun f := (oddMemLp order f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add (oddMemLp order f) (oddMemLp order g)]
    apply MemLp.toLp_congr
    exact (oddJetExtension_congr_ae order (Lp.coeFn_add f g)).trans
      (.of_eq (oddJetExtension_add order (f : CoordinatePlane → ℝ) g))
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (oddMemLp order f)]
    apply MemLp.toLp_congr
    exact (oddJetExtension_congr_ae order (Lp.coeFn_smul c f)).trans
      (.of_eq (oddJetExtension_smul order c (f : CoordinatePlane → ℝ)))

/-- The ambient L2 operator norm is bounded by the uniform reflection
constant `2`. -/
theorem norm_oddLpLinear_le (order : ℕ) (f : PlaneL2) :
    ‖oddLpLinear order f‖ ≤ 2 * ‖f‖ := by
  change ‖(oddMemLp order f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_oddJetExtension_le order
    (Lp.memLp f |>.restrict upperHalfPlane)
  have hmono : 2 * eLpNorm (f : CoordinatePlane → ℝ) 2
      (volume.restrict upperHalfPlane) ≤ 2 * eLpNorm f 2 volume :=
    mul_le_mul_of_nonneg_left (eLpNorm_mono_measure (f : CoordinatePlane → ℝ)
      Measure.restrict_le_self) bot_le
  calc
    (eLpNorm (oddJetExtension order (f : CoordinatePlane → ℝ)) 2 volume).toReal ≤
        (2 * eLpNorm (f : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane)).toReal := by
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num)
          ((Lp.memLp f |>.restrict upperHalfPlane).eLpNorm_ne_top)) h
    _ ≤ (2 * eLpNorm (f : CoordinatePlane → ℝ) 2 volume).toReal := by
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top f)) hmono
    _ = 2 * (eLpNorm (f : CoordinatePlane → ℝ) 2 volume).toReal := by
      simp

/-- The bounded odd extension operator on ambient L2. -/
def oddLp (order : ℕ) : PlaneL2 →L[ℝ] PlaneL2 :=
  (oddLpLinear order).mkContinuous 2 (norm_oddLpLinear_le order)

/-- The operator retains the literal parity-correct representative. -/
theorem oddLp_coe_ae (order : ℕ) (f : PlaneL2) :
    (oddLp order f : CoordinatePlane → ℝ) =ᵐ[volume]
      oddJetExtension order (f : CoordinatePlane → ℝ) :=
  (oddMemLp order f).coeFn_toLp

/-- The sharper norm estimate only charges the physical upper half-plane. -/
theorem norm_oddLp_le_upper (order : ℕ) (f : PlaneL2) :
    ‖oddLp order f‖ ≤ 2 *
      (eLpNorm (f : CoordinatePlane → ℝ) 2
        (volume.restrict upperHalfPlane)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (oddLp_coe_ae order f)]
  have h := eLpNorm_oddJetExtension_le order
    (Lp.memLp f |>.restrict upperHalfPlane)
  calc
    (eLpNorm (oddJetExtension order (f : CoordinatePlane → ℝ)) 2 volume).toReal ≤
        (2 * eLpNorm (f : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane)).toReal := by
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num)
          ((Lp.memLp f |>.restrict upperHalfPlane).eLpNorm_ne_top)) h
    _ = _ := by simp

end SteklovLean.HalfSpaceDirichletOddLpExtensionOperator

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddJetExtension_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddJetExtension_congr_ae

/-- info: 'SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddLp

/-- info: 'SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddLp_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.oddLp_coe_ae

/-- info: 'SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.norm_oddLp_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddLpExtensionOperator.norm_oddLp_le_upper

end AxiomCheck
