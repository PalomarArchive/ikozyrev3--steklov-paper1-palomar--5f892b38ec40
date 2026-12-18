module

public import SteklovLean.RegularEndSectionCircle
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-! # Physical angular length on the actual complete end section
The strictly positive speed of the original immersed section curve descends
to its compact angular circle. Its weighted angular volume is transported
onto the actual complete radius level, with exact Bochner integral formulas.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace NNReal ENNReal
namespace SteklovLean.RegularEndSectionLength
open ImmersionCoordinates RegularEndCompactCore RegularEndSectionCurve RegularEndSectionCircle

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I} [IsManifold I 2 M]

theorem continuous_sectionSpeed (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Continuous (sectionSpeed D hRr hr) := by
  have h := (F.contMDiff_two.comp (contMDiff_circlePoint D hRr hr)).contDiff
  have heq : sectionSpeed D hRr hr = fun θ ↦ ‖deriv (F.toFun ∘ circlePoint D hRr hr) θ‖ :=
    funext (sectionSpeed_eq_norm_deriv D hRr hr)
  rw [heq]
  exact (h.continuous_deriv (by norm_num)).norm

theorem periodic_sectionSpeed (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) :
    Function.Periodic (sectionSpeed D hRr hr) (2 * Real.pi) := by
  intro θ
  rw [sectionSpeed_eq_norm_deriv, sectionSpeed_eq_norm_deriv]
  have heq : (fun t ↦ (F.toFun ∘ circlePoint D hRr hr) (t + 2 * Real.pi)) =
      F.toFun ∘ circlePoint D hRr hr := by
    funext t
    simp only [Function.comp_apply, circlePoint_add_two_pi]
  rw [← deriv_comp_add_const, heq]

/-- The physical speed as a function on the true angular quotient. -/
def speedCircle (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r) :
    AddCircle (2 * Real.pi) → ℝ := (periodic_sectionSpeed D hRr hr).lift

theorem speedCircle_coe (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : ℝ) :
    speedCircle D hRr hr (θ : AddCircle (2 * Real.pi)) = sectionSpeed D hRr hr θ :=
  (periodic_sectionSpeed D hRr hr).lift_coe θ

theorem continuous_speedCircle (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Continuous (speedCircle D hRr hr) := by
  apply continuous_coinduced_dom.mpr
  change Continuous (speedCircle D hRr hr ∘
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
      ℝ → AddCircle (2 * Real.pi)))
  have heq : speedCircle D hRr hr ∘
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)) :
        ℝ → AddCircle (2 * Real.pi)) = sectionSpeed D hRr hr :=
    funext (speedCircle_coe D hRr hr)
  rw [heq]
  exact continuous_sectionSpeed D hRr hr

theorem speedCircle_pos (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (θ : AddCircle (2 * Real.pi)) :
    0 < speedCircle D hRr hr θ := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [speedCircle_coe]
  exact sectionSpeed_pos D hRr hr θ

/-- The induced speed as a nonnegative finite density. -/
def speedNNReal (D : ExteriorRegularGraphEnd F) {r : ℝ} (hRr : D.R < r) (hr : 1 < r)
    (θ : AddCircle (2 * Real.pi)) : ℝ≥0 :=
  ⟨speedCircle D hRr hr θ, (speedCircle_pos D hRr hr θ).le⟩

theorem continuous_speedNNReal (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Continuous (speedNNReal D hRr hr) :=
  (continuous_speedCircle D hRr hr).subtype_mk _

/-- Angular length uses actual angular volume, whose total mass is 2π. -/
def angularLengthMeasure (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Measure (AddCircle (2 * Real.pi)) :=
  volume.withDensity (fun θ ↦ (speedNNReal D hRr hr θ : ℝ≥0∞))

theorem isFiniteMeasure_angularLengthMeasure (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : IsFiniteMeasure (angularLengthMeasure D hRr hr) := by
  have hi : Integrable (speedCircle D hRr hr) :=
    (continuous_speedCircle D hRr hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply isFiniteMeasure_withDensity
  simp_rw [← ENNReal.ofReal_coe_nnreal]
  exact ((hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun θ ↦ (speedCircle_pos D hRr hr θ).le)).mp hi.hasFiniteIntegral).ne

/-- Strictly positive physical speed preserves exactly the angular null sets. -/
theorem ae_angularLengthMeasure_iff (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (P : AddCircle (2 * Real.pi) → Prop) :
    (∀ᵐ θ ∂angularLengthMeasure D hRr hr, P θ) ↔ ∀ᵐ θ ∂volume, P θ := by
  rw [angularLengthMeasure, ae_withDensity_iff
    (continuous_speedNNReal D hRr hr).measurable.coe_nnreal_ennreal]
  have hn (θ) : (speedNNReal D hRr hr θ : ℝ≥0∞) ≠ 0 := by
    have hpos : 0 < speedNNReal D hRr hr θ := speedCircle_pos D hRr hr θ
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt hpos)
  simp only [hn, Ne, not_false_eq_true, true_implies]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit [IsManifold I 2 M] in
theorem measurableEmbedding_sectionCircle (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : MeasurableEmbedding (sectionCircle D hRr hr) :=
  (isClosedEmbedding_sectionCircle D hRr hr).measurableEmbedding

/-- Parametric length on the original whole section, using its actual induced speed. -/
def lengthMeasure (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : Measure M :=
  Measure.map (sectionCircle D hRr hr) (angularLengthMeasure D hRr hr)

omit [BorelSpace M] [T2Space M] in
theorem isFiniteMeasure_lengthMeasure (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : IsFiniteMeasure (lengthMeasure D hRr hr) := by
  let := isFiniteMeasure_angularLengthMeasure D hRr hr
  unfold lengthMeasure
  infer_instance

/-- The constructed length is supported on the exact original radius level. -/
theorem lengthMeasure_compl_radiusSection (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : lengthMeasure D hRr hr (radiusSection D r)ᶜ = 0 := by
  rw [lengthMeasure, (measurableEmbedding_sectionCircle D hRr hr).map_apply]
  have heq : sectionCircle D hRr hr ⁻¹' (radiusSection D r)ᶜ = ∅ := by
    ext θ
    simp only [mem_preimage, mem_compl_iff, sectionCircle_mem_radiusSection,
      not_true_eq_false, mem_empty_iff_false]
  rw [heq, measure_empty]

/-- A full regular section has nonzero physical length measure. -/
theorem lengthMeasure_ne_zero (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) : lengthMeasure D hRr hr ≠ 0 := by
  intro h
  have hz : angularLengthMeasure D hRr hr = 0 :=
    (Measure.map_eq_zero_iff (measurableEmbedding_sectionCircle D hRr hr).measurable.aemeasurable).mp h
  have he : ∀ᵐ θ ∂angularLengthMeasure D hRr hr, False := by simp [hz]
  have hv := (ae_angularLengthMeasure_iff D hRr hr (fun _ ↦ False)).mp he
  have hzero : (volume : Measure (AddCircle (2 * Real.pi))) = 0 := by simpa using hv
  have hu := congrArg (fun μ : Measure (AddCircle (2 * Real.pi)) ↦ μ Set.univ) hzero
  have hp : (ENNReal.ofReal (2 * Real.pi)) ≠ 0 := by positivity
  exact hp (by simpa [AddCircle.volume_eq_smul_haarAddCircle] using hu)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrability is transported exactly, with the original physical speed factor. -/
theorem integrable_lengthMeasure_iff (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (f : M → V) :
    Integrable f (lengthMeasure D hRr hr) ↔
      Integrable (fun θ ↦ speedCircle D hRr hr θ • f (sectionCircle D hRr hr θ)) := by
  rw [lengthMeasure, (measurableEmbedding_sectionCircle D hRr hr).integrable_map_iff,
    angularLengthMeasure, integrable_withDensity_iff_integrable_smul
      (continuous_speedNNReal D hRr hr).measurable]
  rfl

/-- The section Bochner integral is precisely the speed-weighted angular integral. -/
theorem integral_lengthMeasure (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (f : M → V) :
    (∫ p, f p ∂lengthMeasure D hRr hr) =
      ∫ θ, speedCircle D hRr hr θ • f (sectionCircle D hRr hr θ) := by
  rw [lengthMeasure, (measurableEmbedding_sectionCircle D hRr hr).integral_map,
    angularLengthMeasure, integral_withDensity_eq_integral_smul
      (continuous_speedNNReal D hRr hr).measurable]
  rfl

/-- Every choice of angular cut gives the same actual section integral. The speed
is exactly the norm of the ordinary derivative of the original immersed curve. -/
theorem integral_lengthMeasure_interval (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (f : M → V) (a : ℝ) :
    (∫ p, f p ∂lengthMeasure D hRr hr) =
      ∫ θ in a..a + 2 * Real.pi,
        ‖deriv (F.toFun ∘ circlePoint D hRr hr) θ‖ • f (circlePoint D hRr hr θ) := by
  rw [integral_lengthMeasure, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) a]
  simp only [speedCircle_coe, sectionCircle_coe, sectionSpeed_eq_norm_deriv]

/-- Probability Haar coordinates carry the required geometric factor 2π. -/
theorem integral_lengthMeasure_haar (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (f : M → V) :
    (∫ p, f p ∂lengthMeasure D hRr hr) =
      (2 * Real.pi) • ∫ θ, speedCircle D hRr hr θ • f (sectionCircle D hRr hr θ)
        ∂AddCircle.haarAddCircle := by
  rw [integral_lengthMeasure, AddCircle.volume_eq_smul_haarAddCircle,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]

/-- The total mass is the physical arclength of one full traversal, at any angular origin. -/
theorem lengthMeasure_real_univ (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hRr : D.R < r) (hr : 1 < r) (a : ℝ) :
    (lengthMeasure D hRr hr).real Set.univ =
      ∫ θ in a..a + 2 * Real.pi, ‖deriv (F.toFun ∘ circlePoint D hRr hr) θ‖ := by
  have h := integral_lengthMeasure_interval D hRr hr (fun _ : M ↦ (1 : ℝ)) a
  simpa only [integral_const, smul_eq_mul, mul_one] using h

end SteklovLean.RegularEndSectionLength

/-- info: 'SteklovLean.RegularEndSectionLength.continuous_sectionSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.continuous_sectionSpeed

/-- info: 'SteklovLean.RegularEndSectionLength.periodic_sectionSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.periodic_sectionSpeed

/-- info: 'SteklovLean.RegularEndSectionLength.speedCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.speedCircle

/-- info: 'SteklovLean.RegularEndSectionLength.speedCircle_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.speedCircle_coe

/-- info: 'SteklovLean.RegularEndSectionLength.continuous_speedCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.continuous_speedCircle

/-- info: 'SteklovLean.RegularEndSectionLength.speedCircle_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.speedCircle_pos

/-- info: 'SteklovLean.RegularEndSectionLength.speedNNReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.speedNNReal

/-- info: 'SteklovLean.RegularEndSectionLength.continuous_speedNNReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.continuous_speedNNReal

/-- info: 'SteklovLean.RegularEndSectionLength.angularLengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.angularLengthMeasure

/-- info: 'SteklovLean.RegularEndSectionLength.isFiniteMeasure_angularLengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.isFiniteMeasure_angularLengthMeasure

/-- info: 'SteklovLean.RegularEndSectionLength.ae_angularLengthMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.ae_angularLengthMeasure_iff

/-- info: 'SteklovLean.RegularEndSectionLength.measurableEmbedding_sectionCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.measurableEmbedding_sectionCircle

/-- info: 'SteklovLean.RegularEndSectionLength.lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.lengthMeasure

/-- info: 'SteklovLean.RegularEndSectionLength.isFiniteMeasure_lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.isFiniteMeasure_lengthMeasure

/-- info: 'SteklovLean.RegularEndSectionLength.lengthMeasure_compl_radiusSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.lengthMeasure_compl_radiusSection

/-- info: 'SteklovLean.RegularEndSectionLength.lengthMeasure_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.lengthMeasure_ne_zero

/-- info: 'SteklovLean.RegularEndSectionLength.integrable_lengthMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.integrable_lengthMeasure_iff

/-- info: 'SteklovLean.RegularEndSectionLength.integral_lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.integral_lengthMeasure

/-- info: 'SteklovLean.RegularEndSectionLength.integral_lengthMeasure_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.integral_lengthMeasure_interval

/-- info: 'SteklovLean.RegularEndSectionLength.integral_lengthMeasure_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.integral_lengthMeasure_haar

/-- info: 'SteklovLean.RegularEndSectionLength.lengthMeasure_real_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionLength.lengthMeasure_real_univ
