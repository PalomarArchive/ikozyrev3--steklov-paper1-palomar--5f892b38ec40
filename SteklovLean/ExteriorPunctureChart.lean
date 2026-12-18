module

public import SteklovLean.HuberOssermanConformalMetric
public import SteklovLean.HorizontalConjugateMetric

@[expose] public section

/-! # Turning an actual Euclidean exterior chart into a punctured-disk chart

The original Cartesian basis fixes the complex isometry. Composition with the
already proved Huber--Osserman reciprocal chart preserves the complete source
and gives exactly a punctured disk, C2 in both directions and with the actual
reciprocal conformal scale.
-/
noncomputable section
open Set
open scoped ContDiff Topology RealInnerProductSpace
namespace SteklovLean.ExteriorPunctureChart
open RegularEndGraph RegularEndHorizontalPeriod HorizontalConjugateMetric HuberOssermanBridge

/-- The complex identification using the original Euclidean Cartesian basis. -/
def baseComplex : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ :=
  (Complex.isometryOfOrthonormal polarCoordinateOrthonormalBasis).symm

/-- The complex coordinate reads the original two horizontal coordinates. -/
theorem baseComplex_apply (x : WithLp 2 (ℝ × ℝ)) :
    baseComplex x = (firstHorizontal x : ℂ) + (secondHorizontal x : ℂ) * Complex.I :=
  Complex.isometryOfOrthonormal_symm_apply polarCoordinateOrthonormalBasis x

/-- Literal reciprocal of a map into the actual Euclidean exterior plane. -/
def punctureMap (g : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) (x : WithLp 2 (ℝ × ℝ)) : ℂ :=
  (baseComplex (g x))⁻¹

/-- Inversion scales the actual derivative inner product by the inverse fourth
power of the coordinate radius. No conformality of the input map is assumed. -/
theorem inner_fderiv_punctureMap {g : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)}
    {x : WithLp 2 (ℝ × ℝ)} (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0)
    (a b : WithLp 2 (ℝ × ℝ)) :
    inner ℝ (fderiv ℝ (punctureMap g) x a) (fderiv ℝ (punctureMap g) x b) =
      (‖g x‖⁻¹) ^ 4 * inner ℝ (fderiv ℝ g x a) (fderiv ℝ g x b) := by
  have hz : baseComplex (g x) ≠ 0 := by
    intro hz
    apply hx
    apply baseComplex.injective
    simpa only [map_zero] using hz
  have h0 := baseComplex.toContinuousLinearEquiv.hasFDerivAt.comp x hg.hasFDerivAt
  have hi := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have hp := (hi.differentiableAt.hasFDerivAt.comp x h0).congr_of_eventuallyEq
    (f₁ := punctureMap g) (Filter.Eventually.of_forall (fun _ ↦ rfl))
  rw [hp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hm := conformalFactorAt_inner_eq_mul_inner'
    (HuberOssermanBridge.conformalAt_reciprocal _ hz)
    (baseComplex (fderiv ℝ g x a)) (baseComplex (fderiv ℝ g x b))
  rw [HuberOssermanConformal.conformalFactorAt_reciprocal_eq_inv_norm_four hz,
    baseComplex.norm_map, baseComplex.inner_map_map] at hm
  exact hm

/-- A genuine C2 chart onto an entire positive-radius exterior constructs a
genuine C2 chart onto the corresponding entire punctured disk, with the same source. -/
theorem exists_puncture_chart (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    {T : ℝ} (hT : 0 < T) (het : e.target = {y | T < ‖y‖})
    (hce : ContDiffOn ℝ 2 e e.source) (hci : ContDiffOn ℝ 2 e.symm e.target) :
    ∃ p : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) ℂ,
      (∀ x, p x = punctureMap e x) ∧ p.source = e.source ∧
      p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹} ∧
      ContDiffOn ℝ 2 p p.source ∧ ContDiffOn ℝ 2 p.symm p.target := by
  let c := e.trans baseComplex.toHomeomorph.toOpenPartialHomeomorph
  have hcs : c.source = e.source := by simp [c]
  have hct : c.target = {z : ℂ | T < ‖z‖} := by
    ext z
    simp [c, het]
  let p := c.trans reciprocalOpenPartialHomeomorph
  have he (x : WithLp 2 (ℝ × ℝ)) : p x = punctureMap e x := rfl
  have hnonzero (x : WithLp 2 (ℝ × ℝ)) (hx : x ∈ e.source) : baseComplex (e x) ≠ 0 := by
    have hy := e.map_source hx
    rw [het] at hy
    exact norm_pos_iff.mp (by rw [baseComplex.norm_map]; exact hT.trans hy)
  have hps : p.source = e.source := by
    ext x
    rw [OpenPartialHomeomorph.trans_source, hcs]
    change x ∈ e.source ∧ baseComplex (e x) ≠ 0 ↔ x ∈ e.source
    exact ⟨And.left, fun hx ↦ ⟨hx, hnonzero x hx⟩⟩
  have hpt : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < T⁻¹} := by
    ext z
    rw [OpenPartialHomeomorph.trans_target, hct]
    change z ≠ 0 ∧ T < ‖z⁻¹‖ ↔ z ≠ 0 ∧ ‖z‖ < T⁻¹
    rw [norm_inv]
    constructor <;> rintro ⟨hz, h⟩
    · exact ⟨hz, (lt_inv_comm₀ hT (norm_pos_iff.mpr hz)).mp h⟩
    · exact ⟨hz, (lt_inv_comm₀ (norm_pos_iff.mpr hz) hT).mp h⟩
  have hpc : ContDiffOn ℝ 2 p p.source := by
    rw [hps]
    intro x hx
    have h := baseComplex.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hce.contDiffAt (e.open_source.mem_nhds hx))
    exact (h.inv (hnonzero x hx)).contDiffWithinAt
  have hpic : ContDiffOn ℝ 2 p.symm p.target := by
    intro z hz
    have hzinv : baseComplex.symm (z⁻¹) ∈ e.target := by
      have hz' := hz
      rw [hpt] at hz'
      rw [het]
      change T < ‖baseComplex.symm (z⁻¹)‖
      rw [baseComplex.symm.norm_map, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hz'.1) hT).mp hz'.2
    have hz0 : z ≠ 0 := by rw [hpt] at hz; exact hz.1
    have hInv : ContDiffAt ℝ 2 (fun w : ℂ ↦ w⁻¹) z := contDiffAt_id.inv hz0
    have hlin := baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hInv
    exact ((hci.contDiffAt (e.open_target.mem_nhds hzinv)).comp z hlin).contDiffWithinAt
  exact ⟨p, he, hps, hpt, hpc, hpic⟩

end SteklovLean.ExteriorPunctureChart

/-- info: 'SteklovLean.ExteriorPunctureChart.baseComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorPunctureChart.baseComplex

/-- info: 'SteklovLean.ExteriorPunctureChart.baseComplex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorPunctureChart.baseComplex_apply

/-- info: 'SteklovLean.ExteriorPunctureChart.punctureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorPunctureChart.punctureMap

/-- info: 'SteklovLean.ExteriorPunctureChart.inner_fderiv_punctureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorPunctureChart.inner_fderiv_punctureMap

/-- info: 'SteklovLean.ExteriorPunctureChart.exists_puncture_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorPunctureChart.exists_puncture_chart
