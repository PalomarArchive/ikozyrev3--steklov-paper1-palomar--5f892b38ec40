module

public import SteklovLean.RiemannianBoundaryLength

@[expose] public section

/-!
# Parameter length measure for an arbitrary intrinsic metric

Apply the existing real change-of-variables theorem to the proved intrinsic
metric density. This generalizes the weighted measure layer while keeping
the actual boundary charts, their overlap and their parameter maps.
-/

noncomputable section

set_option autoImplicit false

open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianBoundaryLengthMeasure

open FullChartBoundaryParameter FullChartBoundaryTransition RiemannianBoundaryLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))

/-- Parameter measure weighted by the intrinsic metric length. -/
def lengthMeasure (S : Set ℝ) : Measure ℝ :=
  (volume.restrict S).withDensity (fun t ↦ ENNReal.ofReal (density e g z c t))

private theorem aemeasurable_density
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ parameterDomain e z c) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (density e g z c t)) (volume.restrict S) :=
  (show ContinuousOn (fun t ↦ ENNReal.ofReal (density e g z c t)) S from
    fun _ ht ↦ (ENNReal.continuous_ofReal.continuousAt.comp
      (contDiffAt_density e g z c hz (hSD ht)).continuousAt).continuousWithinAt).aemeasurable hS

/-- Integration against the intrinsic parameter length measure is exactly
integration against the genuine metric density on the selected measurable
parameter set. -/
theorem integral_lengthMeasure
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ parameterDomain e z c)
    (f : ℝ → ℝ) :
    (∫ t, f t ∂lengthMeasure e z c g S) =
      ∫ t in S, density e g z c t * f t := by
  have hρ := aemeasurable_density e z c g hz hS hSD
  have hfin : ∀ᵐ t ∂(volume.restrict S),
      ENNReal.ofReal (density e g z c t) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  rw [lengthMeasure, integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [ENNReal.toReal_ofReal (density_pos e g z c (hSD ht)).le]
  rfl

/-- The induced length and line Lebesgue measure have the same null sets
on every measurable subset of the actual parameter domain. -/
theorem ae_lengthMeasure_iff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ parameterDomain e z c)
    (p : ℝ → Prop) :
    (∀ᵐ t ∂lengthMeasure e z c g S, p t) ↔ ∀ᵐ t ∂(volume.restrict S), p t := by
  rw [lengthMeasure, ae_withDensity_iff' (aemeasurable_density e z c g hz hS hSD)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem hS] with t ht htS
    exact ht (ne_of_gt (ENNReal.ofReal_pos.mpr (density_pos e g z c (hSD htS))))
  · exact fun h ↦ h.mono (fun _ ht _ ↦ ht)

/-- The induced measure is uniformly comparable to line volume on each
compact geometric parameter set; both constants precede any input trace. -/
theorem exists_lengthMeasure_comparison
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ENNReal.ofReal a • volume.restrict S ≤ lengthMeasure e z c g S ∧
      lengthMeasure e z c g S ≤ ENNReal.ofReal b • volume.restrict S := by
  obtain ⟨a, b, ha, hab, hρ⟩ := exists_density_bounds e g z c hz hS hSD
  refine ⟨a, b, ha, hab, ?_, ?_⟩
  · rw [lengthMeasure, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
    exact ENNReal.ofReal_le_ofReal (hρ t ht).1
  · rw [lengthMeasure, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
    exact ENNReal.ofReal_le_ofReal (hρ t ht).2

/-- Every compact parameter piece has finite induced boundary length. -/
theorem isFiniteMeasure_lengthMeasure
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    IsFiniteMeasure (lengthMeasure e z c g S) := by
  obtain ⟨a, b, ha, hab, hlow, hupp⟩ := exists_lengthMeasure_comparison e z c g hz hS hSD
  refine ⟨(hupp univ).trans_lt ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

/-- The actual metric density preserves precisely the local Lp classes.
This includes the L² representatives used by the geometric trace operators. -/
theorem memLp_lengthMeasure_iff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c)
    {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} {p : ℝ≥0∞} :
    MemLp f p (lengthMeasure e z c g S) ↔ MemLp f p (volume.restrict S) := by
  obtain ⟨a, b, ha, hab, hlow, hupp⟩ := exists_lengthMeasure_comparison e z c g hz hS hSD
  have ha0 : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hrev : volume.restrict S ≤ (ENNReal.ofReal a)⁻¹ • lengthMeasure e z c g S := by
    calc
      volume.restrict S = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • volume.restrict S) := by
        rw [smul_smul, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := by gcongr
  exact ⟨fun hf ↦ hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr ha0) hrev,
    fun hf ↦ hf.of_measure_le_smul ENNReal.ofReal_ne_top hupp⟩

variable (w : E) (d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hw in
/-- Exact change of variables with the induced length density. -/
theorem lintegral_density_change (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in overlap e w d c, ENNReal.ofReal (density e g w d s) * f s =
      ∫⁻ t in overlap e z c d,
        ENNReal.ofReal (density e g z c t) * f (transition e z w c d t) := by
  rw [FullChartBoundaryTransitionMeasure.lintegral_change e z w c d hz hw]
  apply setLIntegral_congr_fun (isOpen_overlap e z c d hz).measurableSet
  intro t ht
  dsimp only
  rw [density_transition e g z w c d hz hw ht, ENNReal.ofReal_mul (abs_nonneg _)]
  exact (mul_assoc _ _ _).symm

include hz hw in
/-- Bochner integrals transform with the actual metric length weight. -/
theorem integral_density_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    ∫ s in overlap e w d c, density e g w d s • f s =
      ∫ t in overlap e z c d, density e g z c t • f (transition e z w c d t) := by
  rw [FullChartBoundaryTransitionMeasure.integral_change e z w c d hz hw]
  apply setIntegral_congr_fun (isOpen_overlap e z c d hz).measurableSet
  intro t ht
  dsimp only
  rw [density_transition e g z w c d hz hw ht, mul_smul]

include hz hw in
/-- Integrability of the metric-weighted reading is chart independent. -/
theorem integrableOn_density_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    IntegrableOn (fun s ↦ density e g w d s • f s) (overlap e w d c) ↔
      IntegrableOn (fun t ↦ density e g z c t • f (transition e z w c d t))
        (overlap e z c d) := by
  rw [FullChartBoundaryTransitionMeasure.integrableOn_change e z w c d hz hw]
  apply integrableOn_congr_fun _ (isOpen_overlap e z c d hz).measurableSet
  intro t ht
  dsimp only
  rw [density_transition e g z w c d hz hw ht, mul_smul]

include hz hw in
/-- The actual parameter transition preserves the induced length measure. -/
theorem map_lengthMeasure_overlap :
    Measure.map (transition e z w c d) (lengthMeasure e z c g (overlap e z c d)) =
      lengthMeasure e w d g (overlap e w d c) := by
  have hτ : AEMeasurable (transition e z w c d) (volume.restrict (overlap e z c d)) :=
    (show ContinuousOn (transition e z w c d) (overlap e z c d) from fun t ht ↦
      (contDiffAt_transition e z w c d hz ht).continuousAt.continuousWithinAt).aemeasurable
        (isOpen_overlap e z c d hz).measurableSet
  have hτL : AEMeasurable (transition e z w c d)
      (lengthMeasure e z c g (overlap e z c d)) :=
    hτ.mono_ac (withDensity_absolutelyContinuous _ _)
  apply Measure.ext_of_lintegral
  intro f hf
  have hcomp : AEMeasurable (fun t ↦ f (transition e z w c d t))
      (volume.restrict (overlap e z c d)) := hf.comp_aemeasurable hτ
  rw [lintegral_map' hf.aemeasurable hτL, lengthMeasure, lengthMeasure,
    lintegral_withDensity_eq_lintegral_mul₀
      (aemeasurable_density e z c g hz (isOpen_overlap e z c d hz).measurableSet
        (fun _ ht ↦ ht.1)) hcomp,
    lintegral_withDensity_eq_lintegral_mul₀
      (aemeasurable_density e w d g hw (isOpen_overlap e w d c hw).measurableSet
        (fun _ ht ↦ ht.1)) hf.aemeasurable]
  exact (lintegral_density_change e z c g w d hz hw f).symm

include hz hw in
/-- Both boundary charts induce the same measure on their physical overlap. -/
theorem map_physical_lengthMeasure_overlap [MeasurableSpace M] [BorelSpace M] :
    Measure.map (physicalPoint e z c) (lengthMeasure e z c g (overlap e z c d)) =
      Measure.map (physicalPoint e w d) (lengthMeasure e w d g (overlap e w d c)) := by
  have hτ : AEMeasurable (transition e z w c d) (volume.restrict (overlap e z c d)) :=
    (show ContinuousOn (transition e z w c d) (overlap e z c d) from fun t ht ↦
      (contDiffAt_transition e z w c d hz ht).continuousAt.continuousWithinAt).aemeasurable
        (isOpen_overlap e z c d hz).measurableSet
  have hτL : AEMeasurable (transition e z w c d)
      (lengthMeasure e z c g (overlap e z c d)) :=
    hτ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hP : AEMeasurable (physicalPoint e w d) (volume.restrict (overlap e w d c)) :=
    (show ContinuousOn (physicalPoint e w d) (overlap e w d c) from fun t ht ↦
      (contMDiffAt_physicalPoint e w d hw ht.1).continuousAt.continuousWithinAt).aemeasurable
        (isOpen_overlap e w d c hw).measurableSet
  have hPL : AEMeasurable (physicalPoint e w d)
      (Measure.map (transition e z w c d) (lengthMeasure e z c g (overlap e z c d))) := by
    rw [map_lengthMeasure_overlap e z c g w d hz hw]
    exact hP.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← map_lengthMeasure_overlap e z c g w d hz hw,
    hPL.map_map_of_aemeasurable hτL]
  apply Measure.map_congr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (isOpen_overlap e z c d hz).measurableSet] with t ht
  exact (physicalPoint_transition e z w c d hz hw ht).symm

end SteklovLean.RiemannianBoundaryLengthMeasure

section AxiomCheck

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.lengthMeasure

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.integral_lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.integral_lengthMeasure

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.ae_lengthMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.ae_lengthMeasure_iff

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.exists_lengthMeasure_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.exists_lengthMeasure_comparison

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.isFiniteMeasure_lengthMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.isFiniteMeasure_lengthMeasure

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.memLp_lengthMeasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.memLp_lengthMeasure_iff

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.lintegral_density_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.lintegral_density_change

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.integral_density_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.integral_density_change

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.integrableOn_density_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.integrableOn_density_change

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.map_lengthMeasure_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.map_lengthMeasure_overlap

/-- info: 'SteklovLean.RiemannianBoundaryLengthMeasure.map_physical_lengthMeasure_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLengthMeasure.map_physical_lengthMeasure_overlap

end AxiomCheck
