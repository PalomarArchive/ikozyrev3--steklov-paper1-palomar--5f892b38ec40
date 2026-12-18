module

public import SteklovLean.RiemannianBoundaryContinuousZero
public import SteklovLean.ConformalDirichletModelTransport

@[expose] public section

/-! # Canonical intrinsic length measure in the paper's original model

The countable chart cover is constructed, and the previously proved intrinsic
measure construction supplies its exact chart readings. Model transport only
identifies the half-space models; it never changes the metric or measure.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalBoundaryMeasure
open ConformalDirichletModelTransport RiemannianGlobalBoundaryMeasure

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Constructed physical length in an explicitly identified model. -/
def measureOf
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) : Measure M := by
  subst I
  exact (exists_unique_measure_of_compact_boundary e g hb).exists.choose

theorem measureOf_finite
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) : IsFiniteMeasure (measureOf I e hI g hb) := by
  subst I
  exact (exists_unique_measure_of_compact_boundary e g hb).exists.choose_spec.1

theorem measureOf_restrict_boundary
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) :
    (measureOf I e hI g hb).restrict (I.boundary M) = measureOf I e hI g hb := by
  subst I
  exact (exists_unique_measure_of_compact_boundary e g hb).exists.choose_spec.2.1

/-- Exact equality with the intrinsic metric length built from any chart cover. -/
theorem measureOf_eq_boundaryMeasure
    (e : Model2 ≃L[ℝ] Model2)
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
    (C : BoundaryInteriorAtlas.CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 Model2
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q))
    (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    measureOf ((𝓡∂ 2).transContinuousLinearEquiv e) e rfl g hb = boundaryMeasure e C g hb := by
  have hs := (exists_unique_measure_of_compact_boundary e g hb).exists.choose_spec
  exact measure_unique e C g hb _ _ hs.2.1 (boundaryMeasure_spec e C g hb).2.1
    hs.2.2 (boundaryMeasure_spec e C g hb).2.2

theorem eq_zero_on_boundary_of_ae
    (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
    (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) {f : M → ℝ} (hf : Continuous f)
    (hzero : f =ᵐ[measureOf I e hI g hb] 0) : EqOn f 0 (I.boundary M) := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [measureOf_eq_boundaryMeasure e C g hb] at hzero
  exact RiemannianBoundaryContinuousZero.eq_zero_on_boundary e C g hb hf hzero

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- Physical length for the exact original metric and original boundary. -/
def measure
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hb : IsCompact ((𝓡∂ 2).boundary M)) : Measure M :=
  measureOf (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm g hb

instance measure_finite
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hb : IsCompact ((𝓡∂ 2).boundary M)) : IsFiniteMeasure (measure g hb) :=
  measureOf_finite (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm g hb

theorem ae_mem_boundary
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hb : IsCompact ((𝓡∂ 2).boundary M)) : ∀ᵐ q ∂measure g hb, q ∈ (𝓡∂ 2).boundary M := by
  have he := measureOf_restrict_boundary (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _)
    trans_refl_eq.symm g hb
  change (measure g hb).restrict ((𝓡∂ 2).boundary M) = measure g hb at he
  rw [← he]
  exact ae_restrict_mem hb.measurableSet

theorem eqOn_of_ae_eq
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (hb : IsCompact ((𝓡∂ 2).boundary M)) {f h : M → ℝ} (hf : Continuous f) (hh : Continuous h)
    (heq : f =ᵐ[measure g hb] h) : EqOn f h ((𝓡∂ 2).boundary M) := by
  have hz : f - h =ᵐ[measure g hb] 0 := heq.mono (fun q hq ↦ sub_eq_zero.mpr hq)
  have hbzero := eq_zero_on_boundary_of_ae (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ _)
    trans_refl_eq.symm g hb (hf.sub hh) hz
  intro q hq
  exact sub_eq_zero.mp (hbzero hq)

end SteklovLean.ConformalBoundaryMeasure

/-- info: 'SteklovLean.ConformalBoundaryMeasure.eqOn_of_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryMeasure.eqOn_of_ae_eq

/-- info: 'SteklovLean.ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure
