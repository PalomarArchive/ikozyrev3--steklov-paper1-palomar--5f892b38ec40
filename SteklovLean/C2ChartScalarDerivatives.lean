module

public import SteklovLean.ClassicalWeakSecondChartDerivative
public import SteklovLean.LocalMetricGradient
public import SteklovLean.InducedLeviChristoffelTransition

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.C2ChartScalarDerivatives
open ClosableManifold ClassicalWeakChartDerivative InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual constant-coordinate tangent field is C1 on its chart source. -/
theorem field_contMDiffAt (c p : M) (v : E) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I I.tangent 1 (T% (chartConstantField (I := I) c v)) p := by
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  apply (τ.contMDiffAt_section_iff hp).mpr
  apply contMDiffAt_const.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hp] with q hq
  exact trivializationCoords_chartConstantField (I := I) c q v hq

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The ordered second scalar derivative in the original chart equals the
iterated manifold directional derivative in its actual tangent frame. -/
theorem second (c : M) {S : Set M} (hS : IsOpen S) {r : M → ℝ}
    (hr : ContMDiffOn I 𝓘(ℝ, ℝ) 2 r S) (p : M)
    (hp : p ∈ (chartAt H c).source) (hpS : p ∈ S)
    (hy : extChartAt I c p ∈ chartU I c) (v w : E) :
    mvfderiv I (fun q ↦ mvfderiv I r q (chartConstantField (I := I) c w q)) p
      (chartConstantField (I := I) c v p) =
      fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I c r) y w) (extChartAt I c p) v := by
  let V := (chartAt H c).source ∩ S
  have hV : IsOpen V := (chartAt H c).open_source.inter hS
  let g := fun q ↦ mvfderiv I r q (chartConstantField (I := I) c w q)
  have hg : ContMDiffOn I 𝓘(ℝ, ℝ) 1 g V := by
    intro q hq
    exact (LocalMetricGradient.directional_contMDiffAt I hS hr hq.2
      (chartConstantField (I := I) c w) (field_contMDiffAt I c q w hq.1)).contMDiffWithinAt
  have hps : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  have hleft := (extChartAt I c).left_inv hps
  have hyV : extChartAt I c p ∈ modelDomain I c V := ⟨hy, by change (extChartAt I c).symm (extChartAt I c p) ∈ V; rw [hleft]; exact ⟨hp, hpS⟩⟩
  have hd := fderiv_chartRep_reading I c hV hg hyV v
  rw [hleft] at hd
  have heq : chartRep I c g =ᶠ[𝓝 (extChartAt I c p)]
      (fun y ↦ fderiv ℝ (chartRep I c r) y w) := by
    filter_upwards [(isOpen_modelDomain I c hV).mem_nhds hyV] with y hy'
    rw [chartRep_eq_of_mem I c g hy'.1]
    exact (fderiv_chartRep_reading I c hS (hr.of_le (by norm_num))
      ⟨hy'.1, hy'.2.2⟩ w).symm
  rw [heq.fderiv_eq] at hd
  exact hd.symm

end SteklovLean.C2ChartScalarDerivatives

/-- info: 'SteklovLean.C2ChartScalarDerivatives.field_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C2ChartScalarDerivatives.field_contMDiffAt

/-- info: 'SteklovLean.C2ChartScalarDerivatives.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C2ChartScalarDerivatives.second
