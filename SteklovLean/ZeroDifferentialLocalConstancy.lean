module

public import SteklovLean.ClassicalWeakChartDerivative
public import SteklovLean.BoundaryInteriorAtlas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-! Local constancy on the original manifold interior from zero differential. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.ZeroDifferentialLocalConstancy
open ClosableManifold WeakDeriv SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

open ClassicalWeakChartDerivative

/-- The derivative of the actual scalar chart reading vanishes on its honest domain. -/
theorem fderiv_chart_zero (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) (hz : ∀ p ∈ S, mvfderiv I f p = 0)
    {y : E} (hy : y ∈ modelDomain I c S) : fderiv ℝ (chartRep I c f) y = 0 := by
  ext v
  rw [fderiv_chartRep_reading I c hS hf hy v, hz _ hy.2]
  rfl

/-- A genuine chart ball carries a single value of the original scalar function. -/
theorem exists_chart_ball (c : M) {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) (hz : ∀ p ∈ S, mvfderiv I f p = 0)
    {y : E} (hy : y ∈ modelDomain I c S) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ modelDomain I c S ∧
      ∀ z ∈ Metric.ball y r, f ((extChartAt I c).symm z) = f ((extChartAt I c).symm y) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_modelDomain I c hS) y hy
  refine ⟨r, hr, hball, ?_⟩
  intro z hzball
  have hd : DifferentiableOn ℝ (chartRep I c f) (Metric.ball y r) := fun w hw ↦
    ((contDiffAt_chartRep I c hS hf (hball hw)).differentiableAt (by norm_num)).differentiableWithinAt
  have heq := (convex_ball y r).is_const_of_fderivWithin_eq_zero hd
    (fun w hw ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      exact fderiv_chart_zero I c hS hf hz (hball hw)) hzball (Metric.mem_ball_self hr)
  simpa only [chartRep_eq_of_mem I c f (hball hzball).1, chartRep_eq_of_mem I c f hy.1] using heq

/-- Every interior point has an open surface neighborhood on which the scalar is constant. -/
theorem exists_neighborhood {S : Set M} (hS : IsOpen S) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f S) (hz : ∀ p ∈ S, mvfderiv I f p = 0)
    {p : M} (hp : p ∈ S) (hpi : I.IsInteriorPoint p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ S ∧ ∀ q ∈ U, f q = f p := by
  have hc : extChartAt I p p ∈ chartU I p :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I p p (mem_extChartAt_source p)).mpr hpi
  have hl : (extChartAt I p).symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv (mem_extChartAt_source p)
  have hy : extChartAt I p p ∈ modelDomain I p S := ⟨hc, by simpa only [Set.mem_preimage, hl] using hp⟩
  obtain ⟨r, hr, hball, hconst⟩ := exists_chart_ball I p hS hf hz hy
  let U := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r
  have hopen : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (by simpa only [extChartAt_source] using (chartAt H p).open_source)
      Metric.isOpen_ball
  refine ⟨U, hopen, ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · intro q hq
    have h := (hball hq.2).2
    simpa only [Set.mem_preimage, (extChartAt I p).left_inv hq.1] using h
  · intro q hq
    have h := hconst (extChartAt I p q) hq.2
    simpa only [(extChartAt I p).left_inv hq.1, hl] using h

/-- The restriction to the original manifold interior is locally constant,
so it is constant on each connected subset of that interior. -/
theorem isLocallyConstant_interior {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M))
    (hz : ∀ p ∈ I.interior M, mvfderiv I f p = 0) :
    IsLocallyConstant (fun p : I.interior M ↦ f p.1) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨U, hU, hp, hUS, hconst⟩ := exists_neighborhood I
    (I.isOpen_interior (n := ∞) (by simp)) hf hz p.2 p.2
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hp, ?_⟩
  intro q hq
  exact hconst q.1 hq

end SteklovLean.ZeroDifferentialLocalConstancy

/-- info: 'SteklovLean.ZeroDifferentialLocalConstancy.fderiv_chart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ZeroDifferentialLocalConstancy.fderiv_chart_zero

/-- info: 'SteklovLean.ZeroDifferentialLocalConstancy.exists_chart_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ZeroDifferentialLocalConstancy.exists_chart_ball

/-- info: 'SteklovLean.ZeroDifferentialLocalConstancy.exists_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ZeroDifferentialLocalConstancy.exists_neighborhood

/-- info: 'SteklovLean.ZeroDifferentialLocalConstancy.isLocallyConstant_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ZeroDifferentialLocalConstancy.isLocallyConstant_interior
