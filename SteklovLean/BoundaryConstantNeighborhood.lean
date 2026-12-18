module

public import SteklovLean.ZeroDifferentialLocalConstancy
public import SteklovLean.MeasureFinite

@[expose] public section

/-! Interior constants on neighborhoods of every original manifold point. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryConstantNeighborhood
open ClosableManifold WeakDeriv SecondOrderPre ClassicalWeakChartDerivative
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- The already constructed physical measure proves density of the original interior. -/
theorem dense_interior (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    Dense (I.interior M) := by
  let : Measure.IsOpenPosMeasure (Pointwise.riemannianMeasure (M := M) I μ b) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold (M := M) I μ b
  apply MeasureTheory.Measure.dense_of_ae (μ := Pointwise.riemannianMeasure (M := M) I μ b)
  simpa only [withDensity_one] using BoundaryInteriorAtlas.ae_isInteriorPoint I μ b 1

/-- Even at a boundary center, one honest chart neighborhood has a single
interior value. Convexity is supplied by the actual model with corners. -/
theorem exists_neighborhood {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M))
    (hz : ∀ p ∈ I.interior M, mvfderiv I f p = 0) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U ∩ I.interior M, ∀ q' ∈ U ∩ I.interior M, f q = f q' := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0,
      Metric.ball (extChartAt I p p) r ∩ range I ⊆ (extChartAt I p).target :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin p)
  let V := Metric.ball (extChartAt I p p) r ∩ interior (range I)
  have hV : IsOpen V := Metric.isOpen_ball.inter isOpen_interior
  have hS : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  have hdom : V ⊆ modelDomain I p (I.interior M) := by
    intro y hy
    have hyt := hball ⟨hy.1, interior_subset hy.2⟩
    refine ⟨⟨hyt, hy.2⟩, ?_⟩
    apply (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I p _
      ((extChartAt I p).map_target hyt)).mp
    simpa only [(extChartAt I p).right_inv hyt] using (show y ∈ chartU I p from ⟨hyt, hy.2⟩)
  have hconst : ∀ y ∈ V, ∀ z ∈ V, chartRep I p f y = chartRep I p f z := by
    intro y hy z hzV
    refine ((convex_ball _ _).inter I.convex_range.interior).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hy hzV
    · intro y hy
      exact ((contDiffAt_chartRep I p hS hf (hdom hy)).differentiableAt (by norm_num)).differentiableWithinAt
    · intro y hy
      rw [fderivWithin_of_isOpen hV hy]
      exact ZeroDifferentialLocalConstancy.fderiv_chart_zero I p hS hf hz (hdom hy)
  let U := (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' Metric.ball (extChartAt I p p) r
  have hopen : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage
      (by simpa only [extChartAt_source] using (chartAt H p).open_source) Metric.isOpen_ball
  refine ⟨U, hopen, ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩, ?_⟩
  intro q hq q' hq'
  have hqV : extChartAt I p q ∈ V := ⟨hq.1.2,
    ((BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I p q hq.1.1).mpr hq.2).2⟩
  have hqV' : extChartAt I p q' ∈ V := ⟨hq'.1.2,
    ((BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I p q' hq'.1.1).mpr hq'.2).2⟩
  have heq := hconst _ hqV _ hqV'
  simpa only [chartRep_eq_of_mem I p f (hdom hqV).1,
    chartRep_eq_of_mem I p f (hdom hqV').1,
    (extChartAt I p).left_inv hq.1.1, (extChartAt I p).left_inv hq'.1.1] using heq

/-- Interior values extend to a locally constant function on the entire original
surface, including its boundary. No global connectedness is needed. -/
theorem exists_locallyConstant_extension (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M))
    (hz : ∀ p ∈ I.interior M, mvfderiv I f p = 0) :
    ∃ g : M → ℝ, IsLocallyConstant g ∧ EqOn g f (I.interior M) := by
  classical
  choose U hU hpU hc using exists_neighborhood I hf hz
  have hd := dense_interior (M := M) I μ b
  have hne (p : M) : (U p ∩ I.interior M).Nonempty :=
    hd.inter_open_nonempty (U p) (hU p) ⟨p, hpU p⟩
  choose q hq using hne
  let g : M → ℝ := fun p ↦ f (q p)
  have hg (p : M) : ∀ z ∈ U p ∩ I.interior M, f z = g p :=
    fun z hz ↦ hc p z hz (q p) (hq p)
  refine ⟨g, (IsLocallyConstant.iff_exists_open g).mpr ?_, ?_⟩
  · intro p
    refine ⟨U p, hU p, hpU p, ?_⟩
    intro z hz
    obtain ⟨w, hw⟩ := hd.inter_open_nonempty (U p ∩ U z)
      ((hU p).inter (hU z)) ⟨z, hz, hpU z⟩
    exact (hg z w ⟨hw.1.2, hw.2⟩).symm.trans (hg p w ⟨hw.1.1, hw.2⟩)
  · intro p hp
    exact (hg p p ⟨hpU p, hp⟩).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Local constancy gives genuine smoothness in boundary charts as well. -/
theorem contMDiff_of_isLocallyConstant {g : M → ℝ} (hg : IsLocallyConstant g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ g := by
  intro p
  exact (contMDiffAt_const (c := g p)).congr_of_eventuallyEq (hg.eventually_eq p)

end SteklovLean.BoundaryConstantNeighborhood

/-- info: 'SteklovLean.BoundaryConstantNeighborhood.dense_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConstantNeighborhood.dense_interior

/-- info: 'SteklovLean.BoundaryConstantNeighborhood.exists_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConstantNeighborhood.exists_neighborhood

/-- info: 'SteklovLean.BoundaryConstantNeighborhood.exists_locallyConstant_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConstantNeighborhood.exists_locallyConstant_extension

/-- info: 'SteklovLean.BoundaryConstantNeighborhood.contMDiff_of_isLocallyConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryConstantNeighborhood.contMDiff_of_isLocallyConstant
