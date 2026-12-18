module

public import SteklovLean.SmoothHomeomorphChartFrameTransport
public import SteklovLean.FraserSargentImageGeometry
public import SteklovLean.ConformalBoundarySmoothReduction
public import SteklovLean.ConformalSmoothNormalTrace

@[expose] public section

/-! # Actual differential operators on the embedded Fraser–Sargent image

The preferred chart frames and full inclusion-induced metric tensors derive
Laplacian and unit-conormal transport. Neither operator identity is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Manifold Bundle Function
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentImageDifferentialTransport
open FraserSargentImageManifold FraserSargentHalfCylinderCharts
open FraserSargentProperEmbedding
open FinitePunctureConformalHarmonicity (metricAtOne)
open RiemannianCoordinateLaplacian ClosableManifold

variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T
local notation "g" => metricAtOne (metric k l s T)
local notation "g₀" => metricAtOne (FraserSargentIntrinsicEnd.metric k l s T
  (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out)

theorem extChartAt_target_eq (c : Surface k l s T) :
    (extChartAt (𝓡∂ 2) c).target = (extChartAt (𝓡∂ 2) ((h).symm c)).target := by
  simp [extChartAt, SmoothHomeomorphTransport.chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph]

theorem extChartAt_symm_eq (c : Surface k l s T) :
    (extChartAt (𝓡∂ 2) c).symm = h ∘ (extChartAt (𝓡∂ 2) ((h).symm c)).symm := by
  funext z
  simpa only [(h).apply_symm_apply, Function.comp_def] using
    SmoothHomeomorphTransport.extChartAt_symm_apply (h) (𝓡∂ 2) ((h).symm c) z

theorem chartFrame_eq (c y : Surface k l s T) :
    chartFrame (𝓡∂ 2) c y = chartFrame (𝓡∂ 2) ((h).symm c) ((h).symm y) := by
  simpa only [(h).apply_symm_apply] using
    SmoothHomeomorphChartFrameTransport.chartFrame_eq (h) (𝓡∂ 2) ((h).symm c) ((h).symm y)

/-- Full chart Gram matrices, not just scalar conformal factors, agree. -/
theorem chartMetricOf_eq (b : Module.Basis (Fin 2) ℝ Model2) (c : Surface k l s T) :
    chartMetricOf (𝓡∂ 2) g b c = chartMetricOf (𝓡∂ 2) g₀ b ((h).symm c) := by
  funext z
  ext i j
  unfold chartMetricOf
  simp only [chartGram_apply]
  change (metric k l s T).inner ((extChartAt (𝓡∂ 2) c).symm z)
    (chartFrame (𝓡∂ 2) c ((extChartAt (𝓡∂ 2) c).symm z) (b i))
    (chartFrame (𝓡∂ 2) c ((extChartAt (𝓡∂ 2) c).symm z) (b j)) =
    (FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
      (Nat.ne_of_gt Fact.out) Fact.out).inner ((extChartAt (𝓡∂ 2) ((h).symm c)).symm z)
      (chartFrame (𝓡∂ 2) ((h).symm c) ((extChartAt (𝓡∂ 2) ((h).symm c)).symm z) (b i))
      (chartFrame (𝓡∂ 2) ((h).symm c) ((extChartAt (𝓡∂ 2) ((h).symm c)).symm z) (b j))
  have hinv : (h).symm ((extChartAt (𝓡∂ 2) c).symm z) =
      (extChartAt (𝓡∂ 2) ((h).symm c)).symm z := by
    rw [extChartAt_symm_eq, Function.comp_apply, (h).symm_apply_apply]
  rw [metric_inner_eq, chartFrame_eq, hinv]

theorem chartU_eq (c : Surface k l s T) :
    chartU (𝓡∂ 2) c = chartU (𝓡∂ 2) ((h).symm c) := by
  unfold chartU
  rw [extChartAt_target_eq]

/-- The actual zero-extended interior chart scalar agrees everywhere. -/
theorem chartRep_push_eq (f : HalfCylinder T → ℝ) (c : Surface k l s T) :
    chartRep (𝓡∂ 2) c (f ∘ (h).symm) = chartRep (𝓡∂ 2) ((h).symm c) f := by
  unfold chartRep
  rw [chartU_eq]
  apply Set.indicator_congr
  intro z hz
  have hz0 : z ∈ (extChartAt (𝓡∂ 2) ((h).symm c)).target := hz.1
  have hz1 : z ∈ (extChartAt (𝓡∂ 2) c).target := by
    rwa [extChartAt_target_eq]
  simp only [Function.comp_apply, chartPull_eqOn c hz1,
    chartPull_eqOn ((h).symm c) hz0, extChartAt_symm_eq,
    Function.comp_apply, (h).symm_apply_apply]

theorem contMDiff_push {n : WithTop ℕ∞} {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) n f) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) n (f ∘ (h).symm) :=
  hf.comp (SmoothHomeomorphTransport.contMDiff_symm (h) (𝓡∂ 2) n)

theorem contMDiff_push_iff {n : WithTop ℕ∞} {f : HalfCylinder T → ℝ} :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) n (f ∘ (h).symm) ↔
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) n f := by
  constructor
  · intro hf
    have hc := hf.comp (SmoothHomeomorphTransport.contMDiff (h) (𝓡∂ 2) n)
    simpa only [Function.comp_def, (h).symm_apply_apply] using hc
  · exact contMDiff_push k l s T

/-- Intrinsic Levi–Civita Laplacians agree at every true interior point. -/
theorem intrinsicLaplacian_push_eq_interior {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) (y : Surface k l s T)
    (hy : (𝓡∂ 2).IsInteriorPoint y) :
    intrinsicLaplacianOf (𝓡∂ 2) g (f ∘ (h).symm) y =
      intrinsicLaplacianOf (𝓡∂ 2) g₀ f ((h).symm y) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let z := extChartAt (𝓡∂ 2) y y
  have hx : (𝓡∂ 2).IsInteriorPoint ((h).symm y) := by
    have hi := SmoothHomeomorphTransport.isInteriorPoint_iff (h) (𝓡∂ 2) ((h).symm y)
    rw [(h).apply_symm_apply] at hi
    exact hi.mp hy
  have hz : z ∈ chartU (𝓡∂ 2) y :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint (𝓡∂ 2) y y
      (mem_extChartAt_source y)).mpr hy
  have hz0 : z ∈ chartU (𝓡∂ 2) ((h).symm y) := by rwa [chartU_eq] at hz
  have hp : (extChartAt (𝓡∂ 2) y).symm z = y :=
    (extChartAt (𝓡∂ 2) y).left_inv (mem_extChartAt_source y)
  have hp0 : (extChartAt (𝓡∂ 2) ((h).symm y)).symm z = (h).symm y := by
    have he := congrArg (h).symm hp
    rwa [extChartAt_symm_eq, Function.comp_apply, (h).symm_apply_apply] at he
  have hi := metricLaplacian_chartRep_eq_intrinsicLaplacianOf (𝓡∂ 2) g b y
    (contMDiff_push k l s T hf) hz
  have ho := metricLaplacian_chartRep_eq_intrinsicLaplacianOf (𝓡∂ 2) g₀ b ((h).symm y) hf hz0
  rw [hp] at hi
  rw [hp0] at ho
  rw [← hi, ← ho, chartMetricOf_eq, chartRep_push_eq]

/-- Continuity and density extend the actual operator identity to the boundary. -/
theorem intrinsicLaplacian_push_eq {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) (y : Surface k l s T) :
    intrinsicLaplacianOf (𝓡∂ 2) g (f ∘ (h).symm) y =
      intrinsicLaplacianOf (𝓡∂ 2) g₀ f ((h).symm y) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(g).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(g).inner, (g).contMDiff.continuous, fun _ _ _ => rfl⟩
  have hd := BoundaryConstantNeighborhood.dense_interior (M := Surface k l s T)
    (𝓡∂ 2) b.addHaar b
  have hl := ConformalBoundarySmoothReduction.continuous_intrinsicLaplacianOf
    (𝓡∂ 2) g (contMDiff_push k l s T hf)
  have hr := (ConformalBoundarySmoothReduction.continuous_intrinsicLaplacianOf
    (𝓡∂ 2) g₀ hf).comp (h).symm.continuous
  have he := Set.EqOn.closure
    (fun y (hy : y ∈ (𝓡∂ 2).interior (Surface k l s T)) =>
      intrinsicLaplacian_push_eq_interior k l s T hf y hy) hl hr
  rw [hd.closure_eq] at he
  exact he (mem_univ y)

/-- Differentiation of the actual transported scalar, in retained tangent coordinates. -/
theorem mfderiv_push {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) (y : Surface k l s T) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ (h).symm) y =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f ((h).symm y) := by
  rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
    ((SmoothHomeomorphTransport.contMDiff_symm (h) (𝓡∂ 2) ∞).mdifferentiableAt (by simp)),
    SmoothHomeomorphTransport.mfderiv_symm_eq_id]
  exact ContinuousLinearMap.comp_id _

/-- The actual preferred-chart axis at its centre is the corresponding model axis. -/
theorem axis_center {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (b : Module.Basis (Fin 2) ℝ Model2) (q : M) (i : Fin 2) :
    (ImmersionChartConormal.axis (I := (𝓡∂ 2)) b q i q : Model2) = b i := by
  unfold ImmersionChartConormal.axis
  rw [← chartFrame_eq_symmL (𝓡∂ 2) (mem_chart_source (EuclideanHalfSpace 2) q)]
  change chartFrame (𝓡∂ 2) q q (b i) = b i
  rw [chartFrame_center]
  rfl

theorem chartGram_center_eq (b : Module.Basis (Fin 2) ℝ Model2) (y : Surface k l s T) :
    letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
      ⟨(metric k l s T).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
      ⟨(FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
        (Nat.ne_of_gt Fact.out) Fact.out).toRiemannianMetric⟩
    chartGram (𝓡∂ 2) b y y = chartGram (𝓡∂ 2) b ((h).symm y) ((h).symm y) := by
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨(FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
      (Nat.ne_of_gt Fact.out) Fact.out).toRiemannianMetric⟩
  ext i j
  simp only [chartGram_apply, chartFrameFib, chartFrame_center, ContinuousLinearMap.id_apply]
  exact metric_inner_eq k l s T y (b i) (b j)

/-- The true metric-orthogonalized outward unit conormals agree in the
retained tangent coordinates. Their scale and cross coefficient are derived. -/
theorem conormal_center_eq (b : Module.Basis (Fin 2) ℝ Model2) (y : Surface k l s T) :
    letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
      ⟨(metric k l s T).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
      ⟨(FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
        (Nat.ne_of_gt Fact.out) Fact.out).toRiemannianMetric⟩
    (RiemannianChartConormal.conormal (𝓡∂ 2) b y y : Model2) =
      (RiemannianChartConormal.conormal (𝓡∂ 2) b ((h).symm y) ((h).symm y) : Model2) := by
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨(FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
      (Nat.ne_of_gt Fact.out) Fact.out).toRiemannianMetric⟩
  simp only [RiemannianChartConormal.conormal, RiemannianChartConormal.normalScale,
    RiemannianChartConormal.normalEnergy, RiemannianChartConormal.rawConormal,
    RiemannianChartConormal.correction, axis_center, chartGram_center_eq]

/-- Literal raw normal derivatives agree everywhere, with geometric meaning
on the genuine corresponding physical boundaries. -/
theorem normalDerivativeRaw_push_eq {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) (y : Surface k l s T) :
    ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) (metric k l s T) (f ∘ (h).symm) y =
      ConformalSmoothNormalTrace.normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2)
        (FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
          (Nat.ne_of_gt Fact.out) Fact.out) f ((h).symm y) := by
  unfold ConformalSmoothNormalTrace.normalDerivativeRaw
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨(FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
      (Nat.ne_of_gt Fact.out) Fact.out).toRiemannianMetric⟩
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ (h).symm) y
      (RiemannianChartConormal.conormal (𝓡∂ 2)
        (FullChartAffineWeakJet.halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2)) y y : Model2) =
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f ((h).symm y)
      (RiemannianChartConormal.conormal (𝓡∂ 2)
        (FullChartAffineWeakJet.halfSpaceBasis (ContinuousLinearEquiv.refl ℝ Model2))
        ((h).symm y) ((h).symm y) : Model2)
  rw [mfderiv_push k l s T hf, conormal_center_eq]
  rfl

end SteklovLean.FraserSargentImageDifferentialTransport

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.extChartAt_target_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.extChartAt_target_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.extChartAt_symm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.extChartAt_symm_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.chartFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.chartFrame_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.chartMetricOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.chartMetricOf_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.chartU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.chartU_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.chartRep_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.chartRep_push_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.contMDiff_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.contMDiff_push

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.contMDiff_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.contMDiff_push_iff

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.intrinsicLaplacian_push_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.intrinsicLaplacian_push_eq_interior

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.intrinsicLaplacian_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.intrinsicLaplacian_push_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.mfderiv_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.mfderiv_push

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.axis_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.axis_center

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.chartGram_center_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.chartGram_center_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.conormal_center_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.conormal_center_eq

/-- info: 'SteklovLean.FraserSargentImageDifferentialTransport.normalDerivativeRaw_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageDifferentialTransport.normalDerivativeRaw_push_eq
