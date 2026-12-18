module

public import SteklovLean.CompactChartEnergyComparison
public import SteklovLean.FixedBoundaryScalarExtension
public import SteklovLean.LocalRectanglePoincare
public import SteklovLean.BoundaryCombinationZeroExtension
public import SteklovLean.BoundaryRobinPoincare

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryRobinChartEstimate
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartConormal ImmersionChartFlux
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A fixed actual boundary chart rectangle controls every C2 scalar by its
normal derivative and actual nonzero boundary values. Geometry is chosen first. -/
theorem exists_coordinate_rectangle (c : M) (hc : c ∈ (I).boundary M) :
    let p := (fromPair e).symm (extChartAt I c c)
    let q := fun z : Plane ↦ (extChartAt I c).symm (fromPair e z)
    ∃ s > 0,
      (∀ z ∈ (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
        fromPair e z ∈ (extChartAt I c).target) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f →
        (∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)), (f (q z))^2) ≤
          2*s * (∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2) +
          4*s^2 * ∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
            (mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)))^2 := by
  intro p q
  have hp : p.1 = 0 := by
    rw [normal_coordinate]
    exact coordinate_zero_of_model_boundary e (extChartAt I c c) hc
  obtain ⟨r, hr, ht, hext⟩ := FixedBoundaryScalarExtension.exists_extension_domain e c hc
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ positive ∩ Metric.ball p r := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hp]
    constructor
    · rw [sub_zero, abs_of_nonneg hz.1.1]
      exact lt_of_le_of_lt hz.1.2 (by dsimp [s]; linarith)
    · rw [abs_lt]
      have hlo : p.2-s ≤ z.2 := hz.2.1
      have hhi : z.2 ≤ p.2+s := hz.2.2
      have hsr : s < r := by dsimp [s]; linarith
      constructor <;> linarith
  have htarget : ∀ z ∈ K, fromPair e z ∈ (extChartAt I c).target :=
    fun z hz ↦ ht z (hsub hz)
  refine ⟨s, hs, htarget, ?_⟩
  intro f hf
  obtain ⟨g, hg, heq⟩ := hext f hf
  have H := BoundaryRobinPoincare.rectangle_sq_le s (p.2-s) (p.2+s) hs.le
    (by linarith : p.2-s ≤ p.2+s) Metric.isOpen_ball
    (fun z hz ↦ (hsub hz).2) g (hg.of_le (by norm_num))
  have hd (z : Plane) (hz : z ∈ K) :
      fderiv ℝ g z (1,0) =
        mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)) := by
    have h := HalfSpaceChartJet.derivative_axis e c Metric.isOpen_ball (hsub hz)
      (htarget z hz) (hf.mdifferentiableAt (by norm_num))
      ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hz).2)).differentiableAt (by norm_num)) heq 0
    simpa only [Basis.finTwoProd_zero] using h
  have hv : (∫ z in K, (g z)^2) = ∫ z in K, (f (q z))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (fun t : ℝ ↦ t^2) (heq (hsub hz))
  have hdint : (∫ z in K, (fderiv ℝ g z (1,0))^2) =
      ∫ z in K, (mvfderiv I f (q z) (ImmersionChartConormal.axis (halfSpaceBasis e) c 0 (q z)))^2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (fun t : ℝ ↦ t^2) (hd z hz)
  have htrace : (∫ t in Icc (p.2-s) (p.2+s), (g (0,t))^2) =
      ∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht'
    exact congrArg (fun z : ℝ ↦ z^2) (heq (hsub ⟨⟨le_rfl,hs.le⟩,ht'⟩))
  change (∫ z in K, (g z)^2) ≤
    2*s * (∫ t in Icc (p.2-s) (p.2+s), (g (0,t))^2) +
    4*s^2 * ∫ z in K, (fderiv ℝ g z (1,0))^2 at H
  rw [hv, hdint, htrace] at H
  exact H

/-- The original induced area and physical gradient obey the nonzero-trace
estimate on that same geometric rectangle, uniformly over all C2 scalars. -/
theorem exists_weighted_rectangle (F : C2Immersion (M := M) I) (c : M)
    (hc : c ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let p := (fromPair e).symm (extChartAt I c c)
    let q := fun z : Plane ↦ (extChartAt I c).symm (fromPair e z)
    ∃ s > 0, ∃ A > 0, ∃ B > 0,
      (∀ z ∈ (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
        fromPair e z ∈ (extChartAt I c).target) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f →
        (∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
          area F (halfSpaceBasis e) c (q z) * (f (q z))^2) ≤
          A * (∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
            area F (halfSpaceBasis e) c (q z) * ‖ContGrad.grad I f (q z)‖^2) +
          B * ∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2 := by
  intro g instMetric instContinuous p q
  obtain ⟨s, hs, ht, hP⟩ := exists_coordinate_rectangle e c hc
  let K := (Icc 0 s).prod (Icc (p.2-s) (p.2+s))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hq : ContinuousOn q K :=
    (continuousOn_extChartAt_symm c).comp (fromPair e).continuous.continuousOn ht
  have hsource : q '' K ⊆ (chartAt (EuclideanHalfSpace 2) c).source := by
    rintro x ⟨z, hz, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (ht z hz)
  obtain ⟨D, hD, hb⟩ := CompactChartEnergyComparison.exists_gradient_bound F
    (halfSpaceBasis e) c (hK.image_of_continuousOn hq) hsource
  let A := fun z ↦ area F (halfSpaceBasis e) c (q z)
  have hA : ContinuousOn A K := by
    have ha : ContinuousOn (area F (halfSpaceBasis e) c) (q '' K) := fun x hx ↦
      (contMDiffAt_area F (halfSpaceBasis e) c x (hsource hx)).continuousAt.continuousWithinAt
    exact ha.comp hq (mapsTo_image q K)
  refine ⟨s, hs, D * (4*s^2) * D, by positivity, D * (2*s), by positivity, ht, ?_⟩
  intro f hf
  have hfc : ContinuousOn (fun z ↦ f (q z)) K := hf.continuous.comp_continuousOn hq
  have hgc : ContinuousOn (fun z ↦ ‖ContGrad.grad I f (q z)‖^2) K := by
    simp only [ContGrad.norm_grad]
    exact ((ContGrad.continuous_dfNorm_of_contMDiff I (hf.of_le (by norm_num))).pow 2).comp_continuousOn hq
  have hfi : IntegrableOn (fun z ↦ (f (q z))^2) K volume :=
    (hfc.pow 2).integrableOn_compact hK
  have hei : IntegrableOn (fun z ↦ A z * ‖ContGrad.grad I f (q z)‖^2) K volume :=
    (hA.mul hgc).integrableOn_compact hK
  have hleft : (∫ z in K, A z * (f (q z))^2) ≤ D * ∫ z in K, (f (q z))^2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hfi.const_mul D) ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
      exact mul_nonneg (area_pos F (halfSpaceBasis e) c (q z)
        (hsource (mem_image_of_mem q hzK))).le (sq_nonneg _)
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
      exact mul_le_mul_of_nonneg_right (hb (q z) (mem_image_of_mem q hzK)).1 (sq_nonneg _)
  have hright : (∫ z in K, (mvfderiv I f (q z) (axis (halfSpaceBasis e) c 0 (q z)))^2) ≤
      D * ∫ z in K, A z * ‖ContGrad.grad I f (q z)‖^2 := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun z ↦ sq_nonneg _)) (hei.const_mul D)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hzK
    exact (hb (q z) (mem_image_of_mem q hzK)).2 f 0
  have H := hP f hf
  have H1 := mul_le_mul_of_nonneg_left H hD.le
  have H2 := mul_le_mul_of_nonneg_left hright (show 0 ≤ D * (4*s^2) by positivity)
  calc
    _ ≤ D * ∫ z in K, (f (q z))^2 := hleft
    _ ≤ D * (2*s * (∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2) +
        4*s^2 * ∫ z in K,
          (mvfderiv I f (q z) (axis (halfSpaceBasis e) c 0 (q z)))^2) := H1
    _ = D * (2*s) * (∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2) +
        D * (4*s^2) * ∫ z in K,
          (mvfderiv I f (q z) (axis (halfSpaceBasis e) c 0 (q z)))^2 := by ring
    _ ≤ D * (2*s) * (∫ t in Icc (p.2-s) (p.2+s), (f (q (0,t)))^2) +
        D * (4*s^2) * (D * ∫ z in K, A z * ‖ContGrad.grad I f (q z)‖^2) :=
      add_le_add (le_refl _) H2
    _ = _ := by dsimp only [A]; ring

end SteklovLean.BoundaryRobinChartEstimate

/-- info: 'SteklovLean.BoundaryRobinChartEstimate.exists_coordinate_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRobinChartEstimate.exists_coordinate_rectangle

/-- info: 'SteklovLean.BoundaryRobinChartEstimate.exists_weighted_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryRobinChartEstimate.exists_weighted_rectangle
