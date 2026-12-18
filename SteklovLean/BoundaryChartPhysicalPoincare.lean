module

public import SteklovLean.BoundaryChartPoincare
public import SteklovLean.CompactChartEnergyComparison

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.BoundaryChartPhysicalPoincare
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartConormal ImmersionChartFlux
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A fixed genuine boundary rectangle satisfies Poincare for the original
induced area density and physical gradient, uniformly over all C2 scalars
with zero physical boundary value. Both integrals retain the same density. -/
theorem exists_rectangle (F : C2Immersion (M := M) I) (c : M)
    (hc : c ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let p := (fromPair e).symm (extChartAt I c c)
    let q := fun z : Plane ↦ (extChartAt I c).symm (fromPair e z)
    ∃ s > 0, ∃ C > 0,
      (∀ z ∈ (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
        fromPair e z ∈ (extChartAt I c).target) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f →
        (∀ x ∈ (I).boundary M, f x = 0) →
        (∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
          area F (halfSpaceBasis e) c (q z) * (f (q z))^2) ≤
          C * ∫ z in (Icc 0 s).prod (Icc (p.2-s) (p.2+s)),
            area F (halfSpaceBasis e) c (q z) * ‖ContGrad.grad I f (q z)‖^2 := by
  intro g instMetric instContinuous p q
  obtain ⟨s, hs, ht, hP⟩ := BoundaryChartPoincare.exists_rectangle e c hc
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
  refine ⟨s, hs, D * (4*s^2) * D, by positivity, ht, ?_⟩
  intro f hf hz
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
  have H := hP f hf hz
  have H1 := mul_le_mul_of_nonneg_left H hD.le
  have H2 := mul_le_mul_of_nonneg_left hright (show 0 ≤ D * (4*s^2) by positivity)
  calc
    _ ≤ D * ∫ z in K, (f (q z))^2 := hleft
    _ ≤ D * (4*s^2 * ∫ z in K, (mvfderiv I f (q z) (axis (halfSpaceBasis e) c 0 (q z)))^2) := H1
    _ ≤ D * (4*s^2) * (D * ∫ z in K, A z * ‖ContGrad.grad I f (q z)‖^2) := by
      simpa only [mul_assoc] using H2
    _ = _ := by dsimp only [A]; ring

end SteklovLean.BoundaryChartPhysicalPoincare

/-- info: 'SteklovLean.BoundaryChartPhysicalPoincare.exists_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryChartPhysicalPoincare.exists_rectangle
