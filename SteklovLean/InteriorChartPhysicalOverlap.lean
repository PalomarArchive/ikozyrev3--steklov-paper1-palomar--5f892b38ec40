module

public import SteklovLean.InteriorChartOverlapPoincare
public import SteklovLean.InteriorChartDifferentialContinuity
public import SteklovLean.CompactChartAreaComparison
public import SteklovLean.RectangleIntegralBounds

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorChartPhysicalOverlap
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionPullbackMetric ImmersionChartConormal ImmersionChartFlux
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Original induced area mass on an interior rectangle is controlled by
original gradient energy there and mass on a smaller rectangle. The constant
is chosen from the geometry before the scalar, with no remote support condition. -/
theorem exists_bound (F : C2Immersion (M := M) I) (k : M) (p : ℝ × ℝ)
    (R S a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ S)
    (hT : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ interior (extChartAt I k).target) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f →
      (∫ z in (Icc 0 R).prod (Icc 0 S), area F (halfSpaceBasis e) k (q z) * (f (q z))^2) ≤
        C * ((∫ z in (Icc 0 R).prod (Icc 0 S),
          area F (halfSpaceBasis e) k (q z) * ‖ContGrad.grad I f (q z)‖^2) +
          ∫ z in (Icc a b).prod (Icc c d), area F (halfSpaceBasis e) k (q z) * (f (q z))^2) := by
  intro g instMetric instContinuous q
  let K := (Icc 0 R).prod (Icc 0 S)
  let B := (Icc a b).prod (Icc 0 S)
  let A := (Icc a b).prod (Icc c d)
  have hR : 0 < R := lt_of_le_of_lt ha (hab.trans_le hb)
  have hS : 0 < S := lt_of_le_of_lt hc (hcd.trans_le hd)
  have hBK : B ⊆ K := fun z hz ↦ ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, hz.2⟩
  have hAK : A ⊆ K := fun z hz ↦
    ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, ⟨hc.trans hz.2.1, hz.2.2.trans hd⟩⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hq : ContinuousOn q K := (continuousOn_extChartAt_symm k).comp
    ((fromPair e).continuous.comp (continuous_const.add continuous_id)).continuousOn
    (fun z hz ↦ interior_subset (hT z hz))
  have hsource : q '' K ⊆ (chartAt (EuclideanHalfSpace 2) k).source := by
    rintro x ⟨z,hz,rfl⟩
    simpa only [extChartAt_source] using (extChartAt I k).map_target (interior_subset (hT z hz))
  obtain ⟨D,hD,hbound⟩ := CompactChartEnergyComparison.exists_gradient_bound F
    (halfSpaceBasis e) k (hK.image_of_continuousOn hq) hsource
  obtain ⟨J,hJ,hlo⟩ := CompactChartAreaComparison.exists_inverse_bound F
    (halfSpaceBasis e) k (hK.image_of_continuousOn hq) hsource
  let w := fun z ↦ area F (halfSpaceBasis e) k (q z)
  have hw : ContinuousOn w K := by
    have h : ContinuousOn (area F (halfSpaceBasis e) k) (q '' K) := fun x hx ↦ (contMDiffAt_area F (halfSpaceBasis e) k x
      (hsource hx)).continuousAt.continuousWithinAt
    exact (show ContinuousOn (area F (halfSpaceBasis e) k) (q '' K) from h).comp hq (mapsTo_image _ _)
  have hwpos : ∀ z ∈ K, 0 ≤ w z := fun z hz ↦
    (area_pos F (halfSpaceBasis e) k (q z) (hsource (mem_image_of_mem q hz))).le
  let X := 8*R^2
  let Y := 2*R/(b-a)
  let Z := 8*S^2
  let T := 2*S/(d-c)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hTT : 0 ≤ T := by dsimp [T]; positivity
  let C := 1 + D*(X*D + Y*Z*D + Y*T*J)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f hf
  let u := fun z ↦ (f (q z))^2
  let v := fun z ↦ w z * ‖ContGrad.grad I f (q z)‖^2
  let df := fun z i ↦ mvfderiv I f (q z) (axis (halfSpaceBasis e) k i (q z))
  have hu : ContinuousOn u K := (hf.continuous.comp_continuousOn hq).pow 2
  have hv : ContinuousOn v K := by
    apply hw.mul
    simp only [ContGrad.norm_grad]
    exact ((ContGrad.continuous_dfNorm_of_contMDiff I hf).pow 2).comp_continuousOn hq
  have hdif (i : Fin 2) : ContinuousOn (fun z ↦ (df z i)^2) K :=
    (InteriorChartDifferentialContinuity.continuousOn_axis e k p K hT hf i).pow 2
  have hmass : (∫ z in K, w z * u z) ≤ D * ∫ z in K, u z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hw.mul hu).integrableOn_compact hK)
      ((hu.const_mul D).integrableOn_compact hK) hK.measurableSet
      (fun z hz ↦ mul_le_mul_of_nonneg_right (hbound (q z) (mem_image_of_mem q hz)).1 (sq_nonneg _))
  have hdx : (∫ z in K, (df z 0)^2) ≤ D * ∫ z in K, v z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hdif 0).integrableOn_compact hK)
      ((hv.const_mul D).integrableOn_compact hK) hK.measurableSet
      (fun z hz ↦ (hbound (q z) (mem_image_of_mem q hz)).2 f 0)
  have hdy : (∫ x in a..b, ∫ t in 0..S, (df (x,t) 1)^2) ≤ D * ∫ z in K, v z := by
    have H := RectangleIntegralBounds.mono_swap a b 0 S hab.le hS.le _ _
      ((hdif 1).mono hBK) ((hv.const_mul D).mono hBK)
      (fun z hz ↦ (hbound (q z) (mem_image_of_mem q (hBK hz))).2 f 1)
    simp only [intervalIntegral.integral_const_mul] at H
    apply H.trans
    rw [TranslatedRectangleIntegral.integral_rectangle 0 R 0 S hR.le hS.le v hv]
    exact mul_le_mul_of_nonneg_left (RectangleIntegralBounds.strip_le R S a b ha hab.le hb hS.le v hv
      (fun z hz ↦ mul_nonneg (hwpos z hz) (sq_nonneg _))) hD.le
  have hanchor : (∫ z in A, u z) ≤ J * ∫ z in A, w z * u z := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hu.mono hAK).integrableOn_compact hA)
      ((((hw.mul hu).const_mul J).mono hAK).integrableOn_compact hA) hA.measurableSet
    intro z hz
    have H := mul_le_mul_of_nonneg_right (hlo (q z) (mem_image_of_mem q (hAK hz))) (sq_nonneg (f (q z)))
    simpa only [one_mul, mul_assoc, u, w, Pi.mul_apply] using H
  have H := InteriorChartOverlapPoincare.mass_le e k p R S a b c d ha hab hb hc hcd hd hT f hf
  change (∫ t in 0..S, ∫ x in 0..R, u (x,t)) ≤
    X*(∫ t in 0..S, ∫ x in 0..R, (df (x,t) 0)^2) +
      Y*(Z*(∫ x in a..b, ∫ t in 0..S, (df (x,t) 1)^2) + T*(∫ x in a..b, ∫ t in c..d, u (x,t))) at H
  rw [← TranslatedRectangleIntegral.integral_rectangle 0 R 0 S hR.le hS.le u hu,
    ← TranslatedRectangleIntegral.integral_rectangle 0 R 0 S hR.le hS.le _ (hdif 0),
    ← TranslatedRectangleIntegral.integral_rectangle_swap a b c d hab.le hcd.le u (hu.mono hAK)] at H
  have H' := H.trans (add_le_add (mul_le_mul_of_nonneg_left hdx hX)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hdy hZ)
      (mul_le_mul_of_nonneg_left hanchor hTT)) hY))
  have he : 0 ≤ ∫ z in K, v z := setIntegral_nonneg hK.measurableSet
    (fun z hz ↦ mul_nonneg (hwpos z hz) (sq_nonneg _))
  have hm : 0 ≤ ∫ z in A, w z * u z := setIntegral_nonneg hA.measurableSet
    (fun z hz ↦ mul_nonneg (hwpos z (hAK hz)) (sq_nonneg _))
  apply hmass.trans ((mul_le_mul_of_nonneg_left H' hD.le).trans ?_)
  change D*(X*(D*_) + Y*(Z*(D*_) + T*(J*_))) ≤ C*((∫ z in K, v z) + ∫ z in A, w z*u z)
  dsimp only [C]
  nlinarith [mul_nonneg (show 0 ≤ D*(X*D+Y*Z*D) by positivity) hm,
    mul_nonneg (show 0 ≤ D*Y*T*J by positivity) he]

end SteklovLean.InteriorChartPhysicalOverlap

/-- info: 'SteklovLean.InteriorChartPhysicalOverlap.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorChartPhysicalOverlap.exists_bound
