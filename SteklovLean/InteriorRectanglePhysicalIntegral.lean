module

public import SteklovLean.PairChartAreaIntegral
public import SteklovLean.TranslatedRectangleIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.InteriorRectanglePhysicalIntegral
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive PairChartAreaMeasure
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric AffineHaarWeakTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Integrating a continuous scalar on the physical image of a translated
rectangle is exactly the induced-area coordinate integral on that rectangle. -/
theorem integral_rectangle (F : C2Immersion (M := M) I) (k : M) (p : ℝ × ℝ)
    (a b' c d : ℝ) (hab : a ≤ b') (hcd : c ≤ d)
    (hT : ∀ z ∈ (Icc a b').prod (Icc c d), fromPair e (p+z) ∈ (extChartAt I k).target)
    (φ : M → ℝ) (hφ : Continuous φ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
    (∫ x in q '' ((Icc a b').prod (Icc c d)), φ x
      ∂Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b) =
      ∫ t in c..d, ∫ x in a..b', area F b k (q (x,t)) * φ (q (x,t)) := by
  intro g instMetric instContinuous q
  let K := (Icc a b').prod (Icc c d)
  let L := (fun z : ℝ × ℝ ↦ p+z) '' K
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hL : IsCompact L := hK.image (continuous_const.add continuous_id)
  have hLT : L ⊆ planeTarget e k := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨fromPair e (p+z), hT z hz, ?_⟩
    simp only [affine_apply, ContinuousLinearEquiv.symm_apply_apply, add_zero]
  have hsource : point e k '' L ⊆ (chartAt (EuclideanHalfSpace 2) k).source := by
    rintro x ⟨z,hz,rfl⟩
    rw [point_eq_inverse e k (hLT hz)]
    simpa only [extChartAt_source] using
      (extChartAt I k).map_target (inverse_mem_target e k (hLT hz))
  have hpoint : ∀ z ∈ K, point e k (p+z) = q z := fun z hz ↦
    point_eq_fromPair e k (hLT (mem_image_of_mem _ hz))
  have himage : point e k '' L = q '' K := by
    rw [image_image]
    exact image_congr hpoint
  have harea : ContinuousOn (area F b k) (point e k '' L) := fun x hx ↦
    (contMDiffAt_area F b k x (hsource hx)).continuousAt.continuousWithinAt
  have hweight : ContinuousOn (fun z ↦ area F b k (point e k z) * φ (point e k z)) L :=
    ((harea.comp ((continuousOn_point e k).mono hLT) (mapsTo_image _ _))).mul
      (hφ.comp_continuousOn ((continuousOn_point e k).mono hLT))
  rw [← himage, PairChartAreaIntegral.integral_compact e k F hL hLT φ hφ,
    TranslatedRectangleIntegral.integral_translated_rectangle p a b' c d hab hcd _ hweight]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcd] at ht
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  change area F b k (point e k (p+(x,t))) * φ (point e k (p+(x,t))) = _
  rw [hpoint (x,t) ⟨hx,ht⟩]

/-- The same physical integral in the reversed iterated order, with the same domain and density. -/
theorem integral_rectangle_swap (F : C2Immersion (M := M) I) (k : M) (p : ℝ × ℝ)
    (a b' c d : ℝ) (hab : a ≤ b') (hcd : c ≤ d)
    (hT : ∀ z ∈ (Icc a b').prod (Icc c d), fromPair e (p+z) ∈ (extChartAt I k).target)
    (φ : M → ℝ) (hφ : Continuous φ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
    (∫ x in q '' ((Icc a b').prod (Icc c d)), φ x
      ∂Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar b) =
      ∫ x in a..b', ∫ t in c..d, area F b k (q (x,t)) * φ (q (x,t)) := by
  intro g instMetric instContinuous q
  let K := (Icc a b').prod (Icc c d)
  have hq : ContinuousOn q K :=
    (continuousOn_extChartAt_symm k).comp
      ((fromPair e).continuous.comp (continuous_const.add continuous_id)).continuousOn hT
  have hsource : q '' K ⊆ (chartAt (EuclideanHalfSpace 2) k).source := by
    rintro x ⟨z,hz,rfl⟩
    simpa only [extChartAt_source] using (extChartAt I k).map_target (hT z hz)
  have harea : ContinuousOn (area F b k) (q '' K) := fun x hx ↦
    (contMDiffAt_area F b k x (hsource hx)).continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z ↦ area F b k (q z) * φ (q z)) K :=
    (harea.comp hq (mapsTo_image _ _)).mul (hφ.comp_continuousOn hq)
  rw [integral_rectangle e F k p a b' c d hab hcd hT φ hφ,
    ← TranslatedRectangleIntegral.integral_rectangle a b' c d hab hcd _ hw,
    TranslatedRectangleIntegral.integral_rectangle_swap a b' c d hab hcd _ hw]

end SteklovLean.InteriorRectanglePhysicalIntegral

/-- info: 'SteklovLean.InteriorRectanglePhysicalIntegral.integral_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorRectanglePhysicalIntegral.integral_rectangle

/-- info: 'SteklovLean.InteriorRectanglePhysicalIntegral.integral_rectangle_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorRectanglePhysicalIntegral.integral_rectangle_swap
