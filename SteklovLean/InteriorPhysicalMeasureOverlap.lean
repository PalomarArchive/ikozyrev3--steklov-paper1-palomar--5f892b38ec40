module

public import SteklovLean.InteriorChartPhysicalOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorPhysicalMeasureOverlap
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The interior overlap estimate in the original global Riemannian measure.
Both regions are the exact physical images of the specified chart rectangles;
the same scalar, original gradient and measure occur throughout. -/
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
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f →
      (∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), (f x)^2 ∂μ) ≤
        C * ((∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), ‖ContGrad.grad I f x‖^2 ∂μ) +
          ∫ x in q '' ((Icc a b).prod (Icc c d)), (f x)^2 ∂μ) := by
  intro g instMetric instContinuous q μ
  obtain ⟨C,hC,hbound⟩ := InteriorChartPhysicalOverlap.exists_bound e F k p R S a b c d
    ha hab hb hc hcd hd hT
  refine ⟨C,hC,?_⟩
  intro f hf
  have hR : 0 ≤ R := ha.trans (hab.le.trans hb)
  have hS : 0 ≤ S := hc.trans (hcd.le.trans hd)
  have hTK : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ (extChartAt I k).target := fun z hz ↦ interior_subset (hT z hz)
  have hTA : ∀ z ∈ (Icc a b).prod (Icc c d),
      fromPair e (p+z) ∈ (extChartAt I k).target := fun z hz ↦
    hTK z ⟨⟨ha.trans hz.1.1, hz.1.2.trans hb⟩, ⟨hc.trans hz.2.1, hz.2.2.trans hd⟩⟩
  have hmass : Continuous (fun x ↦ (f x)^2) := hf.continuous.pow 2
  have henergy : Continuous (fun x ↦ ‖ContGrad.grad I f x‖^2) := by
    simp only [ContGrad.norm_grad]
    exact (ContGrad.continuous_dfNorm_of_contMDiff I hf).pow 2
  have transport (l r s t : ℝ) (hlr : l ≤ r) (hst : s ≤ t)
      (hrect : ∀ z ∈ (Icc l r).prod (Icc s t), fromPair e (p+z) ∈ (extChartAt I k).target)
      (φ : M → ℝ) (hφ : Continuous φ) :
      (∫ x in q '' ((Icc l r).prod (Icc s t)), φ x ∂μ) =
        ∫ z in (Icc l r).prod (Icc s t), area F (halfSpaceBasis e) k (q z) * φ (q z) := by
    have hq : ContinuousOn q ((Icc l r).prod (Icc s t)) :=
      (continuousOn_extChartAt_symm k).comp
        ((fromPair e).continuous.comp (continuous_const.add continuous_id)).continuousOn hrect
    have hsource : q '' ((Icc l r).prod (Icc s t)) ⊆ (chartAt (EuclideanHalfSpace 2) k).source := by
      rintro x ⟨z,hz,rfl⟩
      simpa only [extChartAt_source] using (extChartAt I k).map_target (hrect z hz)
    have hw : ContinuousOn (area F (halfSpaceBasis e) k) (q '' ((Icc l r).prod (Icc s t))) :=
      fun x hx ↦ (contMDiffAt_area F (halfSpaceBasis e) k x (hsource hx)).continuousAt.continuousWithinAt
    rw [InteriorRectanglePhysicalIntegral.integral_rectangle e F k p l r s t hlr hst hrect φ hφ]
    exact (TranslatedRectangleIntegral.integral_rectangle l r s t hlr hst
      (fun z ↦ area F (halfSpaceBasis e) k (q z) * φ (q z))
      ((hw.comp hq (mapsTo_image _ _)).mul (hφ.comp_continuousOn hq))).symm
  rw [transport 0 R 0 S hR hS hTK _ hmass, transport 0 R 0 S hR hS hTK _ henergy,
    transport a b c d hab.le hcd.le hTA _ hmass]
  exact hbound f hf

end SteklovLean.InteriorPhysicalMeasureOverlap

/-- info: 'SteklovLean.InteriorPhysicalMeasureOverlap.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorPhysicalMeasureOverlap.exists_bound
