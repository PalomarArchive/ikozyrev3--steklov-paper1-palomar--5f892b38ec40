module

public import SteklovLean.InteriorOverlapRectangle
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorOpenOverlapEstimate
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

/-- Choose the positive anchor inside an actual open physical overlap, then
obtain the original physical estimate uniformly over all original C1 scalars. -/
theorem exists_bound (F : C2Immersion (M := M) I) (k : M) (p : ℝ × ℝ)
    (R S : ℝ)
    (hT : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ interior (extChartAt I k).target)
    {V : Set M} (hV : IsOpen V) {z : ℝ × ℝ}
    (hx : z.1 ∈ Ioo 0 R) (hy : z.2 ∈ Ioo 0 S)
    (hz : (extChartAt I k).symm (fromPair e (p+z)) ∈ V) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let q := fun w : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+w))
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ a b c d : ℝ, 0 < a ∧ a < z.1 ∧ z.1 < b ∧ b < R ∧
      0 < c ∧ c < z.2 ∧ z.2 < d ∧ d < S ∧
      q '' ((Icc a b).prod (Icc c d)) ⊆ V ∧
      q '' ((Icc a b).prod (Icc c d)) ∈ 𝓝 (q z) ∧
      ∃ C > 0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f →
        (∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), (f x)^2 ∂μ) ≤
          C * ((∫ x in q '' ((Icc 0 R).prod (Icc 0 S)), ‖ContGrad.grad I f x‖^2 ∂μ) +
            ∫ x in q '' ((Icc a b).prod (Icc c d)), (f x)^2 ∂μ) := by
  intro g instMetric instContinuous q μ
  obtain ⟨a,b,c,d,ha,haz,hzb,hb,hc,hcz,hzd,hd,hsub⟩ :=
    InteriorOverlapRectangle.exists_physical_subrectangle e k p R S hT hV hx hy hz
  refine ⟨a,b,c,d,ha,haz,hzb,hb,hc,hcz,hzd,hd,hsub,?_,?_⟩
  · exact InteriorOverlapRectangle.image_mem_nhds e k p a b c d ⟨haz,hzb⟩ ⟨hcz,hzd⟩
      (interior_subset (hT z ⟨⟨hx.1.le,hx.2.le⟩,⟨hy.1.le,hy.2.le⟩⟩))
  · exact InteriorPhysicalMeasureOverlap.exists_bound e F k p R S a b c d
      ha.le (haz.trans hzb) hb.le hc.le (hcz.trans hzd) hd.le hT

end SteklovLean.InteriorOpenOverlapEstimate

/-- info: 'SteklovLean.InteriorOpenOverlapEstimate.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorOpenOverlapEstimate.exists_bound
