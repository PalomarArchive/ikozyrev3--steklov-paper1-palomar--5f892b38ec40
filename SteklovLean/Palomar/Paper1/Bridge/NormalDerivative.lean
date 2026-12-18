module

public import SteklovLean.Palomar.Paper1.Bridge.SmoothBoundary

@[expose] public section

/-! B6.18: the exact outward conormal is the unique tangent lift of minus position. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Module
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

def physicalConormal (p : M) : TangentSpace I p :=
  HigherCodimensionImmersionChartConormal.conormal (surfaceC2Immersion S)
    HigherCodimensionStandardExteriorFBMS.standardBasis p p

theorem surface_conormal_eq (b : Basis (Fin 2) ℝ Plane) (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(surfaceMetric S).toRiemannianMetric⟩
    RiemannianChartConormal.conormal I b c p =
      HigherCodimensionImmersionChartConormal.conormal (surfaceC2Immersion S) b c p := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨(surfaceMetric S).toRiemannianMetric⟩
  have hg (i j : Fin 2) : chartGram I b c p i j =
      HigherCodimensionImmersionChartConormal.metricCoeff (surfaceC2Immersion S) b c i j p := by
    rw [RiemannianChartConormal.gram_inner I b c p hp]
    change (surfaceMetric S).inner p (ImmersionChartConormal.axis b c i p)
      (ImmersionChartConormal.axis b c j p) = _
    rw [surfaceMetric_inner]
    rfl
  unfold RiemannianChartConormal.conormal RiemannianChartConormal.normalScale
    RiemannianChartConormal.rawConormal RiemannianChartConormal.normalEnergy
    RiemannianChartConormal.correction HigherCodimensionImmersionChartConormal.conormal
    HigherCodimensionImmersionChartConormal.normalScale HigherCodimensionImmersionChartConormal.rawConormal
    HigherCodimensionImmersionChartConormal.normalEnergy HigherCodimensionImmersionChartConormal.correction
  simp only [hg]
  rfl

theorem physicalConormal_position (p : Boundary (M := M)) :
    positionDifferential S p (physicalConormal S p) = -S.position p := by
  have h := ((surfaceExteriorFBMS S).boundaryPointData p p.property).ambientDifferential_outwardConormal_eq_neg_position
  exact h

theorem physicalConormal_unit (p : M) :
    inducedInner S p (physicalConormal S p) (physicalConormal S p) = 1 :=
  HigherCodimensionImmersionChartConormal.conormal_unit (surfaceC2Immersion S)
    HigherCodimensionStandardExteriorFBMS.standardBasis p p (mem_chart_source (EuclideanHalfSpace 2) p)

theorem hasNormal_iff_conormal (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) :
    HasNormal S u p a ↔ mfderiv I 𝓘(ℝ, ℝ) u p (physicalConormal S p) = a := by
  constructor
  · rintro ⟨v, hv, ha⟩
    have he : v = physicalConormal S p :=
      S.immersion p (hv.trans (physicalConormal_position S p).symm)
    exact he ▸ ha
  · exact fun h ↦ ⟨physicalConormal S p, physicalConormal_position S p, h⟩

theorem normalDerivative_eq_conormal (u : M → ℝ) (p : Boundary (M := M)) :
    ConformalSmoothNormalTrace.normalDerivative (surfaceMetric S) u p =
      mfderiv I 𝓘(ℝ, ℝ) u p (physicalConormal S p) := by
  unfold ConformalSmoothNormalTrace.normalDerivative ConformalSmoothNormalTrace.normalDerivativeRaw
  rw [surface_conormal_eq S _ (p : M) (p : M) (mem_chart_source (EuclideanHalfSpace 2) (p : M))]
  rfl

theorem hasNormal_iff_normalDerivative (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) :
    HasNormal S u p a ↔ ConformalSmoothNormalTrace.normalDerivative (surfaceMetric S) u p = a := by
  rw [hasNormal_iff_conormal, normalDerivative_eq_conormal]

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.hasNormal_iff_normalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.hasNormal_iff_normalDerivative
