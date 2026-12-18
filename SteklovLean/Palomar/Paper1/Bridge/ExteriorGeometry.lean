module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryTangent
public import SteklovLean.Palomar.Paper1.Bridge.ConormalLinearAlgebra
public import SteklovLean.HigherCodimensionStandardExteriorFBMS

@[expose] public section

/-! B1.3: the actual Challenge free boundary gives the library geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace Palomar.Paper1.Bridge
open SteklovLean HigherCodimensionImmersionChartConormal
open HigherCodimensionImmersionInducedMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

private theorem standard_axis (p : M) (i : Fin 2) :
    axis (I := I) HigherCodimensionStandardExteriorFBMS.standardBasis p i p = planeBasis i := by
  unfold axis
  rw [← SteklovLean.chartFrame_eq_symmL I (mem_chart_source (EuclideanHalfSpace 2) p)]
  change SteklovLean.chartFrame I p p _ = _
  rw [SteklovLean.chartFrame_center]
  simpa only [planeBasis, ContinuousLinearMap.id_apply,
    HigherCodimensionStandardExteriorFBMS.standardBasis,
    HigherCodimensionStandardExteriorFBMS.identityEquiv, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply] using
    FullChartAffineWeakJet.halfSpaceBasis_image (ContinuousLinearEquiv.refl ℝ Plane) i

theorem surface_freeBoundary_orthogonal (p : M) (hp : p ∈ I.boundary M)
    (w : Ambient) (hw : inner ℝ (S.position p) w = 0) :
    inner ℝ (ambientDifferential (surfaceC2Immersion S) p
      (conormal (surfaceC2Immersion S)
        HigherCodimensionStandardExteriorFBMS.standardBasis p p)) w = 0 := by
  let ν : Plane := conormal (surfaceC2Immersion S)
    HigherCodimensionStandardExteriorFBMS.standardBasis p p
  have hν : ν 0 ≠ 0 := by
    have hn := HigherCodimensionStandardExteriorFBMS.conormal_normal_neg (surfaceC2Immersion S) p
    change ν 0 < 0 at hn
    exact ne_of_lt hn
  have hνt : inner ℝ (positionDifferential S p ν)
      (positionDifferential S p (planeBasis 1)) = 0 := by
    have ht := conormal_orthogonal (surfaceC2Immersion S)
      HigherCodimensionStandardExteriorFBMS.standardBasis p p
      (mem_chart_source (EuclideanHalfSpace 2) p)
    rw [standard_axis p 1] at ht
    exact ht
  obtain ⟨v, hv⟩ : ∃ v : Plane, positionDifferential S p v = -S.position p :=
    S.free_boundary p hp
  have hvt : inner ℝ (positionDifferential S p v)
      (positionDifferential S p (planeBasis 1)) = 0 := by
    rw [show positionDifferential S p v = -S.position p from hv, inner_neg_left,
      position_orthogonal_boundary_tangent S p hp, neg_zero]
  have he := orthogonal_tangent_eq_smul (positionDifferential S p)
    (S.immersion p) ν v hν hνt hvt
  have ha : v 0 / ν 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he
    have hF : S.position p = 0 := by
      have hv' := hv
      rw [he, map_zero] at hv'
      exact neg_eq_zero.mp hv'.symm
    have hu := (S.boundary_eq p).mp hp
    rw [hF, norm_zero] at hu
    norm_num at hu
  have hi : inner ℝ (positionDifferential S p v) w = 0 := by
    rw [show positionDifferential S p v = -S.position p from hv, inner_neg_left, hw, neg_zero]
  rw [he, map_smul, real_inner_smul_left] at hi
  exact (mul_eq_zero.mp hi).resolve_left ha

/-- All geometric fields are derived on the original surface and position. -/
theorem surfaceExteriorFBMS :
    HigherCodimensionStandardExteriorFBMS.ExteriorFBMS (surfaceC2Immersion S) where
  smooth := S.smooth
  proper := S.proper
  surface_dim := by simp [HigherCodimensionStandardExteriorFBMS.Model2]
  minimal := surface_isMinimal S _
  exterior := S.exterior
  sphere_preimage := fun p ↦ (S.boundary_eq p).symm
  freeBoundary_orthogonal := surface_freeBoundary_orthogonal S
  boundary_on_component := S.component_boundary

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.surfaceExteriorFBMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.surfaceExteriorFBMS

