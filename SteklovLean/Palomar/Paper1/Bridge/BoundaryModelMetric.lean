module

public import SteklovLean.Palomar.Paper1.Bridge.FiniteBoundarySpeed

@[expose] public section

/-! Identity model transport retains the actual physical metric and measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean
abbrev boundaryIdentity := ContinuousLinearEquiv.refl ℝ Plane
abbrev boundaryModel := I.transContinuousLinearEquiv boundaryIdentity

@[simp] theorem boundaryModel_eq : boundaryModel = I := identity_halfSpace_model

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)

instance boundaryModel_manifold : IsManifold boundaryModel ∞ M := by
  simpa only [boundaryModel_eq] using (inferInstance : IsManifold I ∞ M)

def transportMetric {n : WithTop ℕ∞} {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (g : ContMDiffRiemannianMetric J n Plane (fun q : M ↦ TangentSpace J q)) :
    ContMDiffRiemannianMetric K n Plane (fun q : M ↦ TangentSpace K q) := by
  subst K
  exact g

theorem transportMetric_inner {n : WithTop ℕ∞} {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (g : ContMDiffRiemannianMetric J n Plane (fun q : M ↦ TangentSpace J q))
    (q : M) (v w : Plane) : (transportMetric h g).inner q v w = g.inner q v w := by
  subst K
  rfl

def boundaryModelMetric (S : Surface M) : ContMDiffRiemannianMetric boundaryModel ∞ Plane
    (fun q : M ↦ TangentSpace boundaryModel q) :=
  transportMetric boundaryModel_eq.symm (surfaceMetric S)

@[simp] theorem boundaryModelMetric_inner (q : M) (v w : Plane) :
    (boundaryModelMetric S).inner q v w = (surfaceMetric S).inner q v w :=
  transportMetric_inner _ _ _ _ _

include S in
theorem boundaryModel_compact : IsCompact (boundaryModel.boundary M) := by
  simpa only [boundaryModel_eq] using S.boundary_compact

theorem mfderiv_model_congr {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K) (β : ℝ → M) (t : ℝ) :
    (show Plane from mfderiv 𝓘(ℝ, ℝ) J β t 1) =
      (show Plane from mfderiv 𝓘(ℝ, ℝ) K β t 1) := by
  subst K
  rfl

theorem metricAtOne_transportMetric {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (g : ContMDiffRiemannianMetric J ∞ Plane (fun q : M ↦ TangentSpace J q)) :
    ({ transportMetric h g with contMDiff := (transportMetric h g).contMDiff.of_le (by simp) } :
      ContMDiffRiemannianMetric K 1 Plane (fun q : M ↦ TangentSpace K q)) =
    transportMetric h ({ g with contMDiff := g.contMDiff.of_le (by simp) } :
      ContMDiffRiemannianMetric J 1 Plane (fun q : M ↦ TangentSpace J q)) := by
  subst K
  rfl

theorem measureOf_model_transport {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (hJ : J = I.transContinuousLinearEquiv boundaryIdentity)
    (g : ContMDiffRiemannianMetric J 1 Plane (fun q : M ↦ TangentSpace J q))
    (hb : IsCompact (J.boundary M)) :
    ConformalBoundaryMeasure.measureOf K boundaryIdentity (h.symm.trans hJ) (transportMetric h g)
      (by simpa only [← h] using hb) =
    ConformalBoundaryMeasure.measureOf J boundaryIdentity hJ g hb := by
  subst K
  rfl

def boundaryModelMetricOne (S : Surface M) : ContMDiffRiemannianMetric boundaryModel 1 Plane
    (fun q : M ↦ TangentSpace boundaryModel q) :=
  { boundaryModelMetric S with contMDiff := (boundaryModelMetric S).contMDiff.of_le (by simp) }

theorem boundaryModelMetric_one :
    boundaryModelMetricOne S =
      transportMetric boundaryModel_eq.symm (surfaceMetricOne S) := by
  unfold boundaryModelMetricOne boundaryModelMetric
  rw [metricAtOne_transportMetric, surfaceMetric_to_one]
  rfl

theorem physicalMeasure_eq_model : physicalMeasure S =
    ConformalBoundaryMeasure.measureOf boundaryModel boundaryIdentity rfl
      (boundaryModelMetricOne S)
      (boundaryModel_compact S) := by
  rw [boundaryModelMetric_one]
  exact (measureOf_model_transport boundaryModel_eq.symm identity_halfSpace_model.symm
    (surfaceMetricOne S) S.boundary_compact).symm

end Palomar.Paper1.Bridge
